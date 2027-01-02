import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.CubeHelpers

noncomputable section
namespace FCCC.CD

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5 FCCC.CB6 FCCC.CB7
open scoped Classical Topology

-- ============================================================================
-- Section 1: General `poisEW` merge / subset / tail bounds (any `b : ℝ`)
-- ============================================================================

-- ============================================================================
-- Section 2: Cubes, boundaries, torus embedding, and cycle-weight factorization
-- ============================================================================

def cubeSet {l : ℕ} (p : X' l) (r : ℕ) : Finset (X' l) :=
  Finset.univ.image fun z : Fin 3 → Fin r => fun i => p i + ((z i).val : ZMod (l + 3))

def intEdges {l : ℕ} (U : Finset (X' l)) : Finset (E' l) :=
  Finset.univ.filter fun e => e.1 ∈ U ∧ tip' e ∈ U

def bdryEdges {l : ℕ} (U : Finset (X' l)) : Finset (E' l) :=
  Finset.univ.filter fun e => (e.1 ∈ U ∧ tip' e ∉ U) ∨ (e.1 ∉ U ∧ tip' e ∈ U)

def torEmb {l : ℕ} (p : X' l) (r : ℕ) (z : X' (r - 3)) : X' l :=
  fun i => p i + ((z i).val : ZMod (l + 3))

def torEmbE {l : ℕ} (p : X' l) (r : ℕ) (e : E' (r - 3)) : E' l :=
  (torEmb p r e.1, e.2)

def wrapE (r : ℕ) : Finset (E' (r - 3)) :=
  Finset.univ.filter fun e => (e.1 e.2).val = r - 1

def intE (r : ℕ) : Finset (E' (r - 3)) := (wrapE r)ᶜ

lemma zmod_val_inj_of_le {r m : ℕ} (hr0 : 0 < r) (hr : r ≤ m) (a b : ZMod r)
    (h : (a.val : ZMod m) = (b.val : ZMod m)) : a = b := by
  have : NeZero r := ⟨hr0.ne'⟩
  have ha : a.val < m := lt_of_lt_of_le a.val_lt hr
  have hb : b.val < m := lt_of_lt_of_le b.val_lt hr
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact ZMod.val_injective r hv

lemma cubeSet_card {l r : ℕ} (hr : r ≤ l + 3) (p : X' l) : (cubeSet p r).card = r ^ 3 := by
  have hinj : Function.Injective (fun z : Fin 3 → Fin r => fun i => p i + ((z i).val : ZMod (l + 3))) := by
    intro z1 z2 heq; funext i
    have hi := add_left_cancel (congrFun heq i)
    have hv := congrArg ZMod.val hi
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (z1 i).isLt hr),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (z2 i).isLt hr)] at hv
    exact Fin.ext hv
  rw [cubeSet, Finset.card_image_of_injective _ hinj, Finset.card_univ]; simp

lemma torEmb_injective {l r : ℕ} (hr3 : 3 ≤ r) (hr : r ≤ l + 3) (p : X' l) :
    Function.Injective (torEmb p r) := by
  intro z1 z2 heq; funext i
  have hi := add_left_cancel (congrFun heq i)
  have he : r - 3 + 3 = r := Nat.sub_add_cancel hr3
  have hv := congrArg ZMod.val hi
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (lt_of_lt_of_eq (z1 i).val_lt he) hr),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (lt_of_lt_of_eq (z2 i).val_lt he) hr)] at hv
  exact ZMod.val_injective (r - 3 + 3) hv

lemma torEmbE_injective {l r : ℕ} (hr3 : 3 ≤ r) (hr : r ≤ l + 3) (p : X' l) :
    Function.Injective (torEmbE p r) := fun _ _ heq =>
  Prod.ext (torEmb_injective hr3 hr p (Prod.ext_iff.mp heq).1) (Prod.ext_iff.mp heq).2

lemma torEmb_range {l r : ℕ} (hr3 : 3 ≤ r) (p : X' l) :
    Finset.univ.image (torEmb p r) = cubeSet p r := by
  have he : r - 3 + 3 = r := Nat.sub_add_cancel hr3
  ext x; simp only [cubeSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨(z i).val, lt_of_lt_of_eq (z i).val_lt he⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨fun i => ((z i).val : ZMod (r - 3 + 3)), ?_⟩
    funext i; dsimp [torEmb]
    rw [ZMod.val_natCast_of_lt (by rw [he]; exact (z i).isLt)]

lemma torEmbE_tip_eq_of_intE {l r : ℕ} (hr3 : 3 ≤ r) (p : X' l) {e : E' (r - 3)}
    (he : e ∈ intE r) : tip' (torEmbE p r e) = torEmb p r (tip' e) := by
  have hlen : r - 3 + 3 = r := Nat.sub_add_cancel hr3
  have hne : (e.1 e.2).val ≠ r - 1 := by
    simp only [intE, wrapE, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at he; exact he
  have hlt : (e.1 e.2).val + 1 < r := by
    have := (e.1 e.2).val_lt; omega
  funext i; dsimp [tip', torEmbE, torEmb]
  by_cases hi : i = e.2
  · subst hi; simp only [↓reduceIte]
    have hv : (e.1 e.2 + 1).val = (e.1 e.2).val + 1 := by
      rw [show (e.1 e.2 + 1 : ZMod (r - 3 + 3)) = (((e.1 e.2).val + 1 : ℕ) : ZMod (r - 3 + 3)) by push_cast; simp,
          ZMod.val_natCast_of_lt (by omega)]
    rw [hv]; push_cast; ring
  · simp [hi]

lemma torEmbE_image_intE {l r : ℕ} (hr3 : 3 ≤ r) (hr : r < l + 3) (p : X' l) :
    (intE r).image (torEmbE p r) = intEdges (cubeSet p r) := by
  have hlen : r - 3 + 3 = r := Nat.sub_add_cancel hr3
  ext e; simp only [Finset.mem_image, intEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e', he', rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← torEmb_range hr3 p]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [torEmbE_tip_eq_of_intE hr3 p he', ← torEmb_range hr3 p]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro ⟨h1, h2⟩
    rw [← torEmb_range hr3 p] at h1 h2
    obtain ⟨z1, _, hz1⟩ := Finset.mem_image.mp h1
    obtain ⟨z2, _, hz2⟩ := Finset.mem_image.mp h2
    have he_int : (z1, e.2) ∈ intE r := by
      simp only [intE, wrapE, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hw
      have hi := congrFun hz2 e.2
      dsimp [tip', torEmb] at hi
      rw [← hz1] at hi; dsimp [torEmb] at hi
      have h1' : (((z1 e.2).val + 1 : ℕ) : ZMod (l + 3)) = ((z2 e.2).val : ZMod (l + 3)) := by
        simp only [↓reduceIte] at hi
        push_cast; linear_combination -hi
      rw [hw, show r - 1 + 1 = r by omega] at h1'
      have hval := congrArg ZMod.val h1'
      have hz2lt : (z2 e.2).val < r := lt_of_lt_of_eq (z2 e.2).val_lt hlen
      rw [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt (lt_trans hz2lt hr)] at hval
      omega
    exact ⟨(z1, e.2), he_int, Prod.ext hz1 rfl⟩

lemma wrapE_card {r : ℕ} (hr3 : 3 ≤ r) : (wrapE r).card = 3 * r ^ 2 := by
  have hlen : r - 3 + 3 = r := Nat.sub_add_cancel hr3
  have hcard_d (d : Fin 3) : (Finset.univ.filter fun e : E' (r - 3) => e.2 = d ∧ (e.1 d).val = r - 1).card = r ^ 2 := by
    let eqv : {e : E' (r - 3) // e.2 = d ∧ (e.1 d).val = r - 1} ≃ ({i : Fin 3 // i ≠ d} → ZMod (r - 3 + 3)) :=
      { toFun := fun e i => e.1.1 i.1
        invFun := fun f => ⟨(fun i => if h : i = d then ((r - 1 : ℕ) : ZMod (r - 3 + 3)) else f ⟨i, h⟩, d),
          ⟨rfl, by simp only [↓reduceDIte]; rw [ZMod.val_natCast_of_lt (by omega)]⟩⟩
        left_inv := fun ⟨⟨v, d'⟩, hd, hv⟩ => by
          subst hd; apply Subtype.ext; refine Prod.ext (funext fun i => ?_) rfl
          by_cases hi : i = d'
          · subst hi; simp [← hv]
          · simp [hi]
        right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun]
    have hc1 : Fintype.card (ZMod (r - 3 + 3)) = r := by rw [ZMod.card, hlen]
    have hc2 : Fintype.card {i : Fin 3 // i ≠ d} = 2 := card_ne_fin3 d
    rw [hc1, hc2]
  have huni : wrapE r = Finset.univ.biUnion fun d : Fin 3 =>
      Finset.univ.filter fun e : E' (r - 3) => e.2 = d ∧ (e.1 d).val = r - 1 := by
    ext e; simp only [wrapE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h; exact ⟨e.2, rfl, h⟩
    · rintro ⟨d, rfl, h⟩; exact h
  rw [huni, Finset.card_biUnion]
  · simp_rw [hcard_d]; simp
  · intro d1 _ d2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

lemma bdryEdges_cube_card_le {l r : ℕ} (hr3 : 3 ≤ r) (_hr : r ≤ l + 3) (p : X' l) :
    (bdryEdges (cubeSet p r)).card ≤ 6 * r ^ 2 := by
  have hlen : r - 3 + 3 = r := Nat.sub_add_cancel hr3
  let outE : Finset (E' l) := Finset.univ.filter fun e => e.1 ∈ cubeSet p r ∧ tip' e ∉ cubeSet p r
  let inE : Finset (E' l) := Finset.univ.filter fun e => e.1 ∉ cubeSet p r ∧ tip' e ∈ cubeSet p r
  have hsub : bdryEdges (cubeSet p r) ⊆ outE ∪ inE := fun e he => by
    simp only [bdryEdges, outE, inE, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he
  have hout_sub : outE ⊆ (wrapE r).image (torEmbE p r) := by
    intro e he
    simp only [outE, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [← torEmb_range hr3 p] at he
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp he.1
    refine Finset.mem_image.mpr ⟨(z, e.2), ?_, Prod.ext hz rfl⟩
    simp only [wrapE, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hne
    have : (z, e.2) ∈ intE r := by simp [intE, wrapE, hne]
    apply he.2
    rw [show e = torEmbE p r (z, e.2) from Prod.ext hz.symm rfl, torEmbE_tip_eq_of_intE hr3 p this]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let face0 : Finset (E' (r - 3)) := Finset.univ.filter fun e => (e.1 e.2).val = 0
  let shiftBack (e : E' (r - 3)) : E' l :=
    ((fun i => p i + ((e.1 i).val : ZMod (l + 3)) - if i = e.2 then 1 else 0), e.2)
  have hin_sub : inE ⊆ face0.image shiftBack := by
    intro e he
    simp only [inE, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [← torEmb_range hr3 p] at he
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp he.2
    have htip_eq : e.1 = fun i => p i + ((z i).val : ZMod (l + 3)) - if i = e.2 then 1 else 0 := by
      funext i; have hi := congrFun hz i; dsimp [tip', torEmb] at hi
      linear_combination -hi
    refine Finset.mem_image.mpr ⟨(z, e.2), ?_, Prod.ext htip_eq.symm rfl⟩
    simp only [face0, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hne
    have hzpos : 0 < (z e.2).val := Nat.pos_of_ne_zero hne
    have hzlt : (z e.2).val - 1 < r := by have := (z e.2).val_lt; omega
    let z' : X' (r - 3) := fun i => if i = e.2 then (((z e.2).val - 1 : ℕ) : ZMod (r - 3 + 3)) else z i
    apply he.1; refine Finset.mem_image.mpr ⟨z', Finset.mem_univ _, ?_⟩
    funext i; dsimp [torEmb, z']
    by_cases hi : i = e.2
    · subst hi; simp only [↓reduceIte]; rw [ZMod.val_natCast_of_lt (by omega)]
      rw [htip_eq]; simp only [↓reduceIte]
      have : ((z e.2).val : ZMod (l + 3)) - 1 = (((z e.2).val - 1 : ℕ) : ZMod (l + 3)) := by
        rw [Nat.cast_sub hzpos]; simp
      linear_combination -this
    · simp [hi, htip_eq]
  have hface0_card : face0.card = 3 * r ^ 2 := by
    let inv (e : E' (r - 3)) : E' (r - 3) := (fun i => if i = e.2 then ((r - 1 : ℕ) : ZMod (r - 3 + 3)) else e.1 i, e.2)
    have : face0.card ≤ (wrapE r).card := Finset.card_le_card_of_injOn inv
      (fun e _ => by change (fun i => if i = e.2 then ((r - 1 : ℕ) : ZMod (r - 3 + 3)) else e.1 i, e.2) ∈ wrapE r; simp only [wrapE, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]; rw [ZMod.val_natCast_of_lt (by omega)])
      (fun e1 h1 e2 h2 heq => by
        have hd : e1.2 = e2.2 := (Prod.ext_iff.mp heq).2
        refine Prod.ext (funext fun i => ?_) hd
        have hi := congrFun (Prod.ext_iff.mp heq).1 i; dsimp [inv] at hi
        by_cases h : i = e1.2
        · have hv1 : (e1.1 e1.2).val = 0 := (Finset.mem_filter.mp h1).2
          have hv2 : (e2.1 e2.2).val = 0 := (Finset.mem_filter.mp h2).2
          subst h; rw [← hd] at hv2; exact ZMod.val_injective _ (hv1.trans hv2.symm)
        · simp [h, hd ▸ h] at hi; exact hi)
    have hge : (wrapE r).card ≤ face0.card := Finset.card_le_card_of_injOn
      (fun e => (fun i => if i = e.2 then (0 : ZMod (r - 3 + 3)) else e.1 i, e.2))
      (fun e _ => by simp [face0])
      (fun e1 h1 e2 h2 heq => by
        have hd : e1.2 = e2.2 := (Prod.ext_iff.mp heq).2
        refine Prod.ext (funext fun i => ?_) hd
        have hi := congrFun (Prod.ext_iff.mp heq).1 i; dsimp at hi
        by_cases h : i = e1.2
        · have hv1 : (e1.1 e1.2).val = r - 1 := (Finset.mem_filter.mp h1).2
          have hv2 : (e2.1 e2.2).val = r - 1 := (Finset.mem_filter.mp h2).2
          subst h; rw [← hd] at hv2; exact ZMod.val_injective _ (hv1.trans hv2.symm)
        · simp [h, hd ▸ h] at hi; exact hi)
    exact (le_antisymm this hge).trans (wrapE_card hr3)
  calc (bdryEdges (cubeSet p r)).card ≤ (outE ∪ inE).card := Finset.card_le_card hsub
    _ ≤ outE.card + inE.card := Finset.card_union_le _ _
    _ ≤ ((wrapE r).image (torEmbE p r)).card + (face0.image shiftBack).card := add_le_add
        (Finset.card_le_card hout_sub) (Finset.card_le_card hin_sub)
    _ ≤ (wrapE r).card + face0.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 6 * r ^ 2 := by rw [wrapE_card hr3, hface0_card]; ring

-- ============================================================================
-- Section 3: Invariant-subset cycle weight factorization
-- ============================================================================

def wtAOn {l : ℕ} (U : Finset (X' l)) (b : ℝ) (w : W' l) : ℝ :=
  if noEdgeTie w then ∏ x ∈ U, (2 * Real.cosh (b * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x) else 1

lemma wtAOn_pos {l : ℕ} (U : Finset (X' l)) (b : ℝ) (w : W' l) : 0 < wtAOn U b w := by
  dsimp [wtAOn]; split_ifs
  · exact Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by positivity) _
  · exact zero_lt_one

lemma len'_pos {l : ℕ} (w : W' l) (x : X' l) : 0 < len' w x := by
  let f : Fin (V' l + 1) → X' l := fun i => (perm' w ^ i.val) x
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [X', V'])
  have hex : ∃ m, 0 < m ∧ m ≤ V' l ∧ (perm' w ^ m) x = x := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.val - i.val, by omega, by omega, (perm' w ^ i.val).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]; exact heq.symm)⟩
    · exact ⟨i.val - j.val, by omega, by omega, (perm' w ^ j.val).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]; exact heq)⟩
  obtain ⟨m, hm0, hml, hmp⟩ := hex
  have hmem : m ∈ (List.range (V' l + 1)).filter fun k => decide (0 < k ∧ (perm' w ^ k) x = x) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hm0, hmp]⟩
  dsimp [len']
  cases hl : (List.range (V' l + 1)).filter fun k => decide (0 < k ∧ (perm' w ^ k) x = x) with
  | nil => rw [hl] at hmem; simp at hmem
  | cons a as =>
    have ha : a ∈ (List.range (V' l + 1)).filter fun k => decide (0 < k ∧ (perm' w ^ k) x = x) := by
      rw [hl]; simp
    exact (of_decide_eq_true (List.mem_filter.mp ha).2).1

lemma wtAOn_le_bound {l : ℕ} (U : Finset (X' l)) (b : ℝ) (w : W' l) :
    wtAOn U b w ≤ (2 * Real.exp (|b| / 2)) ^ V' l := by
  dsimp [wtAOn]; split_ifs
  · calc ∏ x ∈ U, (2 * Real.cosh (b * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x)
        ≤ ∏ x ∈ U, max 1 ((2 * Real.cosh (b * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x)) :=
          finset_prod_le_prod' (fun _ _ => (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.cosh_pos _)) _).le) (fun _ _ => le_max_right _ _)
      _ ≤ ∏ x : X' l, max 1 ((2 * Real.cosh (b * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ U)]
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _))
            (one_le_finset_prod _ fun _ _ => le_max_left _ _)
      _ ≤ ∏ _ : X' l, (2 * Real.exp (|b| / 2)) := by
          refine finset_prod_le_prod' (fun _ _ => le_trans zero_le_one (le_max_left _ _)) fun x _ => max_le
            (by linarith [Real.one_le_exp (show 0 ≤ |b| / 2 by positivity)]) ?_
          have hpos : 0 < (len' w x : ℝ) := Nat.cast_pos.mpr (len'_pos w x)
          have hcosh : Real.cosh (b * (len' w x : ℝ) / 2) ≤ Real.exp (|b| * (len' w x : ℝ) / 2) := by
            rw [Real.cosh_eq]
            have h1 : b * (len' w x : ℝ) / 2 ≤ |b| * (len' w x : ℝ) / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) hpos.le) (by norm_num)
            have h2 : -(b * (len' w x : ℝ) / 2) ≤ |b| * (len' w x : ℝ) / 2 := by
              have : -b ≤ |b| := neg_le_abs b
              nlinarith
            linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
          calc (2 * Real.cosh (b * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x)
              ≤ (2 * Real.exp (|b| * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
            _ = (2 : ℝ) ^ ((1 : ℝ) / len' w x) * (Real.exp (|b| * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x) :=
                Real.mul_rpow (by norm_num) (Real.exp_pos _).le
            _ ≤ 2 * Real.exp (|b| / 2) := by
                refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
                · have hle1 : (1 : ℝ) / len' w x ≤ 1 := by
                    rw [div_le_one hpos]; exact_mod_cast (by
                      have : 0 < len' w x := Nat.cast_pos.mp hpos; omega)
                  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1).trans_eq (Real.rpow_one 2)
                · rw [← Real.exp_mul]; apply Real.exp_le_exp.mpr
                  field_simp [hpos.ne']; exact le_rfl
      _ = (2 * Real.exp (|b| / 2)) ^ V' l := by simp [X', V']
  · have hge1 : (1 : ℝ) ≤ 2 * Real.exp (|b| / 2) := by
      linarith [Real.one_le_exp (show 0 ≤ |b| / 2 by positivity)]
    exact one_le_pow₀ hge1

lemma len'_eq_of_stabilize {l : ℕ} {U : Finset (X' l)} {w w' : W' l}
    (hagree : ∀ x ∈ U, perm' w x = perm' w' x)
    (hstab : ∀ x ∈ U, perm' w x ∈ U) {x : X' l} (hx : x ∈ U) :
    len' w x = len' w' x := by
  have hpow (k : ℕ) : (perm' w ^ k) x = (perm' w' ^ k) x ∧ (perm' w ^ k) x ∈ U := by
    induction k with
    | zero => exact ⟨rfl, hx⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨by rw [ih.1, hagree _ (ih.1 ▸ ih.2)], hstab _ ih.2⟩
  dsimp [len']
  congr 1; apply List.filter_congr; intro k _
  simp only [decide_eq_decide]; exact and_congr_right fun _ => by rw [(hpow k).1]

lemma perm'_stab_of_intEdges {l : ℕ} {U : Finset (X' l)} {w : W' l}
    (hsupp : ∀ e, e ∉ intEdges U → w e = ∅) :
    (∀ x ∈ U, perm' w x ∈ U) ∧
    (∀ x ∈ U, perm' w x = perm' (restrictW (intEdges U) w) x) ∧
    (∀ x ∉ U, perm' w x = x) := by
  have heq_w : restrictW (intEdges U) w = w := funext fun e => by
    dsimp [restrictW]; split_ifs with h
    · rfl
    · exact (hsupp e h).symm
  have hfold_stab : ∀ (L : List (E' l × ℝ)), (∀ z ∈ L, z.1 ∈ intEdges U) →
      ∀ p : Equiv.Perm (X' l), (∀ x ∈ U, p x ∈ U) → (∀ x ∉ U, p x = x) →
      (∀ x ∈ U, (L.foldl (fun q z => q.trans (Equiv.swap z.1.1 (tip' z.1))) p) x ∈ U) ∧
      (∀ x ∉ U, (L.foldl (fun q z => q.trans (Equiv.swap z.1.1 (tip' z.1))) p) x = x) := by
    intro L; induction L with
    | nil => intro _ p h1 h2; exact ⟨h1, h2⟩
    | cons z zs ih =>
      intro hL p h1 h2
      have hz := (Finset.mem_filter.mp (hL z (by simp))).2
      refine ih (fun y hy => hL y (List.mem_cons_of_mem z hy)) _ (fun x hx => ?_) (fun x hx => ?_)
      · simp only [Equiv.trans_apply]
        by_cases hA : p x = z.1.1
        · rw [hA, Equiv.swap_apply_left]; exact hz.2
        · by_cases hB : p x = tip' z.1
          · rw [hB, Equiv.swap_apply_right]; exact hz.1
          · rw [Equiv.swap_apply_of_ne_of_ne hA hB]; exact h1 x hx
      · simp only [Equiv.trans_apply, h2 x hx]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz.1)) (fun h => hx (h ▸ hz.2))
  have hmem : ∀ z ∈ (((Finset.univ : Finset (E' l)).biUnion fun e => (w e).image fun t => (e, t)).toList.mergeSort
      fun a b => decide (a.2 ≤ b.2)), z.1 ∈ intEdges U := by
    intro z hz
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hz
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hz
    obtain ⟨e, t, ht, rfl⟩ := hz
    by_contra hn; rw [hsupp e hn] at ht; exact Finset.notMem_empty _ ht
  have ⟨h1, h3⟩ := hfold_stab _ hmem 1 (fun _ hx => hx) (fun _ _ => rfl)
  exact ⟨h1, fun x _ => by rw [heq_w], h3⟩

-- Action on an invariant subset `U` when complementary clocks avoid all edges touching `U`
lemma perm'_apply_of_disjoint_supp {l : ℕ} {U : Finset (X' l)} {w1 w2 : W' l}
    (hnt : noEdgeTie (mergeW w1 w2))
    (h1 : ∀ e, e ∉ intEdges U → w1 e = ∅)
    (h2 : ∀ e, (e.1 ∈ U ∨ tip' e ∈ U) → w2 e = ∅) :
    ∀ x ∈ U, perm' (mergeW w1 w2) x = perm' w1 x := by
  have hfold (L : List (E' l × ℝ))
      (hL : ∀ z ∈ L, z.1 ∈ intEdges U ∨ (z.1.1 ∉ U ∧ tip' z.1 ∉ U))
      (p1 p2 : Equiv.Perm (X' l)) (hagree : ∀ y ∈ U, p1 y = p2 y) (hstab : ∀ y ∈ U, p1 y ∈ U) :
      ∀ y ∈ U, (L.foldl (fun q z => q.trans (Equiv.swap z.1.1 (tip' z.1))) p1) y =
               ((L.filter fun z => decide (z.1 ∈ intEdges U)).foldl
                  (fun q z => q.trans (Equiv.swap z.1.1 (tip' z.1))) p2) y := by
    induction L generalizing p1 p2 with
    | nil => exact hagree
    | cons z zs ih =>
      simp only [List.foldl_cons, List.filter_cons]
      have hz := hL z (by simp)
      have hL' : ∀ u ∈ zs, u.1 ∈ intEdges U ∨ (u.1.1 ∉ U ∧ tip' u.1 ∉ U) :=
        fun u hu => hL u (List.mem_cons_of_mem z hu)
      rcases hz with hzin | ⟨hzo1, hzo2⟩
      · simp only [hzin, decide_true, ↓reduceIte, List.foldl_cons]
        have hze := (Finset.mem_filter.mp hzin).2
        refine ih hL' _ _ (fun y hy => by simp only [Equiv.trans_apply, hagree y hy]) (fun y hy => ?_)
        simp only [Equiv.trans_apply]
        by_cases hA : p1 y = z.1.1
        · rw [hA, Equiv.swap_apply_left]; exact hze.2
        · by_cases hB : p1 y = tip' z.1
          · rw [hB, Equiv.swap_apply_right]; exact hze.1
          · rw [Equiv.swap_apply_of_ne_of_ne hA hB]; exact hstab y hy
      · have hznin : z.1 ∉ intEdges U := fun hc => hzo1 (Finset.mem_filter.mp hc).2.1
        simp only [hznin, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hfix (y : X' l) (hy : y ∈ U) : (p1.trans (Equiv.swap z.1.1 (tip' z.1))) y = p1 y := by
          simp only [Equiv.trans_apply]
          exact Equiv.swap_apply_of_ne_of_ne
            (fun h => hzo1 (h ▸ hstab y hy)) (fun h => hzo2 (h ▸ hstab y hy))
        exact ih hL' _ _ (fun y hy => (hfix y hy).trans (hagree y hy))
          (fun y hy => (hfix y hy).symm ▸ hstab y hy)
  let A := (Finset.univ : Finset (E' l)).biUnion fun e => (mergeW w1 w2 e).image fun t => (e, t)
  let L := A.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
  let A1 := (Finset.univ : Finset (E' l)).biUnion fun e => (w1 e).image fun t => (e, t)
  let L1 := A1.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
  have hL_mem (z : E' l × ℝ) (hz : z ∈ L) : z.1 ∈ intEdges U ∨ (z.1.1 ∉ U ∧ tip' z.1 ∉ U) := by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hz
    simp only [A, mergeW, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_union] at hz
    obtain ⟨e, t, ht | ht, rfl⟩ := hz
    · left; by_contra hn; rw [h1 e hn] at ht; exact Finset.notMem_empty _ ht
    · right; by_contra hc; push Not at hc
      have : e.1 ∈ U ∨ tip' e ∈ U := by by_cases h : e.1 ∈ U; exact Or.inl h; exact Or.inr (hc h)
      rw [h2 e this] at ht; exact Finset.notMem_empty _ ht
  have hfilt_eq : L.filter (fun z => decide (z.1 ∈ intEdges U)) = L1 := by
    have hnd1 : (L.filter fun z => decide (z.1 ∈ intEdges U)).Nodup :=
      ((List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList).filter _
    have hnd2 : L1.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr A1.nodup_toList
    have hpw1 : (L.filter fun z => decide (z.1 ∈ intEdges U)).Pairwise fun a b => a.2 ≤ b.2 :=
      ((List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
        (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) A.toList).imp fun h => of_decide_eq_true h).filter _
    have hpw2 : L1.Pairwise fun a b => a.2 ≤ b.2 :=
      (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
        (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) A1.toList).imp fun h => of_decide_eq_true h
    have hiff (z : E' l × ℝ) : z ∈ L.filter (fun z => decide (z.1 ∈ intEdges U)) ↔ z ∈ L1 := by
      simp only [L, L1, List.mem_filter, decide_eq_true_eq, (List.mergeSort_perm _ _).mem_iff,
        Finset.mem_toList, A, A1, mergeW, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨⟨e, t, ht | ht, rfl⟩, hin⟩
        · exact ⟨e, t, ht, rfl⟩
        · have ⟨he1, _⟩ := (Finset.mem_filter.mp hin).2
          rw [h2 e (Or.inl he1)] at ht; exact absurd ht (Finset.notMem_empty _)
      · rintro ⟨e, t, ht, rfl⟩
        have hin : e ∈ intEdges U := by by_contra hn; rw [h1 e hn] at ht; exact Finset.notMem_empty _ ht
        exact ⟨⟨e, t, Or.inl ht, rfl⟩, hin⟩
    have htie_L (z1 z2 : E' l × ℝ) (hz1 : z1 ∈ L) (hz2 : z2 ∈ L) (ht : z1.2 = z2.2) : z1 = z2 := by
      rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hz1 hz2
      simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hz1 hz2
      obtain ⟨e1, t1, ht1, rfl⟩ := hz1; obtain ⟨e2, t2, ht2, rfl⟩ := hz2
      exact Prod.ext (hnt e1 e2 t1 ht1 t2 ht2 ht) ht
    have htie1 : ∀ a ∈ L.filter (fun z => decide (z.1 ∈ intEdges U)),
        ∀ b ∈ L.filter (fun z => decide (z.1 ∈ intEdges U)), a.2 = b.2 → a = b :=
      fun a ha b hb => htie_L a b (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
    have htie2 : ∀ a ∈ L1, ∀ b ∈ L1, a.2 = b.2 → a = b := fun a ha b hb =>
      htie_L a b (List.mem_filter.mp ((hiff a).mpr ha)).1 (List.mem_filter.mp ((hiff b).mpr hb)).1
    exact eq_of_perm_lt_cd (f := Prod.snd) ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff)
      (pairwise_lt_of_le_nodup_cd hnd1 hpw1 htie1) (pairwise_lt_of_le_nodup_cd hnd2 hpw2 htie2)
  intro x hx
  have := hfold L hL_mem 1 1 (fun _ _ => rfl) (fun _ hy => hy) x hx
  rw [hfilt_eq] at this
  exact this

-- Push clock from torus E' (r - 3) to E' l via torEmbE p r
def pushE {l r : ℕ} (p : X' l) (w' : W' (r - 3)) : W' l :=
  fun e => if h : ∃ e' ∈ intE r, torEmbE p r e' = e then w' h.choose else ∅

lemma pushE_support {l r : ℕ} (p : X' l) (w' : W' (r - 3)) (hr3 : 3 ≤ r) (hr : r < l + 3)
    (e : E' l) (he : e ∉ intEdges (cubeSet p r)) : pushE p w' e = ∅ := by
  dsimp [pushE]; split_ifs with h
  · exfalso; apply he; rw [← torEmbE_image_intE hr3 hr p]
    exact Finset.mem_image.mpr ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩
  · rfl

lemma pushE_apply_torEmbE {l r : ℕ} (hr3 : 3 ≤ r) (hr : r ≤ l + 3) (p : X' l)
    (w' : W' (r - 3)) {e' : E' (r - 3)} (he' : e' ∈ intE r) :
    pushE p w' (torEmbE p r e') = w' e' := by
  dsimp [pushE]
  have hex : ∃ e'' ∈ intE r, torEmbE p r e'' = torEmbE p r e' := ⟨e', he', rfl⟩
  rw [dite_eq_left hex]
  exact congrArg w' (torEmbE_injective hr3 hr p hex.choose_spec.2)

lemma perm'_pushE_eq {l r : ℕ} (hr3 : 3 ≤ r) (hr : r ≤ l + 3) (p : X' l)
    (w' : W' (r - 3)) (hnt : noEdgeTie w') (hw' : ∀ e', e' ∉ intE r → w' e' = ∅) (z : X' (r - 3)) :
    perm' (pushE p w') (torEmb p r z) = torEmb p r (perm' w' z) := by
  have hstep : ∀ (M : List (E' (r - 3) × ℝ)), (∀ u ∈ M, u.1 ∈ intE r) →
      ∀ (σ1 : Equiv.Perm (X' l)) (σ2 : Equiv.Perm (X' (r - 3))),
      (∀ z', σ1 (torEmb p r z') = torEmb p r (σ2 z')) →
      ∀ z', ((M.map fun u => (torEmbE p r u.1, u.2)).foldl
          (fun q u => q.trans (Equiv.swap u.1.1 (tip' u.1))) σ1) (torEmb p r z') =
        torEmb p r ((M.foldl (fun q u => q.trans (Equiv.swap u.1.1 (tip' u.1))) σ2) z') := by
    intro M; induction M with
    | nil => intro _ σ1 σ2 h z'; exact h z'
    | cons u us ih =>
      intro hM σ1 σ2 h z'
      simp only [List.map_cons, List.foldl_cons]
      have hu : u.1 ∈ intE r := hM u (by simp)
      refine ih (fun v hv => hM v (List.mem_cons_of_mem u hv)) _ _ (fun y => ?_) z'
      simp only [Equiv.trans_apply, h y, torEmbE_tip_eq_of_intE hr3 p hu]
      by_cases hA : σ2 y = u.1.1
      · rw [hA]; dsimp [torEmbE]; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hB : σ2 y = tip' u.1
        · rw [hB]; dsimp [torEmbE]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have hne1 : torEmb p r (σ2 y) ≠ (torEmbE p r u.1).1 := fun hc =>
            hA (torEmb_injective hr3 hr p hc)
          have hne2 : torEmb p r (σ2 y) ≠ torEmb p r (tip' u.1) := fun hc =>
            hB (torEmb_injective hr3 hr p hc)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hA hB]
  let A' := (Finset.univ : Finset (E' (r - 3))).biUnion fun e' => (w' e').image fun t => (e', t)
  let L' := A'.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
  let A := (Finset.univ : Finset (E' l)).biUnion fun e => (pushE p w' e).image fun t => (e, t)
  let L := A.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
  have hL'_mem (u : E' (r - 3) × ℝ) (hu : u ∈ L') : u.1 ∈ intE r := by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hu
    simp only [A', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hu
    obtain ⟨e', t, ht, rfl⟩ := hu
    by_contra hn; rw [hw' e' hn] at ht; exact Finset.notMem_empty _ ht
  have hmap_eq : L'.map (fun u => (torEmbE p r u.1, u.2)) = L := by
    have hinj : Function.Injective (fun u : E' (r - 3) × ℝ => (torEmbE p r u.1, u.2)) :=
      fun u1 u2 h => Prod.ext (torEmbE_injective hr3 hr p (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
    have hnd1 : (L'.map fun u => (torEmbE p r u.1, u.2)).Nodup :=
      ((List.mergeSort_perm _ _).nodup_iff.mpr A'.nodup_toList).map hinj
    have hnd2 : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList
    have hpw1 : (L'.map fun u => (torEmbE p r u.1, u.2)).Pairwise fun a b => a.2 ≤ b.2 := by
      rw [List.pairwise_map]
      exact (List.pairwise_mergeSort (le := fun a b : E' (r - 3) × ℝ => decide (a.2 ≤ b.2))
        (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) A'.toList).imp fun h => of_decide_eq_true h
    have hpw2 : L.Pairwise fun a b => a.2 ≤ b.2 :=
      (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
        (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) A.toList).imp fun h => of_decide_eq_true h
    have hiff (y : E' l × ℝ) : y ∈ L'.map (fun u => (torEmbE p r u.1, u.2)) ↔ y ∈ L := by
      simp only [List.mem_map, L', L, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, A', A,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨e', t, ht, rfl⟩, rfl⟩
        have he' : e' ∈ intE r := by by_contra hn; rw [hw' e' hn] at ht; exact Finset.notMem_empty _ ht
        exact ⟨torEmbE p r e', t, by rwa [pushE_apply_torEmbE hr3 hr p w' he'], rfl⟩
      · rintro ⟨e, t, ht, rfl⟩
        dsimp [pushE] at ht
        split_ifs at ht with hex
        · exact ⟨(hex.choose, t), ⟨hex.choose, t, ht, rfl⟩, Prod.ext hex.choose_spec.2 rfl⟩
        · exact absurd ht (Finset.notMem_empty _)
    have htie1 : ∀ a ∈ L'.map (fun u => (torEmbE p r u.1, u.2)),
        ∀ b ∈ L'.map (fun u => (torEmbE p r u.1, u.2)), a.2 = b.2 → a = b := by
      intro a ha b hb ht
      obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨u2, hu2, rfl⟩ := List.mem_map.mp hb
      rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hu1 hu2
      simp only [A', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hu1 hu2
      obtain ⟨e1, t1, ht1, rfl⟩ := hu1; obtain ⟨e2, t2, ht2, rfl⟩ := hu2
      exact Prod.ext (congrArg (torEmbE p r) (hnt e1 e2 t1 ht1 t2 ht2 ht)) ht
    have htie2 : ∀ a ∈ L, ∀ b ∈ L, a.2 = b.2 → a = b := fun a ha b hb =>
      htie1 a ((hiff a).mpr ha) b ((hiff b).mpr hb)
    exact eq_of_perm_lt_cd (f := Prod.snd) ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff)
      (pairwise_lt_of_le_nodup_cd hnd1 hpw1 htie1) (pairwise_lt_of_le_nodup_cd hnd2 hpw2 htie2)
  have := hstep L' hL'_mem 1 1 (fun _ => rfl) z
  rw [hmap_eq] at this; exact this

lemma len'_pushE_eq {l r : ℕ} (hr3 : 3 ≤ r) (hr : r ≤ l + 3) (p : X' l)
    (w' : W' (r - 3)) (hnt : noEdgeTie w') (hw' : ∀ e', e' ∉ intE r → w' e' = ∅) (z : X' (r - 3)) :
    len' (pushE p w') (torEmb p r z) = len' w' z := by
  have hpow (k : ℕ) : (perm' (pushE p w') ^ k) (torEmb p r z) = torEmb p r ((perm' w' ^ k) z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply, ih]
      exact perm'_pushE_eq hr3 hr p w' hnt hw' _
  have hiff (k : ℕ) : (perm' (pushE p w') ^ k) (torEmb p r z) = torEmb p r z ↔ (perm' w' ^ k) z = z := by
    rw [hpow]; exact (torEmb_injective hr3 hr p).eq_iff
  have hVr : V' (r - 3) ≤ V' l := by
    dsimp [V']; have : r - 3 + 3 = r := Nat.sub_add_cancel hr3; rw [this]
    exact Nat.pow_le_pow_left hr 3
  -- Both minimal positive periods are ≤ V' (r - 3) ≤ V' l!
  have hmin_eq : ∀ (n : ℕ), 0 < n → (perm' w' ^ n) z = z →
      ((List.range (V' l + 1)).filter fun k => decide (0 < k ∧ (perm' (pushE p w') ^ k) (torEmb p r z) = torEmb p r z)).headD 0 =
      ((List.range (V' (r - 3) + 1)).filter fun k => decide (0 < k ∧ (perm' w' ^ k) z = z)).headD 0 := by
    intro n hn hper
    let P (k : ℕ) : Prop := 0 < k ∧ (perm' w' ^ k) z = z
    have h1 : (List.range (V' l + 1)).filter (fun k => decide (0 < k ∧ (perm' (pushE p w') ^ k) (torEmb p r z) = torEmb p r z)) =
        (List.range (V' l + 1)).filter fun k => decide (P k) :=
      List.filter_congr fun k _ => by simp only [P, hiff]
    rw [h1]
    have hne : ((List.range (V' (r - 3) + 1)).filter fun k => decide (P k)) ≠ [] := by
      have hex : ∃ m, 0 < m ∧ m ≤ V' (r - 3) ∧ (perm' w' ^ m) z = z := by
        -- Pigeonhole on Fin (V' (r - 3) + 1) → X' (r - 3)
        let f : Fin (V' (r - 3) + 1) → X' (r - 3) := fun i => (perm' w' ^ i.val) z
        have hc : Fintype.card (X' (r - 3)) < Fintype.card (Fin (V' (r - 3) + 1)) := by
          simp [X', V']
        obtain ⟨i, j, hne', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
        · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
          have : (perm' w' ^ i.val) ((perm' w' ^ (j.val - i.val)) z) = (perm' w' ^ i.val) z := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]; exact heq.symm
          exact (perm' w' ^ i.val).injective this
        · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
          have : (perm' w' ^ j.val) ((perm' w' ^ (i.val - j.val)) z) = (perm' w' ^ j.val) z := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]; exact heq
          exact (perm' w' ^ j.val).injective this
      obtain ⟨m, hm0, hml, hmp⟩ := hex
      intro hemp
      have : m ∈ (List.range (V' (r - 3) + 1)).filter fun k => decide (P k) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [P, hm0, hmp]⟩
      rw [hemp] at this; simp at this
    have hsplit : List.range (V' l + 1) = List.range (V' (r - 3) + 1) ++
        (List.range (V' l - V' (r - 3))).map (fun k => V' (r - 3) + 1 + k) := by
      have : V' l + 1 = (V' (r - 3) + 1) + (V' l - V' (r - 3)) := by omega
      rw [this, List.range_add]
    rw [hsplit, List.filter_append]
    cases hl' : (List.range (V' (r - 3) + 1)).filter (fun k => decide (P k)) with
    | nil => exact absurd hl' hne
    | cons a as => simp
  have hper_ex : ∃ n, 0 < n ∧ (perm' w' ^ n) z = z := by
    let f : Fin (V' (r - 3) + 1) → X' (r - 3) := fun i => (perm' w' ^ i.val) z
    obtain ⟨i, j, hne', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [X', V'])
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
    · exact ⟨j.val - i.val, by omega, (perm' w' ^ i.val).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]; exact heq.symm)⟩
    · exact ⟨i.val - j.val, by omega, (perm' w' ^ j.val).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]; exact heq)⟩
  obtain ⟨n, hn, hp⟩ := hper_ex
  exact hmin_eq n hn hp

lemma poisEW_pushE_eq {l r : ℕ} (hr3 : 3 ≤ r) (hr : r < l + 3) (p : X' l)
    (a b : ℝ) (G : W' (r - 3) → ℝ) :
    let B := cubeSet p r
    poisEW (intEdges B) 0 1 a (fun w => wtAOn B b w * G (fun e' => if e' ∈ intE r then w (torEmbE p r e') else ∅)) =
    poisEW (intE r) 0 1 a (fun w' => wtA b w' * G w') := by
  intro B
  dsimp [poisEW]
  refine tsum_congr fun m => congrArg _ ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  let S1 := Finset.univ.filter fun e : Fin m → E' l => ∀ i, e i ∈ intEdges B
  let S2 := Finset.univ.filter fun e' : Fin m → E' (r - 3) => ∀ i, e' i ∈ intE r
  let hbij : {e' : Fin m → E' (r - 3) // e' ∈ S2} ≃ {e : Fin m → E' l // e ∈ S1} :=
    { toFun := fun e' => ⟨fun i => torEmbE p r (e'.1 i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        rw [← torEmbE_image_intE hr3 hr p]
        exact Finset.mem_image_of_mem _ ((Finset.mem_filter.mp e'.2).2 i)⟩⟩
      invFun := fun e => ⟨fun i => (by
          have h := (Finset.mem_filter.mp e.2).2 i
          rw [← torEmbE_image_intE hr3 hr p] at h
          exact (Finset.mem_image.mp h).choose),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          have h := (Finset.mem_filter.mp e.2).2 i
          rw [← torEmbE_image_intE hr3 hr p] at h
          exact (Finset.mem_image.mp h).choose_spec.1⟩⟩
      left_inv := fun e' => Subtype.ext (funext fun i => by
        dsimp
        exact torEmbE_injective hr3 hr.le p (by
          have h : torEmbE p r (e'.1 i) ∈ (intE r).image (torEmbE p r) :=
            Finset.mem_image_of_mem _ ((Finset.mem_filter.mp e'.2).2 i)
          exact (Finset.mem_image.mp h).choose_spec.2))
      right_inv := fun e => Subtype.ext (funext fun i => by
        dsimp
        have h := (Finset.mem_filter.mp e.2).2 i
        rw [← torEmbE_image_intE hr3 hr p] at h
        exact (Finset.mem_image.mp h).choose_spec.2) }
  symm
  rw [← Finset.sum_coe_sort S2, ← Finset.sum_coe_sort S1]
  refine Fintype.sum_equiv hbij _ _ fun e' => ?_
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
  have hbad : (volume : Measure (Fin m → ℝ)) {t | ∃ i j : Fin m, i ≠ j ∧ t i = t j} = 0 := by
    have : {t : Fin m → ℝ | ∃ i j : Fin m, i ≠ j ∧ t i = t j} =
        ⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j), {t : Fin m → ℝ | t i = t j} := by ext; simp
    rw [this]; exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => volume_diag_zero hij
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hbad) fun t ht _ => ?_
  have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
  have hnt_t : noEdgeTie (clock' e'.1 t) := noEdgeTie_clock'_of_inj e'.1 t hinj
  have hpush : pushE p (clock' e'.1 t) = clock' (fun i => torEmbE p r (e'.1 i)) t := by
    funext e; ext u
    by_cases hmem : ∃ e0 ∈ intE r, torEmbE p r e0 = e
    · obtain ⟨e0, he0, rfl⟩ := hmem
      rw [pushE_apply_torEmbE hr3 hr.le p _ he0]
      simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun i => and_congr_left fun _ => (torEmbE_injective hr3 hr.le p).eq_iff.symm
    · rw [pushE, dite_eq_right hmem]
      simp only [clock', Finset.notMem_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, false_iff, not_exists, not_and]
      intro i hi _; exact hmem ⟨e'.1 i, (Finset.mem_filter.mp e'.2).2 i, hi⟩
  have hpull : (fun e0 : E' (r - 3) => if e0 ∈ intE r then clock' (fun i => torEmbE p r (e'.1 i)) t (torEmbE p r e0) else ∅) =
      clock' e'.1 t := funext fun e0 => by
    by_cases he0 : e0 ∈ intE r
    · rw [ite_eq_left he0, ← hpush, pushE_apply_torEmbE hr3 hr.le p _ he0]
    · rw [ite_eq_right he0, clock'_support (fun i => (Finset.mem_filter.mp e'.2).2 i) t e0 he0]
  change wtA b (clock' e'.1 t) * G (clock' e'.1 t) =
    wtAOn B b (clock' (fun i => torEmbE p r (e'.1 i)) t) *
      G (fun e0 => if e0 ∈ intE r then clock' (fun i => torEmbE p r (e'.1 i)) t (torEmbE p r e0) else ∅)
  rw [hpull]
  congr 1
  have hnt_iff : noEdgeTie (clock' (fun i => torEmbE p r (e'.1 i)) t) ↔ noEdgeTie (clock' e'.1 t) := by
    rw [← hpush]
    constructor
    · intro h e1 e2 u1 hu1 u2 hu2 hu
      have he1 : e1 ∈ intE r := by by_contra hn; rw [clock'_support (Finset.mem_filter.mp e'.2).2 t e1 hn] at hu1; exact Finset.notMem_empty _ hu1
      have he2 : e2 ∈ intE r := by by_contra hn; rw [clock'_support (Finset.mem_filter.mp e'.2).2 t e2 hn] at hu2; exact Finset.notMem_empty _ hu2
      have := h (torEmbE p r e1) (torEmbE p r e2) u1
        (by rwa [pushE_apply_torEmbE hr3 hr.le p _ he1]) u2
        (by rwa [pushE_apply_torEmbE hr3 hr.le p _ he2]) hu
      exact torEmbE_injective hr3 hr.le p this
    · intro h e1 e2 u1 hu1 u2 hu2 hu
      dsimp [pushE] at hu1 hu2
      split_ifs at hu1 with h1
      · split_ifs at hu2 with h2
        · rw [← h1.choose_spec.2, ← h2.choose_spec.2]
          exact congrArg (torEmbE p r) (h h1.choose h2.choose u1 hu1 u2 hu2 hu)
        · exact absurd hu2 (Finset.notMem_empty _)
      · exact absurd hu1 (Finset.notMem_empty _)
  dsimp [wtAOn, wtA]
  by_cases hnt : noEdgeTie (clock' e'.1 t)
  · rw [ite_eq_left hnt, ite_eq_left (hnt_iff.mpr hnt), ← hpush]
    dsimp [wt']
    rw [show B = Finset.univ.image (torEmb p r) from (torEmb_range hr3 p).symm,
        Finset.prod_image (fun x _ y _ h => torEmb_injective hr3 hr.le p h)]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [len'_pushE_eq hr3 hr.le p _ hnt_t (clock'_support (Finset.mem_filter.mp e'.2).2 t) z]
  · rw [ite_eq_right hnt, ite_eq_right (mt hnt_iff.mp hnt)]

-- ============================================================================
-- Section 4: `wtAOn` factorization, `tally_swap` stability, and `cube_decouple`
-- ============================================================================

lemma poisBd_wtAOn {l : ℕ} (U : Finset (X' l)) (b : ℝ) : PoisBd (wtAOn U b) := by
  refine ⟨⟨(2 * Real.exp (|b| / 2)) ^ V' l, 1, by positivity, le_rfl, fun w => by
    rw [one_pow, mul_one, abs_of_pos (wtAOn_pos U b w)]; exact wtAOn_le_bound U b w⟩, fun n e => ?_⟩
  let ord (t : Fin n → ℝ) : Fin n × Fin n → Bool := fun p => decide (t p.1 ≤ t p.2)
  have hord_m : Measurable ord := measurable_pi_iff.mpr fun p => measurable_to_countable' fun c => by
    cases c
    · rw [show (fun t : Fin n → ℝ => decide (t p.1 ≤ t p.2)) ⁻¹' {false} = {t | t p.2 < t p.1} by ext; simp [not_le]]
      exact measurableSet_lt (measurable_pi_apply p.2) (measurable_pi_apply p.1)
    · rw [show (fun t : Fin n → ℝ => decide (t p.1 ≤ t p.2)) ⁻¹' {true} = {t | t p.1 ≤ t p.2} by ext; simp]
      exact measurableSet_le (measurable_pi_apply p.1) (measurable_pi_apply p.2)
  have hfac (t1 t2 : Fin n → ℝ) (ho : ord t1 = ord t2) :
      wtAOn U b (clock' e t1) = wtAOn U b (clock' e t2) := by
    have hle (i j : Fin n) : t1 i ≤ t1 j ↔ t2 i ≤ t2 j := by simpa [ord] using congrFun ho (i, j)
    have heq (i j : Fin n) : t1 i = t1 j ↔ t2 i = t2 j := by rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
    have hnt : noEdgeTie (clock' e t1) ↔ noEdgeTie (clock' e t2) := by
      constructor
      · intro h e1 e2 u1 hu1 u2 hu2 hu
        simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        obtain ⟨i1, hi1, rfl⟩ := hu1; obtain ⟨i2, hi2, rfl⟩ := hu2
        exact h e1 e2 (t1 i1) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i1, hi1, rfl⟩)
          (t1 i2) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i2, hi2, rfl⟩)
          ((heq i1 i2).mpr hu)
      · intro h e1 e2 u1 hu1 u2 hu2 hu
        simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        obtain ⟨i1, hi1, rfl⟩ := hu1; obtain ⟨i2, hi2, rfl⟩ := hu2
        exact h e1 e2 (t2 i1) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i1, hi1, rfl⟩)
          (t2 i2) (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i2, hi2, rfl⟩)
          ((heq i1 i2).mp hu)
    dsimp [wtAOn]
    by_cases h1 : noEdgeTie (clock' e t1)
    · rw [ite_eq_left h1, ite_eq_left (hnt.mp h1)]
      let reps : List (Fin n) :=
        ((List.finRange n).filter fun i => decide (∀ j : Fin n, t1 j = t1 i → i ≤ j)).mergeSort
          (fun i j => decide (t1 i ≤ t1 j))
      have hrep_pw (t : Fin n → ℝ) (ht : ∀ i j, t1 i ≤ t1 j ↔ t i ≤ t j) :
          (reps.map fun i => (e i, t i)).Pairwise fun a b => a.2 < b.2 := by
        have hp := List.pairwise_mergeSort (le := fun i j : Fin n => decide (t1 i ≤ t1 j))
          (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
          (by intro a b; simpa [decide_eq_true_eq] using le_total (t1 a) (t1 b))
          ((List.finRange n).filter fun i => decide (∀ j : Fin n, t1 j = t1 i → i ≤ j))
        have hnd : reps.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)
        rw [List.pairwise_map]
        refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
        have hle1 : t1 reps[a] ≤ t1 reps[b] := by simpa using List.pairwise_iff_getElem.mp hp a b ha hb hab
        have hne_idx : reps[a] ≠ reps[b] := fun he => (Nat.ne_of_lt hab) ((List.Nodup.getElem_inj_iff hnd).mp he)
        have hmin_a : ∀ j, t1 j = t1 reps[a] → reps[a] ≤ j := by
          simpa using (List.mem_filter.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem ha))).2
        have hmin_b : ∀ j, t1 j = t1 reps[b] → reps[b] ≤ j := by
          simpa using (List.mem_filter.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem hb))).2
        have hlt1 : t1 reps[a] < t1 reps[b] := lt_of_le_of_ne hle1 fun he => hne_idx (le_antisymm (hmin_a _ he.symm) (hmin_b _ he))
        exact not_le.mp fun h => (not_le.mpr hlt1) ((ht _ _).mpr h)
      have hrep_mem (t : Fin n → ℝ) (ht : ∀ i j, t1 i = t1 j ↔ t i = t j)
          (hnt' : noEdgeTie (clock' e t)) (z : E' l × ℝ) :
          z ∈ reps.map (fun i => (e i, t i)) ↔ z.2 ∈ clock' e t z.1 := by
        simp only [List.mem_map, clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl, rfl⟩
        · rintro ⟨i, hei, hti⟩
          let S := Finset.univ.filter fun j : Fin n => t1 j = t1 i
          have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let i0 := S.min' hSne
          have hi0_eq : t1 i0 = t1 i := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
          have hi0_mem : i0 ∈ reps := by
            rw [(List.mergeSort_perm _ _).mem_iff]
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact fun j hj => Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hi0_eq⟩)
          have hti0 : t i0 = z.2 := ((ht i0 i).mp hi0_eq).trans hti
          have hei0 : e i0 = z.1 := hnt' (e i0) z.1 (t i0)
            (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i0, rfl, rfl⟩)
            z.2 (by simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hei, hti⟩) hti0
          exact ⟨i0, hi0_mem, Prod.ext hei0 hti0⟩
      have hpeq : perm' (clock' e t1) = perm' (clock' e t2) := by
        rw [perm'_eq_of_strict_list _ _ (hrep_pw t1 fun _ _ => Iff.rfl) (hrep_mem t1 (fun _ _ => Iff.rfl) h1),
            perm'_eq_of_strict_list _ _ (hrep_pw t2 hle) (hrep_mem t2 heq (hnt.mp h1))]
        simp only [List.foldl_map]
      simp only [len', hpeq]
    · rw [ite_eq_right h1, ite_eq_right (mt hnt.mpr h1)]
  let pick (o : Fin n × Fin n → Bool) : ℝ :=
    if h : ∃ t : Fin n → ℝ, ord t = o then wtAOn U b (clock' e h.choose) else 1
  have hcomp : (fun t : Fin n → ℝ => wtAOn U b (clock' e t)) = pick ∘ ord := funext fun t => by
    dsimp [Function.comp_apply, pick]
    have hex : ∃ t' : Fin n → ℝ, ord t' = ord t := ⟨t, rfl⟩
    rw [dite_eq_left hex]; exact hfac t hex.choose hex.choose_spec.symm
  rw [hcomp]; exact (measurable_of_finite pick).comp hord_m

lemma intEdges_disjoint_of_disjoint {l : ℕ} {U1 U2 : Finset (X' l)} (h : Disjoint U1 U2) :
    Disjoint (intEdges U1) (intEdges U2) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  exact Finset.disjoint_left.mp h (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1

lemma wtA_split_intEdges {l n : ℕ} (B : Fin n → Finset (X' l))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (b : ℝ) {w : W' l}
    (hnt : noEdgeTie w)
    (hsupp : ∀ e, e ∉ (Finset.univ.biUnion fun j => intEdges (B j)) ∪
      intEdges ((Finset.univ.biUnion B)ᶜ) → w e = ∅) :
    let R : Finset (X' l) := (Finset.univ.biUnion B)ᶜ
    wtA b w = wtAOn R b (restrictW (intEdges R) w) *
      ∏ j : Fin n, wtAOn (B j) b (restrictW (intEdges (B j)) w) := by
  intro R
  have hnt_r (A : Finset (E' l)) : noEdgeTie (restrictW A w) := by
    intro e1 e2 u1 hu1 u2 hu2 hu
    dsimp [restrictW] at hu1 hu2
    split_ifs at hu1 with h1
    · split_ifs at hu2 with h2
      · exact hnt e1 e2 u1 hu1 u2 hu2 hu
      · exact absurd hu2 (Finset.notMem_empty _)
    · exact absurd hu1 (Finset.notMem_empty _)
  have hlen_part (U : Finset (X' l)) (hU_in : intEdges U ⊆ (Finset.univ.biUnion fun j => intEdges (B j)) ∪ intEdges R)
      (hU_out : ∀ e ∈ (Finset.univ.biUnion fun j => intEdges (B j)) ∪ intEdges R,
        e ∉ intEdges U → e.1 ∉ U ∧ tip' e ∉ U) :
      ∀ x ∈ U, len' w x = len' (restrictW (intEdges U) w) x := by
    let w1 := restrictW (intEdges U) w
    let w2 := restrictW (Finset.univ \ intEdges U) w
    have hw_eq : w = mergeW w1 w2 := funext fun e => by
      dsimp [mergeW, w1, w2, restrictW]; by_cases h : e ∈ intEdges U <;> simp [h]
    have h1 : ∀ e, e ∉ intEdges U → w1 e = ∅ := fun e he => by dsimp [w1, restrictW]; rw [ite_eq_right he]
    have h2 : ∀ e, (e.1 ∈ U ∨ tip' e ∈ U) → w2 e = ∅ := fun e he => by
      dsimp [w2, restrictW]; by_cases hmem : e ∈ intEdges U
      · simp [hmem]
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hmem, not_false_eq_true, ↓reduceIte]
        by_contra hne
        have hin : e ∈ (Finset.univ.biUnion fun j => intEdges (B j)) ∪ intEdges R := by
          by_contra hn; exact hne (hsupp e hn)
        have ⟨ho1, ho2⟩ := hU_out e hin hmem
        exact he.elim ho1 ho2
    have hagree : ∀ x ∈ U, perm' w x = perm' w1 x := fun x hx => by
      have hnt_m : noEdgeTie (mergeW w1 w2) := by rw [← hw_eq]; exact hnt
      rw [hw_eq]; exact perm'_apply_of_disjoint_supp hnt_m h1 h2 x hx
    have hstab : ∀ x ∈ U, perm' w x ∈ U := fun x hx => by
      rw [hagree x hx]; exact (perm'_stab_of_intEdges h1).1 x hx
    intro x hx; exact len'_eq_of_stabilize hagree hstab hx
  have hR_len : ∀ x ∈ R, len' w x = len' (restrictW (intEdges R) w) x :=
    hlen_part R Finset.subset_union_right fun e he hn => by
      rcases Finset.mem_union.mp he with hB | hR
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hB
        have ⟨ha, hb⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨fun h => (Finset.mem_compl.mp h) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩),
               fun h => (Finset.mem_compl.mp h) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hb⟩)⟩
      · exact absurd hR hn
  have hB_len (j : Fin n) : ∀ x ∈ B j, len' w x = len' (restrictW (intEdges (B j)) w) x :=
    hlen_part (B j) ((Finset.subset_biUnion_of_mem (fun k => intEdges (B k)) (Finset.mem_univ j)).trans Finset.subset_union_left)
      fun e he hn => by
        rcases Finset.mem_union.mp he with hB | hR
        · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hB
          have hne : k ≠ j := fun h => hn (h ▸ hk)
          have ⟨ha, hb⟩ := (Finset.mem_filter.mp hk).2
          exact ⟨Finset.disjoint_left.mp (hdisj k j hne) ha, Finset.disjoint_left.mp (hdisj k j hne) hb⟩
        · have ⟨ha, hb⟩ := (Finset.mem_filter.mp hR).2
          exact ⟨fun h => (Finset.mem_compl.mp ha) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩),
                 fun h => (Finset.mem_compl.mp hb) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)⟩
  dsimp [wtA, wt', wtAOn]
  rw [ite_eq_left hnt, ite_eq_left (hnt_r (intEdges R))]
  have hprod_eq : ∏ j : Fin n, (if noEdgeTie (restrictW (intEdges (B j)) w) then
        ∏ x ∈ B j, (2 * Real.cosh (b * (len' (restrictW (intEdges (B j)) w) x : ℝ) / 2)) ^
          ((1 : ℝ) / len' (restrictW (intEdges (B j)) w) x) else 1) =
      ∏ j : Fin n, ∏ x ∈ B j, (2 * Real.cosh (b * (len' (restrictW (intEdges (B j)) w) x : ℝ) / 2)) ^
          ((1 : ℝ) / len' (restrictW (intEdges (B j)) w) x) :=
    Finset.prod_congr rfl fun j _ => ite_eq_left (hnt_r (intEdges (B j)))
  rw [hprod_eq]
  have huniv : (Finset.univ : Finset (X' l)) = R ∪ Finset.univ.biUnion B := by
    ext x; simp [R]
  have hdisj_RB : Disjoint R (Finset.univ.biUnion B) := disjoint_compl_left
  have hpw : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint B :=
    fun i _ j _ hne => hdisj i j hne
  rw [huniv, Finset.prod_union hdisj_RB, Finset.prod_biUnion hpw]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x hx => ?_)
    (Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun x hx => ?_)
  · rw [hR_len x hx]
  · rw [hB_len j x hx]

lemma poisEW_intEdges_prod {l n : ℕ} (B : Fin n → Finset (X' l))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : Fin n → W' l → ℝ) (hG : ∀ j, PoisBd (G j)) :
    let R : Finset (X' l) := (Finset.univ.biUnion B)ᶜ
    let A : Finset (E' l) := (Finset.univ.biUnion fun j => intEdges (B j)) ∪ intEdges R
    poisEW A 0 1 a (fun w => wtA b w * ∏ j : Fin n, G j (restrictW (intEdges (B j)) w)) =
      poisEW (intEdges R) 0 1 a (wtAOn R b) *
        ∏ j : Fin n, poisEW (intEdges (B j)) 0 1 a (fun wj => wtAOn (B j) b wj * G j wj) := by
  intro R A
  have hpw_E : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun j => intEdges (B j)) :=
    fun i _ j _ hne => intEdges_disjoint_of_disjoint (hdisj i j hne)
  have hdisj_RE : Disjoint (Finset.univ.biUnion fun j => intEdges (B j)) (intEdges R) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h1
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1)
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
  -- Replace integrand a.e. using `wtA_split_intEdges`
  have hae : poisEW A 0 1 a (fun w => wtA b w * ∏ j : Fin n, G j (restrictW (intEdges (B j)) w)) =
      poisEW A 0 1 a (fun w => wtAOn R b (restrictW (intEdges R) w) *
        ∏ j : Fin n, (wtAOn (B j) b (restrictW (intEdges (B j)) w) * G j (restrictW (intEdges (B j)) w))) := by
    dsimp [poisEW]; refine tsum_congr fun m => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    split_ifs with he
    · refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
      have hbad : (volume : Measure (Fin m → ℝ)) {t | ∃ i j : Fin m, i ≠ j ∧ t i = t j} = 0 := by
        have : {t : Fin m → ℝ | ∃ i j : Fin m, i ≠ j ∧ t i = t j} =
            ⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j), {t : Fin m → ℝ | t i = t j} := by ext; simp
        rw [this]; exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
          measure_iUnion_null fun hij => volume_diag_zero hij
      refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hbad) fun t ht _ => ?_
      have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
      have hnt : noEdgeTie (clock' e t) := by
        intro e1 e2 u1 hu1 u2 hu2 hu
        simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        obtain ⟨i1, hi1, rfl⟩ := hu1; obtain ⟨i2, hi2, rfl⟩ := hu2
        rw [← hi1, ← hi2, hinj hu]
      rw [wtA_split_intEdges B hdisj b hnt (clock'_support he t), mul_assoc, ← Finset.prod_mul_distrib]
    · rfl
  rw [hae]
  have hB_bd : PoisBd (fun w => ∏ j : Fin n, (wtAOn (B j) b (restrictW (intEdges (B j)) w) * G j (restrictW (intEdges (B j)) w))) :=
    poisBd_finset_prod Finset.univ _ fun j _ =>
      poisBd_mul (poisEW_wtA_merge_prod_le.poisBd_restrictW' _ (poisBd_wtAOn (B j) b))
        (poisEW_wtA_merge_prod_le.poisBd_restrictW' _ (hG j))
  have hR_bd : PoisBd (fun w => wtAOn R b (restrictW (intEdges R) w)) :=
    poisEW_wtA_merge_prod_le.poisBd_restrictW' _ (poisBd_wtAOn R b)
  rw [poisEW_union_edge hdisj_RE zero_le_one ha (poisBd_mul hR_bd hB_bd)]
  have hsplit : poisEW (Finset.univ.biUnion fun j => intEdges (B j)) 0 1 a (fun w1 =>
        poisEW (intEdges R) 0 1 a (fun w2 =>
          wtAOn R b (restrictW (intEdges R) (mergeW w1 w2)) *
          ∏ j : Fin n, (wtAOn (B j) b (restrictW (intEdges (B j)) (mergeW w1 w2)) *
            G j (restrictW (intEdges (B j)) (mergeW w1 w2))))) =
      poisEW (Finset.univ.biUnion fun j => intEdges (B j)) 0 1 a (fun w1 =>
        (∏ j : Fin n, (wtAOn (B j) b (restrictW (intEdges (B j)) w1) * G j (restrictW (intEdges (B j)) w1))) *
        poisEW (intEdges R) 0 1 a (wtAOn R b)) := by
    refine poisEW_congr_supp fun w1 hw1 => ?_
    have hinner : poisEW (intEdges R) 0 1 a (fun w2 =>
          wtAOn R b (restrictW (intEdges R) (mergeW w1 w2)) *
          ∏ j : Fin n, (wtAOn (B j) b (restrictW (intEdges (B j)) (mergeW w1 w2)) *
            G j (restrictW (intEdges (B j)) (mergeW w1 w2)))) =
        poisEW (intEdges R) 0 1 a (fun w2 =>
          (∏ j : Fin n, (wtAOn (B j) b (restrictW (intEdges (B j)) w1) *
            G j (restrictW (intEdges (B j)) w1))) * wtAOn R b w2) :=
      poisEW_congr_supp fun w2 hw2 => by
      have h2 := restrictW_mergeW_left hdisj_RE hw1 hw2
      have hp (j : Fin n) : restrictW (intEdges (B j)) (mergeW w1 w2) = restrictW (intEdges (B j)) w1 :=
        funext fun e => by
          dsimp [restrictW]; by_cases he : e ∈ intEdges (B j)
          · have hnotR : e ∉ intEdges R := Finset.disjoint_left.mp hdisj_RE
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩)
            simp [he, mergeW, hw2 e hnotR]
          · simp [he]
      rw [h2]; simp_rw [hp]; rw [mul_comm]
    rw [hinner, poisEW_mul_const]
  rw [hsplit]
  have hpull : (poisEW (Finset.univ.biUnion fun j => intEdges (B j)) 0 1 a fun w1 =>
      (∏ j : Fin n, wtAOn (B j) b (restrictW (intEdges (B j)) w1) * G j (restrictW (intEdges (B j)) w1)) *
        poisEW (intEdges R) 0 1 a (wtAOn R b)) =
      poisEW (intEdges R) 0 1 a (wtAOn R b) *
      poisEW (Finset.univ.biUnion fun j => intEdges (B j)) 0 1 a fun w1 =>
        ∏ j : Fin n, wtAOn (B j) b (restrictW (intEdges (B j)) w1) * G j (restrictW (intEdges (B j)) w1) := by
    rw [← poisEW_mul_const]
    exact poisEW_congr_supp fun _ _ => mul_comm _ _
  rw [hpull, poisEW_biUnion_prod Finset.univ (fun j => intEdges (B j)) hpw_E zero_le_one ha
    (fun j wj => wtAOn (B j) b wj * G j wj)
    (fun j _ => poisBd_mul (poisBd_wtAOn (B j) b) (hG j))]

lemma tally_remove_one {l : ℕ} (v : X' l → ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ z, |v z| ≤ M)
    (k : ℕ) (L1 L2 : List (E' l)) (e : E' l) :
    |FTOD.EndWindow.tally v k ((L1 ++ [e] ++ L2).foldl (fun q a => q.trans (FTOD.tau l a)) 1) -
     FTOD.EndWindow.tally v k ((L1 ++ L2).foldl (fun q a => q.trans (FTOD.tau l a)) 1)| ≤ 2 * M * (k : ℝ) := by
  let σ : Equiv.Perm (X' l) := L1.foldl (fun q a => q.trans (FTOD.tau l a)) 1
  let ρ : Equiv.Perm (X' l) := L2.foldl (fun q a => q.trans (FTOD.tau l a)) 1
  have hfold_mul (M' : List (E' l)) (p : Equiv.Perm (X' l)) :
      M'.foldl (fun q a => q.trans (FTOD.tau l a)) p =
      (M'.foldl (fun q a => q.trans (FTOD.tau l a)) 1) * p := by
    induction M' generalizing p with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldl_cons]
      have h1a : Equiv.trans (1 : Equiv.Perm (X' l)) (FTOD.tau l a) = FTOD.tau l a := rfl
      rw [h1a, ih (p.trans (FTOD.tau l a)), ih (FTOD.tau l a)]
      apply Equiv.ext; intro x; simp [Equiv.Perm.mul_apply, Equiv.trans_apply]
  have hfull : (L1 ++ [e] ++ L2).foldl (fun q a => q.trans (FTOD.tau l a)) 1 =
      (ρ * σ) * Equiv.swap (σ⁻¹ e.1) (σ⁻¹ (tip' e)) := by
    rw [List.append_assoc, List.singleton_append, List.foldl_append, List.foldl_cons, hfold_mul]
    apply Equiv.ext; intro x
    change ρ (Equiv.swap e.1 (tip' e) (σ x)) = ρ (σ (Equiv.swap (σ⁻¹ e.1) (σ⁻¹ (tip' e)) x))
    congr 1
    have hinv_def : σ⁻¹ = σ.symm := rfl
    rw [hinv_def]
    by_cases hA : x = σ.symm e.1
    · subst hA; rw [Equiv.swap_apply_left, σ.apply_symm_apply, Equiv.swap_apply_left, σ.apply_symm_apply]
    · by_cases hB : x = σ.symm (tip' e)
      · subst hB; rw [Equiv.swap_apply_right, σ.apply_symm_apply, Equiv.swap_apply_right, σ.apply_symm_apply]
      · have h1 : σ x ≠ e.1 := fun h => hA (by rw [← h, σ.symm_apply_apply])
        have h2 : σ x ≠ tip' e := fun h => hB (by rw [← h, σ.symm_apply_apply])
        rw [Equiv.swap_apply_of_ne_of_ne hA hB, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hrest : (L1 ++ L2).foldl (fun q a => q.trans (FTOD.tau l a)) 1 = ρ * σ := by
    rw [List.foldl_append, hfold_mul]
  rw [hfull, hrest]
  have h1 := FTOD.EndWindow.tally_swap v hM hv k (ρ * σ) (σ⁻¹ e.1) (σ⁻¹ (tip' e))
  have h2 := FTOD.EndWindow.tally_swap v hM hv k ((ρ * σ) * Equiv.swap (σ⁻¹ e.1) (σ⁻¹ (tip' e))) (σ⁻¹ e.1) (σ⁻¹ (tip' e))
  have hinv : ((ρ * σ) * Equiv.swap (σ⁻¹ e.1) (σ⁻¹ (tip' e))) * Equiv.swap (σ⁻¹ e.1) (σ⁻¹ (tip' e)) = ρ * σ := by
    apply Equiv.ext; intro x; simp [Equiv.Perm.mul_apply]
  rw [hinv] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma tally_filter_diff_le' {l : ℕ} (v : X' l → ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ z, |v z| ≤ M)
    (k : ℕ) (L : List (E' l)) (p : E' l → Bool) :
    |FTOD.EndWindow.tally v k (L.foldl (fun q a => q.trans (FTOD.tau l a)) 1) -
     FTOD.EndWindow.tally v k ((L.filter p).foldl (fun q a => q.trans (FTOD.tau l a)) 1)| ≤
    2 * M * (k : ℝ) * ((L.filter fun a => !p a).length : ℝ) := by
  suffices h : ∀ (m : ℕ) (L : List (E' l)), (L.filter fun a => !p a).length = m →
      |FTOD.EndWindow.tally v k (L.foldl (fun q a => q.trans (FTOD.tau l a)) 1) -
       FTOD.EndWindow.tally v k ((L.filter p).foldl (fun q a => q.trans (FTOD.tau l a)) 1)| ≤
      2 * M * (k : ℝ) * (m : ℝ) from h _ L rfl
  intro m; induction m with
  | zero =>
    intro L h0
    have hall : ∀ a ∈ L, p a = true := by
      intro a ha; by_contra hne
      simp only [Bool.not_eq_true] at hne
      have : a ∈ L.filter (fun b => !p b) := List.mem_filter.mpr ⟨ha, by simp [hne]⟩
      rw [List.length_eq_zero_iff.mp h0] at this; simp at this
    rw [List.filter_eq_self.mpr hall]; simp
  | succ m ih =>
    intro L hm
    have hne : L.filter (fun a => !p a) ≠ [] := by
      intro h; rw [h] at hm; simp at hm
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨heL, hep⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true'] at hep
    obtain ⟨L1, L2, rfl⟩ := List.append_of_mem heL
    have hfilt_eq : ((L1 ++ e :: L2).filter p) = (L1 ++ L2).filter p := by
      simp [List.filter_append, hep]
    have hlen_eq : ((L1 ++ L2).filter fun a => !p a).length = m := by
      rw [List.filter_append, List.filter_cons, show (!p e) = true by simp [hep]] at hm
      simp only [↓reduceIte, List.length_append, List.length_cons] at hm
      rw [List.filter_append, List.length_append]; omega
    have h1 := tally_remove_one v hM hv k L1 L2 e
    rw [List.append_assoc, List.singleton_append] at h1
    rw [hfilt_eq]
    calc _ ≤ |FTOD.EndWindow.tally v k ((L1 ++ e :: L2).foldl (fun q a => q.trans (FTOD.tau l a)) 1) -
              FTOD.EndWindow.tally v k ((L1 ++ L2).foldl (fun q a => q.trans (FTOD.tau l a)) 1)| +
             |FTOD.EndWindow.tally v k ((L1 ++ L2).foldl (fun q a => q.trans (FTOD.tau l a)) 1) -
              FTOD.EndWindow.tally v k (((L1 ++ L2).filter p).foldl (fun q a => q.trans (FTOD.tau l a)) 1)| :=
            abs_sub_le _ _ _
      _ ≤ 2 * M * (k : ℝ) + 2 * M * (k : ℝ) * (m : ℝ) := add_le_add h1 (ih (L1 ++ L2) hlen_eq)
      _ = 2 * M * (k : ℝ) * ((m + 1 : ℕ) : ℝ) := by push_cast; ring

lemma long_sum_diff_le_tickCount {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {w1 w2 : W' l} (hnt : noEdgeTie (mergeW w1 w2))
    (h1 : ∀ e, e ∉ A → w1 e = ∅) (h2 : ∀ e, e ∉ B → w2 e = ∅)
    (_htie : ∀ e1 e2 u1 u2, u1 ∈ w1 e1 → u2 ∈ w2 e2 → u1 ≠ u2)
    (U : Finset (X' l)) (k : ℕ) :
    |∑ x ∈ U, ((if k < len' (mergeW w1 w2) x then (1 : ℝ) else 0) -
               (if k < len' w1 x then (1 : ℝ) else 0))| ≤ 2 * (k : ℝ) * (tickCount B w2 : ℝ) := by
  let v : X' l → ℝ := fun x => if x ∈ U then 1 else 0
  have hv (z : X' l) : |v z| ≤ 1 := by dsimp [v]; split_ifs <;> norm_num
  have htally_eq (w : W' l) :
      FTOD.EndWindow.tally v k (perm' w) = ∑ x ∈ U, if k < len' w x then (1 : ℝ) else 0 := by
    dsimp [FTOD.EndWindow.tally, v]
    have halive (x : X' l) : FTOD.Alive (perm' w) x k ↔ k < len' w x := by
      let S := (List.range (V' l + 1)).filter fun m => decide (0 < m ∧ (perm' w ^ m) x = x)
      have hSne : S ≠ [] := by
        let f : Fin (V' l + 1) → X' l := fun i => (perm' w ^ i.val) x
        obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [X', V'])
        have hex : ∃ m, 0 < m ∧ m ≤ V' l ∧ (perm' w ^ m) x = x := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ⟨j.val - i.val, by omega, by omega, (perm' w ^ i.val).injective (by
              rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]; exact heq.symm)⟩
          · exact ⟨i.val - j.val, by omega, by omega, (perm' w ^ j.val).injective (by
              rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]; exact heq)⟩
        obtain ⟨m, hm0, hml, hmp⟩ := hex
        intro he; have hm : m ∈ S := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hm0, hmp]⟩
        rw [he] at hm; simp at hm
      cases hS : S with
      | nil => exact absurd hS hSne
      | cons a as =>
        have hlen : len' w x = a := by change S.headD 0 = a; rw [hS]; rfl
        have haS : a ∈ S := by rw [hS]; simp
        have ⟨ha_r, ha_p⟩ := List.mem_filter.mp haS
        have ⟨ha0, hapa⟩ := of_decide_eq_true ha_p
        have ha_le : a ≤ V' l := by have := List.mem_range.mp ha_r; omega
        have hpw : S.Pairwise (· < ·) := List.pairwise_lt_range.filter _
        rw [hS, List.pairwise_cons] at hpw
        rw [hlen]
        constructor
        · intro ha_al; by_contra hge; exact ha_al a ha0 (not_lt.mp hge) hapa
        · intro hk j hj0 hjk hjeq
          have hjS : j ∈ S := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hj0, hjeq]⟩
          rw [hS, List.mem_cons] at hjS
          rcases hjS with rfl | hjas
          · omega
          · have := hpw.1 j hjas; omega
    simp_rw [halive]
    rw [show (∑ x : X' l, if k < len' w x then (if x ∈ U then (1 : ℝ) else 0) else 0) =
        ∑ x : X' l, if x ∈ U then (if k < len' w x then (1 : ℝ) else 0) else 0 from
        Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl]
    simp
  let P := (Finset.univ : Finset (E' l)).biUnion fun e => (mergeW w1 w2 e).image fun t => (e, t)
  let L := (P.toList.mergeSort fun a b => decide (a.2 ≤ b.2)).map Prod.fst
  let P1 := (Finset.univ : Finset (E' l)).biUnion fun e => (w1 e).image fun t => (e, t)
  let L1 := (P1.toList.mergeSort fun a b => decide (a.2 ≤ b.2)).map Prod.fst
  have hp_eq : L.filter (fun e => decide (e ∈ A)) = L1 := by
    let Q := P.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
    let Q1 := P1.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
    have hq : Q.filter (fun z => decide (z.1 ∈ A)) = Q1 := by
      have hnd1 : (Q.filter fun z => decide (z.1 ∈ A)).Nodup :=
        ((List.mergeSort_perm _ _).nodup_iff.mpr P.nodup_toList).filter _
      have hnd2 : Q1.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr P1.nodup_toList
      have hpw1 : (Q.filter fun z => decide (z.1 ∈ A)).Pairwise fun a b => a.2 ≤ b.2 :=
        ((List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
          (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
          (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) P.toList).imp fun h => of_decide_eq_true h).filter _
      have hpw2 : Q1.Pairwise fun a b => a.2 ≤ b.2 :=
        (List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
          (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
          (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) P1.toList).imp fun h => of_decide_eq_true h
      have hiff (z : E' l × ℝ) : z ∈ Q.filter (fun z => decide (z.1 ∈ A)) ↔ z ∈ Q1 := by
        simp only [Q, Q1, List.mem_filter, decide_eq_true_eq, (List.mergeSort_perm _ _).mem_iff,
          Finset.mem_toList, P, P1, mergeW, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_union]
        constructor
        · rintro ⟨⟨e, t, ht | ht, rfl⟩, heA⟩
          · exact ⟨e, t, ht, rfl⟩
          · exact absurd ht (by rw [h2 e (Finset.disjoint_left.mp hAB heA)]; exact Finset.notMem_empty _)
        · rintro ⟨e, t, ht, rfl⟩
          have heA : e ∈ A := by by_contra hn; rw [h1 e hn] at ht; exact Finset.notMem_empty _ ht
          exact ⟨⟨e, t, Or.inl ht, rfl⟩, heA⟩
      have htie_Q (z1 z2 : E' l × ℝ) (hz1 : z1 ∈ Q) (hz2 : z2 ∈ Q) (ht : z1.2 = z2.2) : z1 = z2 := by
        rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hz1 hz2
        simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hz1 hz2
        obtain ⟨e1, t1, ht1, rfl⟩ := hz1; obtain ⟨e2, t2, ht2, rfl⟩ := hz2
        exact Prod.ext (hnt e1 e2 t1 ht1 t2 ht2 ht) ht
      exact eq_of_perm_lt_cd (f := Prod.snd) ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff)
        (pairwise_lt_of_le_nodup_cd hnd1 hpw1 fun a ha b hb => htie_Q a b (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
        (pairwise_lt_of_le_nodup_cd hnd2 hpw2 fun a ha b hb =>
          htie_Q a b (List.mem_filter.mp ((hiff a).mpr ha)).1 (List.mem_filter.mp ((hiff b).mpr hb)).1)
    change (Q.map Prod.fst).filter (fun e => decide (e ∈ A)) = Q1.map Prod.fst
    rw [List.filter_map, show ((fun e => decide (e ∈ A)) ∘ Prod.fst) = fun z : E' l × ℝ => decide (z.1 ∈ A) from rfl, hq]
  have hcnt : (L.filter fun e => !decide (e ∈ A)).length = tickCount B w2 := by
    let Q := P.toList.mergeSort fun a b => decide (a.2 ≤ b.2)
    let P2 := (Finset.univ : Finset (E' l)).biUnion fun e => (w2 e).image fun t => (e, t)
    have hq_perm : (Q.filter fun z => !decide (z.1 ∈ A)).Perm P2.toList := by
      have hnd1 : (Q.filter fun z => !decide (z.1 ∈ A)).Nodup :=
        ((List.mergeSort_perm _ _).nodup_iff.mpr P.nodup_toList).filter _
      have hnd2 : P2.toList.Nodup := P2.nodup_toList
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro z; simp only [Q, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
        (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, P, P2, mergeW, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨⟨e, t, ht | ht, rfl⟩, hna⟩
        · exact absurd ht (by rw [h1 e hna]; exact Finset.notMem_empty _)
        · exact ⟨e, t, ht, rfl⟩
      · rintro ⟨e, t, ht, rfl⟩
        have heB : e ∈ B := by by_contra hn; rw [h2 e hn] at ht; exact Finset.notMem_empty _ ht
        exact ⟨⟨e, t, Or.inr ht, rfl⟩, Finset.disjoint_right.mp hAB heB⟩
    have hP2_card : P2.card = tickCount B w2 := by
      dsimp [P2, tickCount]
      rw [Finset.card_biUnion]
      · rw [show (∑ e : E' l, ((w2 e).image fun t => (e, t)).card) = ∑ e : E' l, (w2 e).card from
          Finset.sum_congr rfl fun e _ => Finset.card_image_of_injective _ fun _ _ h => (Prod.ext_iff.mp h).2]
        rw [← Finset.sum_subset (Finset.subset_univ B) fun e _ heB => by rw [h2 e heB, Finset.card_empty]]
      · intro e1 _ e2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
        exact hne (congrArg Prod.fst heq).symm
    change ((Q.map Prod.fst).filter fun e => !decide (e ∈ A)).length = _
    rw [List.filter_map, List.length_map,
        show ((fun e => !decide (e ∈ A)) ∘ Prod.fst) = fun z : E' l × ℝ => !decide (z.1 ∈ A) from rfl,
        hq_perm.length_eq, Finset.length_toList, hP2_card]
  have hp1 : perm' (mergeW w1 w2) = L.foldl (fun q a => q.trans (FTOD.tau l a)) 1 := by
    dsimp [perm', L, P]; rw [List.foldl_map]; rfl
  have hp2 : perm' w1 = L1.foldl (fun q a => q.trans (FTOD.tau l a)) 1 := by
    dsimp [perm', L1, P1]; rw [List.foldl_map]; rfl
  rw [Finset.sum_sub_distrib, ← htally_eq (mergeW w1 w2), ← htally_eq w1, hp1, hp2, ← hp_eq]
  simpa only [mul_one, hcnt] using tally_filter_diff_le' v zero_le_one hv k L (fun e => decide (e ∈ A))

-- ============================================================================
-- Section 5: Disjoint-cube decoupling theorems (both `none` and `some k`)
-- ============================================================================

lemma bdry_sum_le_twice {l n : ℕ} (B : Fin n → Finset (X' l))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (w : W' l) :
    ∑ j : Fin n, tickCount (bdryEdges (B j)) w ≤
      2 * tickCount (Finset.univ.biUnion fun j => bdryEdges (B j)) w := by
  let Bbd := Finset.univ.biUnion fun j => bdryEdges (B j)
  calc ∑ j : Fin n, ∑ e ∈ bdryEdges (B j), (w e).card
      = ∑ j : Fin n, ∑ e ∈ Bbd, if e ∈ bdryEdges (B j) then (w e).card else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j))]
    _ = ∑ e ∈ Bbd, ∑ j : Fin n, if e ∈ bdryEdges (B j) then (w e).card else 0 := Finset.sum_comm
    _ ≤ ∑ e ∈ Bbd, 2 * (w e).card := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hcard : (Finset.univ.filter fun j : Fin n => e ∈ bdryEdges (B j)).card ≤ 2 := by
          let S1 := Finset.univ.filter fun j : Fin n => e.1 ∈ B j
          let S2 := Finset.univ.filter fun j : Fin n => tip' e ∈ B j
          have hsub : (Finset.univ.filter fun j : Fin n => e ∈ bdryEdges (B j)) ⊆ S1 ∪ S2 := by
            intro j hj
            simp only [bdryEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
          have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj i j hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
          have hc2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj i j hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard
    _ = 2 * tickCount Bbd w := by rw [← Finset.mul_sum]; rfl

lemma union_intEdges_bdry_disj {l n : ℕ} (B : Fin n → Finset (X' l))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    let R : Finset (X' l) := (Finset.univ.biUnion B)ᶜ
    let A : Finset (E' l) := (Finset.univ.biUnion fun j => intEdges (B j)) ∪ intEdges R
    let Bbd : Finset (E' l) := Finset.univ.biUnion fun j => bdryEdges (B j)
    Disjoint A Bbd ∧ A ∪ Bbd = (Finset.univ : Finset (E' l)) := by
  intro R A Bbd
  constructor
  · rw [Finset.disjoint_left]; intro e hA hB
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hB
    have hjb := (Finset.mem_filter.mp hj).2
    rcases Finset.mem_union.mp hA with hI | hR
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hI
      have ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
      rcases hjb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hkj : k = j
        · subst hkj; exact h2 hk2
        · exact Finset.disjoint_left.mp (hdisj k j hkj) hk1 h1
      · by_cases hkj : k = j
        · subst hkj; exact h1 hk1
        · exact Finset.disjoint_left.mp (hdisj k j hkj) hk2 h2
    · have ⟨hr1, hr2⟩ := (Finset.mem_filter.mp hR).2
      rcases hjb with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (Finset.mem_compl.mp hr1) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h1⟩)
      · exact (Finset.mem_compl.mp hr2) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h2⟩)
  · ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : e.1 ∈ Finset.univ.biUnion B
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h1
      by_cases h2 : tip' e ∈ B j
      · left; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, h2⟩⟩)
      · right; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hj, h2⟩⟩⟩
    · by_cases h2 : tip' e ∈ Finset.univ.biUnion B
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
        have h1' : e.1 ∉ B j := fun hc => h1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hc⟩)
        right; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h1', hj⟩⟩⟩
      · left; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr h1, Finset.mem_compl.mpr h2⟩)

lemma exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    _ ≤ 3 * 3 := mul_le_mul h1.le h1.le (Real.exp_pos _).le (by norm_num)
    _ = 9 := by norm_num

lemma poisEW_intE_av_le_torus {r : ℕ} (hr3 : 3 ≤ r) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {G : W' (r - 3) → ℝ} (hG : PoisBd G) (hGnn : ∀ w, 0 ≤ G w) :
    poisEW (intE r) 0 1 a (fun w' => wtA b w' * G w') / poisEW (intE r) 0 1 a (wtA b) ≤
      Real.exp (6 * a * (r : ℝ) ^ 2) * av' (r - 3) a b (fun w => G (restrictW (intE r) w)) := by
  have hdisj : Disjoint (intE r) (wrapE r) := disjoint_compl_left
  have hunion : intE r ∪ wrapE r = (Finset.univ : Finset (E' (r - 3))) := by
    ext e; simp [intE]
  have hZ_in_pos : 0 < poisEW (intE r) 0 1 a (wtA b) := by
    have h0 := poisEW_zero_term_le (A := intE r) (lo := 0) (hi := 1) (a := a) zero_le_one ha
      (poisBd_wtA b) (fun w => (wtA_pos b w).le)
    linarith [wtA_pos (l := r - 3) b (fun _ => ∅)]
  have hZ_up : raw' (r - 3) a b (fun _ => 1) ≤
      Real.exp (6 * a * (r : ℝ) ^ 2) * poisEW (intE r) 0 1 a (wtA b) := by
    rw [raw'_eq_poisEW_wtA]
    have h1 := poisEW_wtA_merge_le hdisj zero_le_one ha b
      (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
      (fun _ => zero_le_one)
    simp_rw [mul_one] at h1
    rw [hunion, poisEW_pow_tick_eq (wrapE r) zero_le_one (by norm_num : (1 : ℝ) ≤ 4),
        sub_zero, mul_one, wrapE_card hr3] at h1
    simp_rw [mul_one]
    calc poisEW Finset.univ 0 1 a (wtA b)
        ≤ poisEW (intE r) 0 1 a (wtA b) * Real.exp (a / 2 * 4 * ((3 * r ^ 2 : ℕ) : ℝ)) := h1
      _ = Real.exp (6 * a * (r : ℝ) ^ 2) * poisEW (intE r) 0 1 a (wtA b) := by push_cast; ring_nf
  have hnum_le : poisEW (intE r) 0 1 a (fun w' => wtA b w' * G w') ≤
      raw' (r - 3) a b (fun w => G (restrictW (intE r) w)) := by
    rw [raw'_eq_poisEW_wtA, ← hunion]
    exact poisEW_wtA_ge_subset hdisj zero_le_one ha b hG hGnn
  have hZ_pos : 0 < raw' (r - 3) a b (fun _ => 1) := raw'_one_pos_cd ha b
  dsimp [av']
  rw [div_le_iff₀ hZ_in_pos]
  calc poisEW (intE r) 0 1 a (fun w' => wtA b w' * G w')
      ≤ raw' (r - 3) a b (fun w => G (restrictW (intE r) w)) := hnum_le
    _ = (raw' (r - 3) a b (fun w => G (restrictW (intE r) w)) / raw' (r - 3) a b (fun _ => 1)) *
          raw' (r - 3) a b (fun _ => 1) := (div_mul_cancel₀ _ hZ_pos.ne').symm
    _ ≤ (raw' (r - 3) a b (fun w => G (restrictW (intE r) w)) / raw' (r - 3) a b (fun _ => 1)) *
          (Real.exp (6 * a * (r : ℝ) ^ 2) * poisEW (intE r) 0 1 a (wtA b)) :=
        mul_le_mul_of_nonneg_left hZ_up
          (div_nonneg (raw'_nonneg ha b (fun _ => hGnn _)) hZ_pos.le)
    _ = Real.exp (6 * a * (r : ℝ) ^ 2) *
          (raw' (r - 3) a b (fun w => G (restrictW (intE r) w)) / raw' (r - 3) a b (fun _ => 1)) *
          poisEW (intE r) 0 1 a (wtA b) := by ring

theorem cube_decouple_none (S : Finset EI') {β : ℝ} (hβ : 0 < β)
    (F : ViewC S → ℝ) (hFm : Measurable[msViewC S] F) {M : ℝ} (hM : 0 < M) (hF : ∀ z, |F z| ≤ M)
    (μ : ℝ) (hμ : |μ| ≤ M) {ε : ℝ} (hε : 0 < ε)
    {c_t : ℝ} (hc_t : 0 < c_t) {N_t : ℕ}
    (h_tor : ∀ l' ≥ N_t, ∀ coeff : X' l' → ℝ, (∀ x, |coeff x| ≤ 1) →
      av' l' β 0 (fun w =>
        if ε / 2 * (V' l' : ℝ) < |∑ x : X' l', coeff x * (F (FCCC.CB7.view' S x w) - μ)| then 1 else 0) ≤
      Real.exp (-c_t * (V' l' : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ min 1 (β / 2) ∧
      ∀ (l : ℕ) (a b : ℝ), 0 < a → |a - β| ≤ δ → |b| ≤ δ →
      ∀ r : ℕ, r₀ ≤ r → 0 < r → r ≤ l + 3 →
      ∀ n : ℕ, ∀ p : Fin n → X' l,
      (∀ i j, i ≠ j → Disjoint (cubeSet (p i) r) (cubeSet (p j) r)) →
      av' l a b (fun w =>
        if ∀ j : Fin n,
          ε < |((cubeSet (p j) r).card : ℝ)⁻¹ * (∑ x ∈ cubeSet (p j) r, F (FCCC.CB7.view' S x w)) - μ|
        then 1 else 0) ≤ Real.exp (-c * (n : ℝ) * (r : ℝ) ^ 3) := by
  let η : ℝ := c_t / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ_pos, hδ_min, htrans⟩ := param_transfer_le hβ hη
  let L₀ : ℕ := 2 * radOf S + 2
  let c1 : ℝ := min (c_t / 2) 2
  have hc1 : 0 < c1 := lt_min (by positivity) (by norm_num)
  let r₀ : ℕ := max (max (N_t + 3) (2 * L₀ + 1)) (max (⌈24 * (L₀ : ℝ) * M / ε⌉₊ + 1) (⌈(18 * (β + 1) + 2) / (c1 / 2)⌉₊ + 1))
  refine ⟨c1 / 2, by positivity, r₀, δ, hδ_pos, hδ_min, ?_⟩
  intro l a b ha hab hbb r hr0 _ hr_le n p hdisj
  have hr_Nt : N_t ≤ r - 3 := by
    have : N_t + 3 ≤ r₀ := (le_max_left _ _).trans (le_max_left _ _); omega
  have hr_L0 : 2 * L₀ + 1 ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr0
  have hr3 : 3 ≤ r := by omega
  have hr_bdry : 24 * (L₀ : ℝ) * M / ε ≤ (r : ℝ) := by
    have h1 : (⌈24 * (L₀ : ℝ) * M / ε⌉₊ : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (((le_max_left _ _).trans (le_max_right _ _)).trans hr0)
    exact (Nat.le_ceil _).trans h1
  have hr_exp : (18 * (β + 1) + 2) / (c1 / 2) ≤ (r : ℝ) := by
    have h1 : (⌈(18 * (β + 1) + 2) / (c1 / 2)⌉₊ : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (((le_max_right _ _).trans (le_max_right _ _)).trans hr0)
    exact (Nat.le_ceil _).trans h1
  have ha_ub : a ≤ β + 1 := by linarith [(abs_le.mp hab).2, min_le_left (1 : ℝ) (β / 2)]
  have hZ_pos : 0 < raw' l a b (fun _ => 1) := raw'_one_pos_cd ha.le b
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, IsEmpty.forall_iff, ↓reduceIte]
    dsimp [av']; rw [div_le_one hZ_pos]
  have hV_eq : V' (r - 3) = r ^ 3 := by dsimp [V']; rw [Nat.sub_add_cancel hr3]
  by_cases hr_lt : r < l + 3
  swap
  have hr_eq : r = l + 3 := by omega
  · have hcube_univ (j : Fin n) : cubeSet (p j) r = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [cubeSet_card hr_le (p j), hr_eq]; simp [X'])
    match n with
    | 0 => exact absurd rfl hn0
    | 1 =>
      have hV_l : V' l = r ^ 3 := by dsimp [V']; rw [hr_eq]
      have hl_ge : N_t ≤ l := by omega
      have hpt1 (w : W' l) :
          (if ∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ * (∑ x ∈ cubeSet (p j) r, F (FCCC.CB7.view' S x w)) - μ| then (1 : ℝ) else 0) ≤
          (if ε / 2 * (V' l : ℝ) < |∑ x : X' l, (1 : ℝ) * (F (FCCC.CB7.view' S x w) - μ)| then (1 : ℝ) else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          have hj := h1 0; rw [hcube_univ 0] at hj
          have hc : ((Finset.univ : Finset (X' l)).card : ℝ) = (V' l : ℝ) := by simp [X', V']
          have hVp : (0 : ℝ) < (V' l : ℝ) := by dsimp [V']; positivity
          rw [hc] at hj
          have hm : ε * (V' l : ℝ) < |((V' l : ℝ)⁻¹ * ∑ x : X' l, F (FCCC.CB7.view' S x w) - μ) * (V' l : ℝ)| := by
            rw [abs_mul, abs_of_pos hVp]; exact mul_lt_mul_of_pos_right hj hVp
          rw [sub_mul, mul_right_comm, inv_mul_cancel₀ hVp.ne', one_mul] at hm
          have hsum_eq : ∑ x : X' l, (1 : ℝ) * (F (FCCC.CB7.view' S x w) - μ) =
              (∑ x : X' l, F (FCCC.CB7.view' S x w)) - (V' l : ℝ) * μ := by
            simp_rw [one_mul]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
          rw [mul_comm μ (V' l : ℝ)] at hm; rw [hsum_eq]
          have hpos : 0 < ε * (V' l : ℝ) := mul_pos hε hVp; linarith
        · exact zero_le_one
        · exact le_rfl
      have hG_m (m : ℕ) (e : Fin m → E' l) :
          Measurable fun t => if ε / 2 * (V' l : ℝ) < |∑ x : X' l, (1 : ℝ) * (F (FCCC.CB7.view' S x (clock' e t)) - μ)| then (1 : ℝ) else 0 :=
        Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (Finset.measurable_sum Finset.univ fun x _ => measurable_const.mul
            ((hFm.comp (measurable_view'_clock S x e)).sub measurable_const))))
          measurable_const measurable_const
      have hL_m (m : ℕ) (e : Fin m → E' l) :
          Measurable fun t => if ∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ * (∑ x ∈ cubeSet (p j) r, F (FCCC.CB7.view' S x (clock' e t))) - μ| then (1 : ℝ) else 0 := by
        simp_rw [show ∀ w : W' l, (∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ * (∑ x ∈ cubeSet (p j) r, F (FCCC.CB7.view' S x w)) - μ|) ↔
          ε < |((cubeSet (p 0) r).card : ℝ)⁻¹ * (∑ x ∈ cubeSet (p 0) r, F (FCCC.CB7.view' S x w)) - μ| from fun _ => ⟨fun h => h 0, fun h j => by fin_cases j; exact h⟩]
        exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((measurable_const.mul (Finset.measurable_sum _ fun x _ => hFm.comp (measurable_view'_clock S x e))).sub measurable_const)))
          measurable_const measurable_const
      have hmono : av' l a b (fun w => if ∀ j : Fin 1, ε < |((cubeSet (p j) r).card : ℝ)⁻¹ * (∑ x ∈ cubeSet (p j) r, F (FCCC.CB7.view' S x w)) - μ| then 1 else 0) ≤
          av' l a b (fun w => if ε / 2 * (V' l : ℝ) < |∑ x : X' l, (1 : ℝ) * (F (FCCC.CB7.view' S x w) - μ)| then 1 else 0) :=
        div_le_div_of_nonneg_right (by
          rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
          exact poisEW_mono zero_le_one ha.le
            (poisBd_mul (poisBd_wtA b) (poisBd_of_bdd 1 zero_le_one (fun _ => by split_ifs <;> norm_num) hL_m))
            (poisBd_mul (poisBd_wtA b) (poisBd_of_bdd 1 zero_le_one (fun _ => by split_ifs <;> norm_num) hG_m))
            (fun w => mul_le_mul_of_nonneg_left (hpt1 w) (wtA_pos b w).le)) hZ_pos.le
      have htr := htrans l a b (fun w => if ε / 2 * (V' l : ℝ) < |∑ x : X' l, (1 : ℝ) * (F (FCCC.CB7.view' S x w) - μ)| then 1 else 0) ha hab hbb (fun _ => by split_ifs <;> norm_num) hG_m
      have ht := h_tor l hl_ge (fun _ => 1) (fun _ => by norm_num)
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hstep : 2 ≤ (c1 / 2) * (r : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < c1 / 2)).mp hr_exp; linarith
      have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ (r : ℝ))
      calc _ ≤ Real.exp (η * (V' l : ℝ)) * Real.exp (-c_t * (V' l : ℝ)) + Real.exp (-2 * (V' l : ℝ)) :=
            hmono.trans (htr.trans (add_le_add (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) le_rfl))
        _ ≤ Real.exp (-c1 * (r : ℝ) ^ 3) + Real.exp (-c1 * (r : ℝ) ^ 3) := by
            rw [← Real.exp_add, show (V' l : ℝ) = (r : ℝ) ^ 3 by exact_mod_cast hV_l]
            refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
            · have hc' : η + -c_t ≤ -c1 := by dsimp [η]; linarith [min_le_left (c_t / 2) 2]
              have hm' := mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg r) 3)
              linarith
            · have hc' : (-2 : ℝ) ≤ -c1 := by linarith [min_le_right (c_t / 2) 2]
              exact mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg r) 3)
        _ = 2 * Real.exp (-c1 * (r : ℝ) ^ 3) := by ring
        _ ≤ Real.exp 1 * Real.exp (-c1 * (r : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
        _ ≤ Real.exp (-(c1 / 2) * (1 : ℝ) * (r : ℝ) ^ 3) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have : (1 : ℝ) ≤ (c1 / 2) * (r : ℝ) ^ 3 := by
              have := mul_le_mul_of_nonneg_right hstep (sq_nonneg (r : ℝ)); nlinarith
            linarith
    | n' + 2 =>
      exfalso
      have h0 : (0 : X' l) ∈ cubeSet (p ⟨0, by omega⟩) r := by rw [hcube_univ]; exact Finset.mem_univ _
      have h1 : (0 : X' l) ∈ cubeSet (p ⟨1, by omega⟩) r := by rw [hcube_univ]; exact Finset.mem_univ _
      exact Finset.disjoint_left.mp (hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have h01 : (0 : ℕ) = 1 := congrArg Fin.val h; norm_num at h01)) h0 h1
  have hV_eq' : V' (r - 3) = r ^ 3 := hV_eq
  -- Define interior of the torus X' (r - 3)
  let intV : Finset (X' (r - 3)) := Finset.univ.filter fun z =>
    ∀ i : Fin 3, L₀ ≤ (z i).val ∧ (z i).val + L₀ < r
  let coeff : X' (r - 3) → ℝ := fun z => if z ∈ intV then 1 else 0
  have hcoeff_bd (z : X' (r - 3)) : |coeff z| ≤ 1 := by dsimp [coeff]; split_ifs <;> norm_num
  have hbdry_card : (Finset.univ \ intV).card ≤ 6 * L₀ * r ^ 2 := by
    have hsub : (Finset.univ \ intV) ⊆ Finset.univ.biUnion fun i : Fin 3 =>
        (Finset.univ.filter fun z : X' (r - 3) => (z i).val < L₀) ∪
        (Finset.univ.filter fun z : X' (r - 3) => r ≤ (z i).val + L₀) := by
      intro z hz
      have hni : ¬ ∀ i : Fin 3, L₀ ≤ (z i).val ∧ (z i).val + L₀ < r := fun h =>
        (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hni; obtain ⟨i, hi⟩ := hni
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union.mpr ?_⟩
      by_cases h1 : (z i).val < L₀
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi (not_lt.mp h1)⟩)
    have hface_lo (i : Fin 3) : (Finset.univ.filter fun z : X' (r - 3) => (z i).val < L₀).card ≤ L₀ * r ^ 2 := by
      let eqv : {z : X' (r - 3) // (z i).val < L₀} → Fin L₀ × ({j : Fin 3 // j ≠ i} → ZMod (r - 3 + 3)) :=
        fun z => (⟨(z.1 i).val, z.2⟩, fun j => z.1 j.1)
      have hinj : Function.Injective eqv := fun z1 z2 h => Subtype.ext (funext fun j => by
        by_cases hj : j = i
        · subst hj; exact ZMod.val_injective _ (congrArg (fun p => p.1.val) h)
        · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩)
      calc _ = Fintype.card {z : X' (r - 3) // (z i).val < L₀} := (Fintype.card_subtype _).symm
        _ ≤ Fintype.card (Fin L₀ × ({j : Fin 3 // j ≠ i} → ZMod (r - 3 + 3))) := Fintype.card_le_of_injective eqv hinj
        _ = L₀ * r ^ 2 := by
            have h1 : Fintype.card (ZMod (r - 3 + 3)) = r := by rw [ZMod.card, Nat.sub_add_cancel hr3]
            have h2 : Fintype.card {j : Fin 3 // j ≠ i} = 2 := card_ne_fin3 i
            simp [Fintype.card_prod, h1, h2]
    have hface_hi (i : Fin 3) : (Finset.univ.filter fun z : X' (r - 3) => r ≤ (z i).val + L₀).card ≤ L₀ * r ^ 2 := by
      let eqv : {z : X' (r - 3) // r ≤ (z i).val + L₀} → Fin L₀ × ({j : Fin 3 // j ≠ i} → ZMod (r - 3 + 3)) :=
        fun z => (⟨r - 1 - (z.1 i).val, by have := (z.1 i).val_lt; have := Nat.sub_add_cancel hr3; omega⟩, fun j => z.1 j.1)
      have hinj : Function.Injective eqv := fun z1 z2 h => Subtype.ext (funext fun j => by
        by_cases hj : j = i
        · subst hj
          have hv := congrArg (fun p => p.1.val) h
          have h1lt : (z1.1 j).val < r := lt_of_lt_of_eq (z1.1 j).val_lt (Nat.sub_add_cancel hr3)
          have h2lt : (z2.1 j).val < r := lt_of_lt_of_eq (z2.1 j).val_lt (Nat.sub_add_cancel hr3)
          dsimp [eqv] at hv; exact ZMod.val_injective _ (by omega)
        · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩)
      calc _ = Fintype.card {z : X' (r - 3) // r ≤ (z i).val + L₀} := (Fintype.card_subtype _).symm
        _ ≤ Fintype.card (Fin L₀ × ({j : Fin 3 // j ≠ i} → ZMod (r - 3 + 3))) := Fintype.card_le_of_injective eqv hinj
        _ = L₀ * r ^ 2 := by
            have h1 : Fintype.card (ZMod (r - 3 + 3)) = r := by rw [ZMod.card, Nat.sub_add_cancel hr3]
            have h2 : Fintype.card {j : Fin 3 // j ≠ i} = 2 := card_ne_fin3 i
            simp [Fintype.card_prod, h1, h2]
    calc (Finset.univ \ intV).card
        ≤ ∑ i : Fin 3, ((Finset.univ.filter fun z : X' (r - 3) => (z i).val < L₀) ∪
            (Finset.univ.filter fun z : X' (r - 3) => r ≤ (z i).val + L₀)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 3, (L₀ * r ^ 2 + L₀ * r ^ 2) :=
          Finset.sum_le_sum fun i _ => (Finset.card_union_le _ _).trans (add_le_add (hface_lo i) (hface_hi i))
      _ = 6 * L₀ * r ^ 2 := by simp; ring
  -- Local view on intV pulls back identically to X' (r - 3)
  have hshift_int (j : Fin n) {z : X' (r - 3)} (hz : z ∈ intV) (e : EI') (he : e ∈ S) :
      shiftE z e ∈ intE r ∧ shiftE (torEmb (p j) r z) e = torEmbE (p j) r (shiftE z e) := by
    have hzi := (Finset.mem_filter.mp hz).2
    have hlen : r - 3 + 3 = r := Nat.sub_add_cancel hr3
    have hcrd (i : Fin 3) : |e.1 i| < (radOf S : ℤ) := by
      have h := coord_abs_lt_rad S (subset_nbhd S he) i
      rw [← Int.natCast_natAbs]; exact_mod_cast (by omega : (e.1 i).natAbs < radOf S)
    have hval (i : Fin 3) : ((z i + (e.1 i : ZMod (r - 3 + 3))).val : ℤ) = (z i).val + e.1 i := by
      have h1 := hzi i; have h2 := abs_lt.mp (hcrd i)
      have hnn : (0 : ℤ) ≤ (z i).val + e.1 i := by dsimp [L₀] at h1; omega
      have hlt : (z i).val + e.1 i < r := by dsimp [L₀] at h1; omega
      set m : ℕ := ((z i).val + e.1 i).toNat
      have hm_eq : (m : ℤ) = (z i).val + e.1 i := Int.toNat_of_nonneg hnn
      have hm_lt : m < r - 3 + 3 := by omega
      have hzeq : z i + (e.1 i : ZMod (r - 3 + 3)) = (m : ZMod (r - 3 + 3)) := by
        have := congrArg (fun t : ℤ => (t : ZMod (r - 3 + 3))) hm_eq
        push_cast at this; simpa using this.symm
      rw [hzeq, ZMod.val_natCast_of_lt hm_lt, hm_eq]
    constructor
    · simp only [intE, wrapE, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, shiftE]
      have h1 := hzi e.2; have h2 := abs_lt.mp (hcrd e.2)
      have hv := hval e.2; dsimp [L₀] at h1; omega
    · refine Prod.ext (funext fun i => ?_) rfl
      dsimp [shiftE, torEmbE, torEmb]
      have hv := hval i
      have hcast : ((z i + (e.1 i : ZMod (r - 3 + 3))).val : ZMod (l + 3)) =
          ((z i).val : ZMod (l + 3)) + (e.1 i : ZMod (l + 3)) := by
        have := congrArg (fun t : ℤ => (t : ZMod (l + 3))) hv
        push_cast at this; exact this
      rw [hcast]; ring
  let B : Fin n → Finset (X' l) := fun j => cubeSet (p j) r
  let R : Finset (X' l) := (Finset.univ.biUnion B)ᶜ
  let A : Finset (E' l) := (Finset.univ.biUnion fun j => intEdges (B j)) ∪ intEdges R
  let Bbd : Finset (E' l) := Finset.univ.biUnion fun j => bdryEdges (B j)
  have ⟨hAB, hAuni⟩ := union_intEdges_bdry_disj B hdisj
  let Gtor (w' : W' (r - 3)) : ℝ :=
    if ε / 2 * (V' (r - 3) : ℝ) < |∑ z : X' (r - 3), coeff z * (F (FCCC.CB7.view' S z w') - μ)| then 1 else 0
  have hGtor_bd : PoisBd Gtor :=
    poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Gtor]; split_ifs <;> norm_num) fun m e =>
      Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun z _ => measurable_const.mul
          ((hFm.comp (measurable_view'_clock S z e)).sub measurable_const))))
        measurable_const measurable_const
  let Gj (j : Fin n) (w : W' l) : ℝ :=
    Gtor (fun e' => if e' ∈ intE r then w (torEmbE (p j) r e') else ∅)
  have hGj_bd (j : Fin n) : PoisBd (Gj j) := by
    refine poisBd_of_bdd 1 zero_le_one (fun _ => by dsimp [Gj, Gtor]; split_ifs <;> norm_num) fun m e => ?_
    let B' := Finset.univ.filter fun k : Fin m => e k ∈ intEdges (B j)
    let eB : {k : Fin m // k ∈ B'} ≃ Fin B'.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
    let eVec : Fin B'.card → E' (r - 3) := fun s =>
      let h := (Finset.mem_filter.mp (eB.symm s).2).2
      (Finset.mem_image.mp (by rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose
    have hpull (t : Fin m → ℝ) :
        (fun e' => if e' ∈ intE r then clock' e t (torEmbE (p j) r e') else ∅) =
        clock' eVec (fun s => t (eB.symm s).val) := by
      funext e'; ext u
      by_cases he' : e' ∈ intE r
      · rw [ite_eq_left he']
        simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hkB : k ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hk, ← torEmbE_image_intE hr3 hr_lt (p j)]; exact Finset.mem_image_of_mem _ he'⟩
          refine ⟨eB ⟨k, hkB⟩, ?_, by simp⟩
          dsimp [eVec]
          have hspec := (Finset.mem_image.mp (by
            have h := (Finset.mem_filter.mp (eB.symm (eB ⟨k, hkB⟩)).2).2
            rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose_spec.2
          simp only [Equiv.symm_apply_apply] at hspec ⊢
          exact torEmbE_injective hr3 hr_le (p j) (hspec.trans hk)
        · rintro ⟨s, hs, rfl⟩
          refine ⟨(eB.symm s).val, ?_, rfl⟩
          have hspec := (Finset.mem_image.mp (by
            have h := (Finset.mem_filter.mp (eB.symm s).2).2
            rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose_spec.2
          rw [← hs]; exact hspec.symm
      · rw [ite_eq_right he']
        simp only [clock', Finset.notMem_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, false_iff, not_exists, not_and]
        intro s hs _; apply he'
        have hspec := (Finset.mem_image.mp (by
          have h := (Finset.mem_filter.mp (eB.symm s).2).2
          rwa [torEmbE_image_intE hr3 hr_lt (p j)])).choose_spec.1
        rwa [← hs]
    rw [show (fun t => Gj j (clock' e t)) = fun t => Gtor (clock' eVec (fun s => t (eB.symm s).val)) from
      funext fun t => congrArg Gtor (hpull t)]
    exact (hGtor_bd.2 B'.card eVec).comp (continuous_pi fun s => continuous_apply (eB.symm s).val).measurable
  have hpt (w : W' l) :
      (if ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x w)) - μ| then (1 : ℝ) else 0) ≤
      ∏ j : Fin n, Gj j (restrictW (intEdges (B j)) w) := by
    by_cases hall : ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x w)) - μ|
    · rw [ite_eq_left hall]; refine le_of_eq (Eq.symm ?_)
      refine Finset.prod_eq_one fun j _ => ?_
      have hj := hall j
      have hcB : ((B j).card : ℝ) = (r : ℝ) ^ 3 := by exact_mod_cast cubeSet_card hr_le (p j)
      have hsum_gt : ε * (r : ℝ) ^ 3 < |∑ x ∈ B j, (F (FCCC.CB7.view' S x w) - μ)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hrp : (0 : ℝ) < (r : ℝ) ^ 3 := by positivity
        rw [hcB] at hj
        have hm : ε * (r : ℝ) ^ 3 < |(((r : ℝ) ^ 3)⁻¹ * ∑ x ∈ B j, F (FCCC.CB7.view' S x w) - μ) * (r : ℝ) ^ 3| := by
          rw [abs_mul, abs_of_pos hrp]; exact mul_lt_mul_of_pos_right hj hrp
        rw [sub_mul, mul_right_comm, inv_mul_cancel₀ hrp.ne', one_mul] at hm
        rw [mul_comm μ ((r : ℝ) ^ 3)] at hm; rw [hcB]; linarith
      have hB_eq : ∑ x ∈ B j, (F (FCCC.CB7.view' S x w) - μ) =
          ∑ z : X' (r - 3), (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ) := by
        rw [show B j = Finset.univ.image (torEmb (p j) r) from (torEmb_range hr3 (p j)).symm,
            Finset.sum_image (fun x _ y _ h => torEmb_injective hr3 hr_le (p j) h)]
      have hbdry_sum : |∑ z ∈ Finset.univ \ intV, (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ)| ≤
          ε / 2 * (r : ℝ) ^ 3 := by
        calc _ ≤ ∑ z ∈ Finset.univ \ intV, |F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.univ \ intV, (2 * M) := Finset.sum_le_sum fun z _ =>
              (abs_sub _ _).trans (by linarith [hF (FCCC.CB7.view' S (torEmb (p j) r z) w)])
          _ = ((Finset.univ \ intV).card : ℝ) * (2 * M) := by simp
          _ ≤ (6 * (L₀ : ℝ) * (r : ℝ) ^ 2) * (2 * M) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbdry_card) (by positivity)
          _ = (12 * (L₀ : ℝ) * M) * (r : ℝ) ^ 2 := by ring
          _ ≤ (ε / 2 * (r : ℝ)) * (r : ℝ) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have := (div_le_iff₀ hε).mp hr_bdry; linarith
          _ = ε / 2 * (r : ℝ) ^ 3 := by ring
      have hint_eq : ∑ z ∈ intV, (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ) =
          ∑ z : X' (r - 3), coeff z * (F (FCCC.CB7.view' S z (fun e' => if e' ∈ intE r then restrictW (intEdges (B j)) w (torEmbE (p j) r e') else ∅)) - μ) := by
        rw [show (∑ z : X' (r - 3), coeff z * (F (FCCC.CB7.view' S z (fun e' => if e' ∈ intE r then restrictW (intEdges (B j)) w (torEmbE (p j) r e') else ∅)) - μ)) =
            ∑ z ∈ intV, (F (FCCC.CB7.view' S z (fun e' => if e' ∈ intE r then restrictW (intEdges (B j)) w (torEmbE (p j) r e') else ∅)) - μ) by
          simp [coeff]]
        refine Finset.sum_congr rfl fun z hz => congrArg (· - μ) (congrArg F (funext fun e => ?_))
        have ⟨he_in, he_eq⟩ := hshift_int j hz e.1 e.2
        have hmem_int : torEmbE (p j) r (shiftE z e.1) ∈ intEdges (B j) := by
          rw [← torEmbE_image_intE hr3 hr_lt (p j)]; exact Finset.mem_image_of_mem _ he_in
        dsimp [FCCC.CB7.view', restrictW]; rw [he_eq, ite_eq_left he_in, ite_eq_left hmem_int]
      have hsplit : ∑ z : X' (r - 3), (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ) =
          ∑ z ∈ intV, (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ) +
          ∑ z ∈ Finset.univ \ intV, (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hgt : ε / 2 * (V' (r - 3) : ℝ) < |∑ z : X' (r - 3), coeff z * (F (FCCC.CB7.view' S z
          (fun e' => if e' ∈ intE r then restrictW (intEdges (B j)) w (torEmbE (p j) r e') else ∅)) - μ)| := by
        rw [hV_eq]; push_cast; rw [← hint_eq]
        rw [hB_eq, hsplit] at hsum_gt
        linarith [abs_add_le (∑ z ∈ intV, (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ))
          (∑ z ∈ Finset.univ \ intV, (F (FCCC.CB7.view' S (torEmb (p j) r z) w) - μ))]
      dsimp [Gj, Gtor]; rw [ite_eq_left hgt]
    · rw [ite_eq_right hall]
      exact Finset.prod_nonneg fun j _ => by dsimp [Gj, Gtor]; split_ifs <;> norm_num
  have hprod_bd : PoisBd (fun w => ∏ j : Fin n, Gj j (restrictW (intEdges (B j)) w)) :=
    poisBd_finset_prod Finset.univ _ fun j _ => poisEW_wtA_merge_prod_le.poisBd_restrictW' _ (hGj_bd j)
  have hind_bd : PoisBd (fun w : W' l => if ∀ j : Fin n,
      ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x w)) - μ| then (1 : ℝ) else 0) :=
    poisBd_of_bdd 1 zero_le_one (fun _ => by split_ifs <;> norm_num) fun m e => by
      have heq : (fun t : Fin m → ℝ => if ∀ j : Fin n,
          ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x (clock' e t))) - μ| then (1 : ℝ) else 0) =
        fun t => ∏ j : Fin n, if ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x (clock' e t))) - μ| then (1 : ℝ) else 0 := by
        funext t
        by_cases h : ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x (clock' e t))) - μ|
        · rw [ite_eq_left h]; symm; exact Finset.prod_eq_one fun j _ => ite_eq_left (h j)
        · rw [ite_eq_right h]; push Not at h; obtain ⟨j0, hj0⟩ := h
          symm; exact Finset.prod_eq_zero (Finset.mem_univ j0) (ite_eq_right (not_lt.mpr hj0))
      rw [heq]
      exact Finset.measurable_prod Finset.univ fun j _ =>
        Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((measurable_const.mul (Finset.measurable_sum (B j) fun x _ =>
            hFm.comp (measurable_view'_clock S x e))).sub measurable_const)))
          measurable_const measurable_const
  have hBbd_card : (Bbd.card : ℝ) ≤ 6 * (n : ℝ) * (r : ℝ) ^ 2 := by
    have h1 : Bbd.card ≤ ∑ j : Fin n, (bdryEdges (B j)).card := Finset.card_biUnion_le
    have h2 : ∑ j : Fin n, (bdryEdges (B j)).card ≤ ∑ _ : Fin n, (6 * r ^ 2) :=
      Finset.sum_le_sum fun j _ => bdryEdges_cube_card_le hr3 hr_le (p j)
    have h3 : Bbd.card ≤ n * (6 * r ^ 2) := h1.trans (h2.trans_eq (by simp))
    have h4 : (Bbd.card : ℝ) ≤ ((n * (6 * r ^ 2) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4; linarith
  have hZ_A_pos : 0 < poisEW A 0 1 a (wtA b) := by
    have h0 := poisEW_zero_term_le (A := A) (lo := 0) (hi := 1) (a := a) zero_le_one ha.le
      (poisBd_wtA b) (fun w => (wtA_pos b w).le)
    linarith [wtA_pos (l := l) b (fun _ => ∅)]
  have hfac_bd (j : Fin n) :
      poisEW (intEdges (B j)) 0 1 a (fun wj => wtAOn (B j) b wj * Gj j wj) /
        poisEW (intEdges (B j)) 0 1 a (wtAOn (B j) b) ≤
      Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (2 * Real.exp (-c1 * (r : ℝ) ^ 3)) := by
    have hnum := poisEW_pushE_eq hr3 hr_lt (p j) a b Gtor
    have hden := poisEW_pushE_eq hr3 hr_lt (p j) a b (fun _ => 1)
    simp_rw [mul_one] at hden
    rw [hnum, hden]
    have htor1 := poisEW_intE_av_le_torus hr3 ha.le b hGtor_bd (fun _ => by dsimp [Gtor]; split_ifs <;> norm_num)
    have hres_bd : ∀ m (e : Fin m → E' (r - 3)), Measurable fun t => Gtor (restrictW (intE r) (clock' e t)) :=
      (poisEW_wtA_merge_prod_le.poisBd_restrictW' (intE r) hGtor_bd).2
    have htr := htrans (r - 3) a b (fun w => Gtor (restrictW (intE r) w)) ha hab hbb
      (fun _ => by dsimp [Gtor]; split_ifs <;> norm_num) hres_bd
    -- Wait: h_tor applies to Gtor (without restrictW)! For w' supported on intE r, FCCC.CB7.view' S z w' = FCCC.CB7.view' S z (restrictW (intE r) w') for z ∈ intV!
    have hGtor_eq (w : W' (r - 3)) : Gtor (restrictW (intE r) w) = Gtor w := by
      have hsum_eq : ∑ z : X' (r - 3), coeff z * (F (FCCC.CB7.view' S z (restrictW (intE r) w)) - μ) =
          ∑ z : X' (r - 3), coeff z * (F (FCCC.CB7.view' S z w) - μ) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ intV
        · dsimp [coeff]; rw [ite_eq_left hz, one_mul, one_mul]
          exact congrArg (· - μ) (congrArg F (funext fun e => by
            dsimp [FCCC.CB7.view', restrictW]; rw [ite_eq_left (hshift_int j hz e.1 e.2).1]))
        · dsimp [coeff]; rw [ite_eq_right hz, zero_mul, zero_mul]
      dsimp [Gtor]; rw [hsum_eq]
    have htor_b0 : av' (r - 3) β 0 (fun w => Gtor (restrictW (intE r) w)) ≤
        Real.exp (-c_t * (r : ℝ) ^ 3) := by
      simp_rw [hGtor_eq]; rw [show (r : ℝ) ^ 3 = (V' (r - 3) : ℝ) by exact_mod_cast hV_eq.symm]
      exact h_tor (r - 3) hr_Nt coeff hcoeff_bd
    have htr2 : av' (r - 3) a b (fun w => Gtor (restrictW (intE r) w)) ≤
        2 * Real.exp (-c1 * (r : ℝ) ^ 3) := by
      calc _ ≤ Real.exp (η * (V' (r - 3) : ℝ)) * Real.exp (-c_t * (r : ℝ) ^ 3) +
              Real.exp (-2 * (V' (r - 3) : ℝ)) :=
            htr.trans (add_le_add (mul_le_mul_of_nonneg_left htor_b0 (Real.exp_pos _).le) le_rfl)
        _ = Real.exp (-(3 * c_t / 4) * (r : ℝ) ^ 3) + Real.exp (-2 * (r : ℝ) ^ 3) := by
            rw [hV_eq, ← Real.exp_add]; push_cast; dsimp [η]; congr 2; ring
        _ ≤ Real.exp (-c1 * (r : ℝ) ^ 3) + Real.exp (-c1 * (r : ℝ) ^ 3) := by
            refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
            · exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (c_t / 2) 2]) (pow_nonneg (Nat.cast_nonneg r) 3)
            · exact mul_le_mul_of_nonneg_right (by linarith [min_le_right (c_t / 2) 2]) (pow_nonneg (Nat.cast_nonneg r) 3)
        _ = 2 * Real.exp (-c1 * (r : ℝ) ^ 3) := by ring
    exact htor1.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (r : ℝ))))
      htr2 (div_nonneg (raw'_nonneg ha.le b (fun _ => by dsimp [Gtor]; split_ifs <;> norm_num))
        (raw'_one_pos_cd ha.le b).le)
      (Real.exp_pos _).le)
  have hraw_le : raw' l a b (fun w => if ∀ j : Fin n,
        ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x w)) - μ| then 1 else 0) ≤
      raw' l a b (fun _ => 1) * Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
        ∏ j : Fin n, (Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (2 * Real.exp (-c1 * (r : ℝ) ^ 3))) := by
    rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
    have hm1 := poisEW_mono (A := Finset.univ) zero_le_one ha.le (poisBd_mul (poisBd_wtA b) hind_bd)
      (poisBd_mul (poisBd_wtA b) hprod_bd) fun w => mul_le_mul_of_nonneg_left (hpt w) (wtA_pos b w).le
    have hprod_eq (w : W' l) : ∏ j : Fin n, Gj j (restrictW (intEdges (B j)) w) =
        ∏ j : Fin n, Gj j (restrictW (intEdges (B j)) (restrictW A w)) :=
      Finset.prod_congr rfl fun j _ => congrArg (Gj j) (funext fun e => by
        dsimp [restrictW]; by_cases he : e ∈ intEdges (B j)
        · have heA : e ∈ A := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, he⟩)
          simp [he, heA]
        · simp [he])
    rw [show (fun w => wtA b w * ∏ j : Fin n, Gj j (restrictW (intEdges (B j)) w)) =
        fun w => wtA b w * ((∏ j : Fin n, Gj j (restrictW (intEdges (B j)) (restrictW A w))) * 1) from
        funext fun w => by rw [mul_one, ← hprod_eq w], ← hAuni] at hm1
    have hmg := poisEW_wtA_merge_prod_le hAB zero_le_one ha.le b hprod_bd
      (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
      (fun _ => Finset.prod_nonneg fun _ _ => by dsimp [Gj, Gtor]; split_ifs <;> norm_num)
      (fun _ => zero_le_one)
    simp_rw [mul_one] at hmg
    rw [poisEW_pow_tick_eq Bbd zero_le_one (by norm_num : (1 : ℝ) ≤ 4), sub_zero, mul_one] at hmg
    have hbd_Bbd : Real.exp (a / 2 * 4 * (Bbd.card : ℝ)) ≤ Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfact_num := poisEW_intEdges_prod B hdisj ha.le b Gj hGj_bd
    have hfact_den := poisEW_intEdges_prod B hdisj ha.le b (fun _ _ => 1)
      (fun _ => poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
    simp_rw [Finset.prod_const_one, mul_one] at hfact_den
    have hR_pos : 0 < poisEW (intEdges R) 0 1 a (wtAOn R b) := by
      have h0 := poisEW_zero_term_le (A := intEdges R) (lo := 0) (hi := 1) (a := a) zero_le_one ha.le
        (poisBd_wtAOn R b) (fun w => (wtAOn_pos R b w).le)
      linarith [wtAOn_pos R b (fun _ => ∅)]
    have hBj_pos (j : Fin n) : 0 < poisEW (intEdges (B j)) 0 1 a (wtAOn (B j) b) := by
      have h0 := poisEW_zero_term_le (A := intEdges (B j)) (lo := 0) (hi := 1) (a := a) zero_le_one ha.le
        (poisBd_wtAOn (B j) b) (fun w => (wtAOn_pos (B j) b w).le)
      linarith [wtAOn_pos (B j) b (fun _ => ∅)]
    have hratio : poisEW A 0 1 a (fun w => wtA b w * ∏ j : Fin n, Gj j (restrictW (intEdges (B j)) w)) ≤
        poisEW A 0 1 a (wtA b) * ∏ j : Fin n, (Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (2 * Real.exp (-c1 * (r : ℝ) ^ 3))) := by
      rw [hfact_num, hfact_den, mul_assoc, ← Finset.prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left (finset_prod_le_prod'
        (fun j _ => poisEW_nonneg zero_le_one ha.le fun w => mul_nonneg (wtAOn_pos _ _ _).le
          (by dsimp [Gj, Gtor]; split_ifs <;> norm_num))
        fun j _ => ?_) hR_pos.le
      exact ((div_le_iff₀ (hBj_pos j)).mp (hfac_bd j)).trans_eq (mul_comm _ _)
    have hZA_le : poisEW A 0 1 a (wtA b) ≤ poisEW (Finset.univ : Finset (E' l)) 0 1 a (fun w => wtA b w * 1) := by
      simpa only [mul_one, hAuni] using poisEW_wtA_mono_subset hAB zero_le_one ha.le b
    simp_rw [mul_one] at hm1
    calc poisEW (Finset.univ : Finset (E' l)) 0 1 a (fun w => wtA b w *
            if ∀ j : Fin n, ε < |((B j).card : ℝ)⁻¹ * (∑ x ∈ B j, F (FCCC.CB7.view' S x w)) - μ| then 1 else 0)
        ≤ poisEW A 0 1 a (fun w => wtA b w * ∏ j : Fin n, Gj j (restrictW (intEdges (B j)) w)) *
            Real.exp (a / 2 * 4 * (Bbd.card : ℝ)) := by
          rw [← hAuni]; exact hm1.trans hmg
      _ ≤ (poisEW A 0 1 a (wtA b) * ∏ j : Fin n, (Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (2 * Real.exp (-c1 * (r : ℝ) ^ 3)))) *
            Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) :=
          mul_le_mul hratio hbd_Bbd (Real.exp_pos _).le
            (mul_nonneg hZ_A_pos.le (Finset.prod_nonneg fun _ _ => by positivity))
      _ ≤ (poisEW Finset.univ 0 1 a (fun w => wtA b w * 1) * ∏ j : Fin n, (Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (2 * Real.exp (-c1 * (r : ℝ) ^ 3)))) *
            Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZA_le (Finset.prod_nonneg fun _ _ => by positivity))
            (Real.exp_pos _).le
      _ = _ := by ring
  dsimp [av']; rw [div_le_iff₀ hZ_pos]
  calc _ ≤ raw' l a b (fun _ => 1) * Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
            ∏ _ : Fin n, (Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (2 * Real.exp (-c1 * (r : ℝ) ^ 3))) := hraw_le
    _ = (Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
          (2 * Real.exp (6 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n) *
          raw' l a b (fun _ => 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show Real.exp (6 * (β + 1) * (r : ℝ) ^ 2) * (2 * Real.exp (-c1 * (r : ℝ) ^ 3)) =
            2 * Real.exp (6 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3) by
          rw [sub_eq_add_neg, Real.exp_add]; ring]; ring
    _ ≤ Real.exp (-(c1 / 2) * (n : ℝ) * (r : ℝ) ^ 3) * raw' l a b (fun _ => 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hZ_pos.le
        have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
              (2 * Real.exp (6 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n
            ≤ Real.exp (12 * (β + 1) * (n : ℝ) * (r : ℝ) ^ 2) *
              (Real.exp 1 * Real.exp (6 * (β + 1) * (r : ℝ) ^ 2 - c1 * (r : ℝ) ^ 3)) ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le) n) (Real.exp_pos _).le
          _ = Real.exp ((18 * (β + 1) * (r : ℝ) ^ 2 + 1 - c1 * (r : ℝ) ^ 3) * (n : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(c1 / 2) * (n : ℝ) * (r : ℝ) ^ 3) := by
              refine Real.exp_le_exp.mpr ?_
              have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 :=
                one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ (r : ℝ))
              have hstep : 18 * (β + 1) + 2 ≤ (c1 / 2) * (r : ℝ) := by
                rw [mul_comm (c1 / 2)]; exact (div_le_iff₀ (by positivity : (0 : ℝ) < c1 / 2)).mp hr_exp
              have hstep2 : (18 * (β + 1) + 1) * (r : ℝ) ^ 2 ≤ (c1 / 2) * (r : ℝ) ^ 3 := by
                calc (18 * (β + 1) + 1) * (r : ℝ) ^ 2 ≤ (18 * (β + 1) + 2) * (r : ℝ) ^ 2 :=
                      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
                  _ ≤ ((c1 / 2) * (r : ℝ)) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
                  _ = (c1 / 2) * (r : ℝ) ^ 3 := by ring
              have hcoef : 18 * (β + 1) * (r : ℝ) ^ 2 + 1 - c1 * (r : ℝ) ^ 3 ≤ -(c1 / 2) * (r : ℝ) ^ 3 := by linarith
              have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)
              linarith


end FCCC.CD
end
