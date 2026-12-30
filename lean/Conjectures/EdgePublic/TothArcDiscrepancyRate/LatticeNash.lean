import Mathlib

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash

open Finset

/-!
# Lattice Connectivity, Discrete Nash Inequalities, Unit Flows, and Riesz Convolution

Pure Mathlib (finite sums only, no `MeasureTheory`):
1. Local connectivity of `Z^d \ S` for `|S| < 2 * d` with explicit radius `M_star d` and length `L_star d`.
2. Full `Z^d` discrete Nash inequality via finite DFT on `(Fin K)^d`, and regular-slice Nash inequality (eq (11)).
3. Positive-orthant unit flow on `Z^d`, dyadic torus unit flow on `(ZMod m)^d`, Riesz convolution bounds,
   and multi-source `L^inf` and `L^2` bounds.
-/

/-! ## Section 1: Lattice Geometry and Local Connectivity of `Z^d \ S` -/

abbrev ZPt (d : ℕ) : Type := Fin d → ℤ
def eVec (d : ℕ) (i : Fin d) : ZPt d := fun j => if j = i then 1 else 0
def linfDist {d : ℕ} (u v : ZPt d) : ℕ := univ.sup (fun i => (u i - v i).natAbs)
def l1Adj (d : ℕ) (u v : ZPt d) : Prop := (∑ i : Fin d, (u i - v i).natAbs) = 1
def linfBall (d : ℕ) (u : ZPt d) (R : ℕ) : Finset (ZPt d) :=
  Fintype.piFinset (fun i : Fin d => Icc (u i - (R : ℤ)) (u i + (R : ℤ)))
def M_star (d : ℕ) : ℕ := 30 * d + 40
def L_star (d : ℕ) : ℕ := (2 * d + 12) * (22 * d + 20) + 1

def IsL1Path (d : ℕ) (u v : ZPt d) (γ : List (ZPt d)) : Prop :=
  γ.head? = some u ∧ γ.getLast? = some v ∧
    ∀ (k : ℕ) (hk : k + 1 < γ.length), l1Adj d (γ[k]'(Nat.lt_of_succ_lt hk)) (γ[k + 1]'hk)

lemma linfDist_le_iff {d : ℕ} (u v : ZPt d) (R : ℕ) :
    linfDist u v ≤ R ↔ ∀ i : Fin d, (u i - v i).natAbs ≤ R := by simp [linfDist]

lemma linfDist_self {d : ℕ} (u : ZPt d) : linfDist u u = 0 :=
  Nat.eq_zero_of_le_zero ((linfDist_le_iff u u 0).mpr (fun _ => by simp))

lemma linfDist_comm {d : ℕ} (u v : ZPt d) : linfDist u v = linfDist v u := by
  unfold linfDist; congr 1; ext i; rw [← Int.natAbs_neg, neg_sub]

lemma coord_natAbs_le_linfDist {d : ℕ} (u v : ZPt d) (i : Fin d) :
    (u i - v i).natAbs ≤ linfDist u v :=
  le_sup (f := fun j => (u j - v j).natAbs) (mem_univ i)

lemma linfDist_triangle {d : ℕ} (u v w : ZPt d) : linfDist u w ≤ linfDist u v + linfDist v w := by
  rw [linfDist_le_iff]; intro i
  have h1 := coord_natAbs_le_linfDist u v i; have h2 := coord_natAbs_le_linfDist v w i
  have h3 : (u i - w i).natAbs ≤ (u i - v i).natAbs + (v i - w i).natAbs := by
    rw [show u i - w i = (u i - v i) + (v i - w i) by ring]; exact Int.natAbs_add_le _ _
  omega

lemma mem_linfBall_iff {d : ℕ} (u w : ZPt d) (R : ℕ) : w ∈ linfBall d u R ↔ linfDist u w ≤ R := by
  rw [linfBall, Fintype.mem_piFinset, linfDist_le_iff]
  exact ⟨fun h i => by have := mem_Icc.mp (h i); omega, fun h i => by have := h i; rw [mem_Icc]; omega⟩

lemma linfBall_mono {d : ℕ} {u : ZPt d} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    linfBall d u r₁ ⊆ linfBall d u r₂ := fun _ hw => by rw [mem_linfBall_iff] at hw ⊢; omega

lemma card_linfBall (d : ℕ) (u : ZPt d) (R : ℕ) : (linfBall d u R).card = (2 * R + 1) ^ d := by
  rw [linfBall, Fintype.card_piFinset]
  have hc : ∀ i : Fin d, (Icc (u i - (R : ℤ)) (u i + (R : ℤ))).card = 2 * R + 1 := fun i => by
    rw [Int.card_Icc]; omega
  simp [hc]

lemma l1Adj_comm {d : ℕ} {u v : ZPt d} (h : l1Adj d u v) : l1Adj d v u := by
  unfold l1Adj at *; convert h using 2 with i; rw [← Int.natAbs_neg, neg_sub]

lemma l1Adj_add_eVec {d : ℕ} (u : ZPt d) (i : Fin d) : l1Adj d u (u + eVec d i) := by
  unfold l1Adj; rw [sum_eq_single i]
  · simp [eVec]
  · intro j _ hji; simp [eVec, hji]
  · intro hi; exact absurd (mem_univ i) hi

lemma l1Adj_sub_eVec {d : ℕ} (u : ZPt d) (i : Fin d) : l1Adj d u (u - eVec d i) := by
  unfold l1Adj; rw [sum_eq_single i]
  · simp [eVec]
  · intro j _ hji; simp [eVec, hji]
  · intro hi; exact absurd (mem_univ i) hi

lemma l1Adj_iff_exists_eVec {d : ℕ} {u v : ZPt d} :
    l1Adj d u v ↔ ∃ i : Fin d, v = u + eVec d i ∨ u = v + eVec d i := by
  constructor
  · intro h; unfold l1Adj at h
    have hex : ∃ i ∈ (univ : Finset (Fin d)), (u i - v i).natAbs ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin d, (u i - v i).natAbs = 0 := sum_eq_zero (fun i hi => hall i hi)
      omega
    rcases hex with ⟨i, _, hi⟩
    have hle := single_le_sum (f := fun j => (u j - v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hother : ∀ j : Fin d, j ≠ i → u j = v j := fun j hji => by
      have hle2 := sum_le_sum_of_subset_of_nonneg (f := fun k => (u k - v k).natAbs)
        (subset_univ ({i, j} : Finset (Fin d))) (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair hji.symm] at hle2; omega
    refine ⟨i, ?_⟩
    rcases Int.natAbs_eq (u i - v i) with hpos | hneg
    · right; ext j; by_cases hj : j = i
      · subst hj; simp [eVec]; omega
      · simp [eVec, hj, hother j hj]
    · left; ext j; by_cases hj : j = i
      · subst hj; simp [eVec]; omega
      · simp [eVec, hj, hother j hj]
  · rintro ⟨i, rfl | rfl⟩
    · exact l1Adj_add_eVec u i
    · exact l1Adj_comm (l1Adj_add_eVec v i)

lemma linfDist_le_one_of_l1Adj {d : ℕ} {u v : ZPt d} (h : l1Adj d u v) : linfDist u v ≤ 1 := by
  rw [linfDist_le_iff]; intro i
  have h1 := single_le_sum (f := fun j => (u j - v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold l1Adj at h; omega

def lineSeg (d : ℕ) (x : ZPt d) (i : Fin d) (target : ℤ) : List (ZPt d) :=
  let s : ℤ := if x i ≤ target then 1 else -1
  (List.range ((target - x i).natAbs + 1)).map (fun (k : ℕ) => Function.update x i (x i + s * (k : ℤ)))

lemma lineSeg_length (d : ℕ) (x : ZPt d) (i : Fin d) (target : ℤ) :
    (lineSeg d x i target).length = (target - x i).natAbs + 1 := by simp [lineSeg]

lemma lineSeg_isL1Path (d : ℕ) (x : ZPt d) (i : Fin d) (target : ℤ) :
    IsL1Path d x (Function.update x i target) (lineSeg d x i target) := by
  unfold IsL1Path lineSeg; dsimp only
  set s : ℤ := if x i ≤ target then 1 else -1; set n : ℕ := (target - x i).natAbs
  refine ⟨by rw [List.head?_map, List.head?_range]; simp, ?_, ?_⟩
  · rw [List.getLast?_map, show (List.range (n + 1)).getLast? = some n by rw [List.getLast?_eq_getElem?]; simp]
    simp only [Option.map_some, Option.some.injEq]
    have hend : x i + s * (n : ℤ) = target := by
      dsimp only [s, n]; split_ifs with hle
      · have := Int.natAbs_of_nonneg (show 0 ≤ target - x i by omega); omega
      · have := Int.ofNat_natAbs_of_nonpos (show target - x i ≤ 0 by omega); omega
    rw [hend]
  · intro k hk; simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]; unfold l1Adj; rw [sum_eq_single i]
    · simp only [Function.update_self]
      rw [show (x i + s * (k : ℤ)) - (x i + s * ((k + 1 : ℕ) : ℤ)) = -s by push_cast; ring, Int.natAbs_neg]
      dsimp only [s]; split_ifs <;> decide
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact absurd (mem_univ i) hi

lemma mem_lineSeg_iff (d : ℕ) (x : ZPt d) (i : Fin d) (target : ℤ) (w : ZPt d) :
    w ∈ lineSeg d x i target ↔ ∃ k ≤ (target - x i).natAbs,
      w = Function.update x i (x i + (if x i ≤ target then (1 : ℤ) else -1) * (k : ℤ)) := by
  simp only [lineSeg, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩

lemma mem_lineSeg_coord_ne {d : ℕ} {x w : ZPt d} {i j : Fin d} {target : ℤ}
    (hw : w ∈ lineSeg d x i target) (hji : j ≠ i) : w j = x j := by
  rcases (mem_lineSeg_iff d x i target w).mp hw with ⟨_, _, rfl⟩; exact Function.update_of_ne hji _ _

lemma mem_lineSeg_coord_between {d : ℕ} {x w : ZPt d} {i : Fin d} {target : ℤ}
    (hw : w ∈ lineSeg d x i target) : min (x i) target ≤ w i ∧ w i ≤ max (x i) target := by
  rcases (mem_lineSeg_iff d x i target w).mp hw with ⟨k, hk, rfl⟩
  simp only [Function.update_self]; split_ifs with hle
  · have := Int.natAbs_of_nonneg (show 0 ≤ target - x i by omega); constructor <;> omega
  · have := Int.ofNat_natAbs_of_nonpos (show target - x i ≤ 0 by omega); constructor <;> omega

lemma mem_lineSeg_linfDist_le {d : ℕ} {u x w : ZPt d} {i : Fin d} {target : ℤ} {r : ℕ}
    (hw : w ∈ lineSeg d x i target) (hx : linfDist u x ≤ r) (ht : (u i - target).natAbs ≤ r) :
    linfDist u w ≤ r := by
  rw [linfDist_le_iff] at hx ⊢; intro j; by_cases hji : j = i
  · subst hji; have := mem_lineSeg_coord_between hw; have := hx j; omega
  · rw [mem_lineSeg_coord_ne hw hji]; exact hx j

lemma mem_lineSeg_linfDist_eq {d : ℕ} {u x w : ZPt d} {i j₀ : Fin d} {target : ℤ} {r : ℕ}
    (hw : w ∈ lineSeg d x i target) (hx : linfDist u x ≤ r) (ht : (u i - target).natAbs ≤ r)
    (hne : j₀ ≠ i) (hj₀ : (u j₀ - x j₀).natAbs = r) : linfDist u w = r := by
  apply le_antisymm (mem_lineSeg_linfDist_le hw hx ht)
  have h1 := coord_natAbs_le_linfDist u w j₀; rwa [mem_lineSeg_coord_ne hw hne, hj₀] at h1

def concatPath {d : ℕ} (p q : List (ZPt d)) : List (ZPt d) := p ++ q.tail

lemma concatPath_length {d : ℕ} {u v w : ZPt d} {p q : List (ZPt d)}
    (_hp : IsL1Path d u v p) (hq : IsL1Path d v w q) :
    (concatPath p q).length = p.length + q.length - 1 := by
  rcases hq with ⟨hq1, _, _⟩
  have hqne : q ≠ [] := fun h => by rw [h] at hq1; simp at hq1
  have hqpos := List.length_pos_of_ne_nil hqne
  simp only [concatPath, List.length_append, List.length_tail]; omega

lemma mem_concatPath {d : ℕ} {p q : List (ZPt d)} {x : ZPt d} (hx : x ∈ concatPath p q) :
    x ∈ p ∨ x ∈ q := by
  rw [concatPath, List.mem_append] at hx; exact hx.imp_right List.mem_of_mem_tail

lemma concatPath_isL1Path {d : ℕ} {u v w : ZPt d} {p q : List (ZPt d)}
    (hp : IsL1Path d u v p) (hq : IsL1Path d v w q) : IsL1Path d u w (concatPath p q) := by
  rcases hp with ⟨hp_head, hp_last, hp_adj⟩; rcases hq with ⟨hq_head, hq_last, hq_adj⟩
  have hpne : p ≠ [] := fun h => by rw [h] at hp_head; simp at hp_head
  have hqne : q ≠ [] := fun h => by rw [h] at hq_head; simp at hq_head
  have hqpos := List.length_pos_of_ne_nil hqne
  refine ⟨by unfold concatPath; rw [List.head?_append_of_ne_nil _ hpne]; exact hp_head, ?_, ?_⟩
  · unfold concatPath; cases hqt : q.tail with
    | nil =>
      cases q with
      | nil => contradiction
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hq_head
        simp only [List.tail_cons] at hqt; subst hqt
        have hvw : v = w := by rw [← hq_head]; simpa using hq_last
        subst hvw; simpa using hp_last
    | cons b tl =>
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      cases q with
      | nil => contradiction
      | cons a rest => simp only [List.tail_cons] at hqt; subst hqt; simpa using hq_last
  · intro k hk
    have hklen : k + 1 < p.length + q.tail.length := by simpa [concatPath, List.length_append] using hk
    have hqtl : q.tail.length = q.length - 1 := List.length_tail
    by_cases h1 : k + 1 < p.length
    · simp only [concatPath, List.getElem_append_left (Nat.lt_of_succ_lt h1), List.getElem_append_left h1]
      exact hp_adj k h1
    · by_cases h2 : k + 1 = p.length
      · have hkp : k < p.length := by omega
        have hq2 : 1 < q.length := by omega
        simp only [concatPath, List.getElem_append_left hkp,
          List.getElem_append_right (show p.length ≤ k + 1 by omega)]
        have hplast : p[k]'hkp = v := by
          have hl : p.getLast? = some (p[p.length - 1]'(by omega)) := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          rw [hp_last] at hl; simpa [show k = p.length - 1 by omega] using (Option.some.inj hl).symm
        have hq0 : q[0]'hqpos = v := by
          have hh : q.head? = some (q[0]'hqpos) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hqpos]
          rw [hq_head] at hh; exact (Option.some.inj hh).symm
        have hq1 : q.tail[k + 1 - p.length]'(by omega) = q[1]'hq2 := by rw [List.getElem_tail]; congr 1; omega
        rw [hplast, hq1, ← hq0]; exact hq_adj 0 hq2
      · simp only [concatPath, List.getElem_append_right (show p.length ≤ k by omega),
          List.getElem_append_right (show p.length ≤ k + 1 by omega)]
        have hidx1 : (k - p.length) + 1 + 1 < q.length := by omega
        rw [List.getElem_tail _, show q.tail[k + 1 - p.length]'(by omega) = q[k - p.length + 1 + 1]'hidx1 by
          rw [List.getElem_tail]; congr 1; omega]
        exact hq_adj (k - p.length + 1) hidx1

lemma reverse_isL1Path {d : ℕ} {u v : ZPt d} {p : List (ZPt d)}
    (hp : IsL1Path d u v p) : IsL1Path d v u p.reverse := by
  rcases hp with ⟨hp_head, hp_last, hp_adj⟩
  refine ⟨by rwa [List.head?_reverse], by rwa [List.getLast?_reverse], ?_⟩
  intro k hk; rw [List.length_reverse] at hk; simp only [List.getElem_reverse]
  simpa [show p.length - 1 - (k + 1) + 1 = p.length - 1 - k by omega] using
    l1Adj_comm (hp_adj (p.length - 1 - (k + 1)) (by omega))

private lemma natAbs_sub_add_cast (a : ℤ) (r : ℕ) : (a - (a + (r : ℤ))).natAbs = r := by
  rw [show a - (a + (r : ℤ)) = -(r : ℤ) by ring, Int.natAbs_neg, Int.natAbs_natCast]

private lemma sphere_step_to_top {d : ℕ} (u p : ZPt d) (r : ℕ) (i j : Fin d)
    (hp : linfDist u p ≤ r) (hne : j ≠ i) (hj : (u j - p j).natAbs = r) :
    let p₁ := Function.update p i (u i + (r : ℤ))
    ∃ seg : List (ZPt d), IsL1Path d p p₁ seg ∧ linfDist u p₁ ≤ r ∧
      (∀ w ∈ seg, linfDist u w = r) ∧ seg.length ≤ 2 * r + 1 := by
  intro p₁
  refine ⟨lineSeg d p i (u i + (r : ℤ)), lineSeg_isL1Path d p i (u i + (r : ℤ)), ?_,
    fun w hw => mem_lineSeg_linfDist_eq hw hp (by rw [natAbs_sub_add_cast]) hne hj,
    by rw [lineSeg_length]; have := (linfDist_le_iff u p r).mp hp i; omega⟩
  rw [linfDist_le_iff]; intro k; by_cases hk : k = i
  · subst hk; simp [p₁]
  · dsimp only [p₁]; rw [Function.update_of_ne hk]; exact (linfDist_le_iff u p r).mp hp k

private lemma sphere_path_from_top_face {d : ℕ} (u p : ZPt d) (r : ℕ) (i₀ : Fin d)
    (hp : linfDist u p ≤ r) (hface : p i₀ = u i₀ + (r : ℤ)) :
    ∃ γ : List (ZPt d), IsL1Path d p (Function.update u i₀ (u i₀ + (r : ℤ))) γ ∧
      (∀ w ∈ γ, linfDist u w = r) ∧ γ.length ≤ d * r + 1 := by
  suffices hrec : ∀ (m : ℕ), m ≤ d →
      ∃ γ : List (ZPt d), IsL1Path d p (fun j : Fin d => if j.val < m ∧ j ≠ i₀ then u j else p j) γ ∧
        (∀ w ∈ γ, linfDist u w = r) ∧ γ.length ≤ m * r + 1 by
    rcases hrec d le_rfl with ⟨γ, hpath, hsph, hlen⟩
    have ht : (fun j : Fin d => if j.val < d ∧ j ≠ i₀ then u j else p j) =
        Function.update u i₀ (u i₀ + (r : ℤ)) := funext fun j => by
      by_cases hj : j = i₀
      · subst hj; simp [hface]
      · simp [hj, j.isLt]
    rw [ht] at hpath; exact ⟨γ, hpath, hsph, hlen⟩
  intro m hm; induction m with
  | zero =>
    refine ⟨[p], ⟨by simp, by simp, fun _ hk => by simp at hk⟩, fun w hw => ?_, by simp⟩
    rw [List.mem_singleton.mp hw]; apply le_antisymm hp
    have h1 := coord_natAbs_le_linfDist u p i₀; rw [hface, natAbs_sub_add_cast] at h1; exact h1
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨γ₁, hpath₁, hsph₁, hlen₁⟩
    set q : ZPt d := fun j : Fin d => if j.val < m ∧ j ≠ i₀ then u j else p j
    let idx : Fin d := ⟨m, hm⟩
    by_cases hidx : idx = i₀
    · refine ⟨γ₁, ?_, hsph₁, by nlinarith⟩
      have heq : (fun j : Fin d => if j.val < m + 1 ∧ j ≠ i₀ then u j else p j) = q := funext fun j => by
        dsimp only [q]; by_cases hj : j = i₀
        · simp [hj]
        · have hne : j.val ≠ m := fun h => hj (hidx ▸ Fin.ext h)
          simp [hj, show j.val < m + 1 ↔ j.val < m by omega]
      rwa [heq]
    · set seg := lineSeg d q idx (u idx)
      have hseg_path := lineSeg_isL1Path d q idx (u idx)
      have hq_le : linfDist u q ≤ r := (linfDist_le_iff u q r).mpr (fun j => by
        dsimp only [q]; split_ifs
        · simp
        · exact (linfDist_le_iff u p r).mp hp j)
      have hqi0 : (u i₀ - q i₀).natAbs = r := by rw [show q i₀ = u i₀ + (r : ℤ) by simp [q, hface], natAbs_sub_add_cast]
      have hseg_len : seg.length ≤ r + 1 := by rw [lineSeg_length]; have := (linfDist_le_iff u q r).mp hq_le idx; omega
      have htarget : Function.update q idx (u idx) = (fun j : Fin d => if j.val < m + 1 ∧ j ≠ i₀ then u j else p j) :=
        funext fun j => by
          by_cases hj : j = idx
          · subst hj; simp [hidx, idx]
          · rw [Function.update_of_ne hj]; dsimp only [q]
            have hne : j.val ≠ m := fun h => hj (Fin.ext h)
            simp [show j.val < m + 1 ↔ j.val < m by omega]
      rw [htarget] at hseg_path
      refine ⟨concatPath γ₁ seg, concatPath_isL1Path hpath₁ hseg_path, fun w hw =>
        (mem_concatPath hw).elim (hsph₁ w) (fun h2 => mem_lineSeg_linfDist_eq h2 hq_le (by simp) (Ne.symm hidx) hqi0), ?_⟩
      have hcat := concatPath_length hpath₁ hseg_path
      have hring : (m + 1) * r + 1 = m * r + 1 + r := by ring
      change (concatPath γ₁ seg).length ≤ _; rw [hcat]; change γ₁.length + seg.length - 1 ≤ _; omega

private lemma sphere_path_to_base {d : ℕ} (hd : 2 ≤ d) (u p : ZPt d) (r : ℕ) (hp : linfDist u p = r) :
    let i₀ : Fin d := ⟨0, by omega⟩
    ∃ γ : List (ZPt d), IsL1Path d p (Function.update u i₀ (u i₀ + (r : ℤ))) γ ∧
      (∀ w ∈ γ, linfDist u w = r) ∧ γ.length ≤ (d + 4) * r + 1 := by
  intro i₀
  have hex : ∃ j : Fin d, (u j - p j).natAbs = r := by
    by_contra hall; push Not at hall
    have hlt : ∀ j : Fin d, (u j - p j).natAbs < r := fun j =>
      lt_of_le_of_ne (hp ▸ coord_natAbs_le_linfDist u p j) (hall j)
    rcases r with _ | r'
    · exact Nat.not_lt_zero _ (hlt i₀)
    · have := (linfDist_le_iff u p r').mpr (fun j => Nat.lt_succ_iff.mp (hlt j)); omega
  rcases hex with ⟨j, hj⟩
  by_cases hj0 : j = i₀
  · subst hj0; rcases Int.natAbs_eq (u i₀ - p i₀) with hpos | hneg
    · let i₁ : Fin d := ⟨1, by omega⟩
      have hi10 : i₁ ≠ i₀ := fun h => by have := congrArg Fin.val h; simp [i₁, i₀] at this
      rcases sphere_step_to_top u p r i₁ i₀ (le_of_eq hp) hi10.symm hj with ⟨seg₁, hpath₁, hp₁_le, hsph₁, hlen₁⟩
      set p₁ := Function.update p i₁ (u i₁ + (r : ℤ))
      rcases sphere_step_to_top u p₁ r i₀ i₁ hp₁_le hi10 (by simp [p₁]) with ⟨seg₂, hpath₂, hp₂_le, hsph₂, hlen₂⟩
      set p₂ := Function.update p₁ i₀ (u i₀ + (r : ℤ))
      rcases sphere_path_from_top_face u p₂ r i₀ hp₂_le (by simp [p₂]) with ⟨γ₃, hpath₃, hsph₃, hlen₃⟩
      set γ₁₂ := concatPath seg₁ seg₂; have hpath₁₂ := concatPath_isL1Path hpath₁ hpath₂
      refine ⟨concatPath γ₁₂ γ₃, concatPath_isL1Path hpath₁₂ hpath₃, fun w hw =>
        (mem_concatPath hw).elim (fun h12 => (mem_concatPath h12).elim (hsph₁ w) (hsph₂ w)) (hsph₃ w), ?_⟩
      rw [concatPath_length hpath₁₂ hpath₃, concatPath_length hpath₁ hpath₂]
      have hring : (d + 4) * r + 1 = d * r + 1 + 4 * r := by ring
      omega
    · rcases sphere_path_from_top_face u p r i₀ (le_of_eq hp) (by omega) with ⟨γ, hpath, hsph, hlen⟩
      have := Nat.mul_le_mul_right r (show d ≤ d + 4 by omega); exact ⟨γ, hpath, hsph, by omega⟩
  · rcases sphere_step_to_top u p r i₀ j (le_of_eq hp) hj0 hj with ⟨seg₁, hpath₁, hp₁_le, hsph₁, hlen₁⟩
    set p₁ := Function.update p i₀ (u i₀ + (r : ℤ))
    rcases sphere_path_from_top_face u p₁ r i₀ hp₁_le (by simp [p₁]) with ⟨γ₂, hpath₂, hsph₂, hlen₂⟩
    refine ⟨concatPath seg₁ γ₂, concatPath_isL1Path hpath₁ hpath₂,
      fun w hw => (mem_concatPath hw).elim (hsph₁ w) (hsph₂ w), ?_⟩
    rw [concatPath_length hpath₁ hpath₂]
    have hring : (d + 4) * r + 1 = d * r + 1 + 4 * r := by ring
    omega

private lemma exists_escape_ray {d : ℕ} (u x : ZPt d) (r : ℕ) (S : Finset (ZPt d))
    (hS : S.card < 2 * d) (hxS : x ∉ S) (hxr : linfDist u x < r) :
    ∃ (p : ZPt d) (γ : List (ZPt d)), IsL1Path d x p γ ∧ linfDist u p = r ∧
      (∀ w ∈ γ, w ∉ S) ∧ (∀ w ∈ γ, linfDist u w ≤ r) ∧ γ.length ≤ 2 * r + 1 := by
  let rayT : Fin d × Bool → ℤ := fun dir => if dir.2 then u dir.1 + (r : ℤ) else u dir.1 - (r : ℤ)
  let ray : Fin d × Bool → List (ZPt d) := fun dir => lineSeg d x dir.1 (rayT dir)
  have ht_abs : ∀ dir : Fin d × Bool, (u dir.1 - rayT dir).natAbs = r := fun dir => by
    dsimp only [rayT]; cases dir.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show u dir.1 - (u dir.1 - (r : ℤ)) = (r : ℤ) by ring, Int.natAbs_natCast]
    · simp only [↓reduceIte, natAbs_sub_add_cast]
  have hfree : ∃ dir : Fin d × Bool, ∀ w ∈ ray dir, w ∉ S := by
    by_contra hall; push Not at hall; choose hit hhit_mem hhit_S using hall
    have hinj : Function.Injective hit := fun d₁ d₂ heq => by
      have hne : hit d₁ ≠ x := fun hx => hxS (hx ▸ hhit_S d₁)
      have h1_mem := hhit_mem d₁; have h2_mem := heq ▸ hhit_mem d₂
      have hx1 : (u d₁.1 - x d₁.1).natAbs < r := lt_of_le_of_lt (coord_natAbs_le_linfDist u x d₁.1) hxr
      have hc1 : hit d₁ d₁.1 ≠ x d₁.1 := fun hs => hne (funext fun j =>
        if hj : j = d₁.1 then hj ▸ hs else mem_lineSeg_coord_ne h1_mem hj)
      have hi_eq : d₁.1 = d₂.1 := by by_contra hneq; exact hc1 (mem_lineSeg_coord_ne h2_mem hneq)
      have hb_eq : d₁.2 = d₂.2 := by
        have hb1 := mem_lineSeg_coord_between h1_mem; have hb2 := mem_lineSeg_coord_between h2_mem
        rw [← hi_eq] at hb2; cases h1b : d₁.2 <;> cases h2b : d₂.2
        · rfl
        · have : rayT d₁ < x d₁.1 := by dsimp only [rayT]; rw [h1b]; simp; omega
          have : x d₁.1 < rayT d₂ := by dsimp only [rayT]; rw [← hi_eq, h2b]; simp; omega
          omega
        · have : x d₁.1 < rayT d₁ := by dsimp only [rayT]; rw [h1b]; simp; omega
          have : rayT d₂ < x d₁.1 := by dsimp only [rayT]; rw [← hi_eq, h2b]; simp; omega
          omega
        · rfl
      exact Prod.ext hi_eq hb_eq
    have hcard : Fintype.card (Fin d × Bool) ≤ S.card := by
      have hsub : univ.image hit ⊆ S := fun w hw => by
        rcases mem_image.mp hw with ⟨dir, _, rfl⟩; exact hhit_S dir
      rw [← card_univ, ← card_image_of_injective univ hinj]; exact card_le_card hsub
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard; omega
  rcases hfree with ⟨dir, hdir⟩
  refine ⟨Function.update x dir.1 (rayT dir), ray dir, lineSeg_isL1Path d x dir.1 (rayT dir), ?_, hdir,
    fun w hw => mem_lineSeg_linfDist_le hw (le_of_lt hxr) (le_of_eq (ht_abs dir)), ?_⟩
  · apply le_antisymm
    · rw [linfDist_le_iff]; intro j; by_cases hj : j = dir.1
      · subst hj; simp [ht_abs dir]
      · rw [Function.update_of_ne hj]; exact le_of_lt (lt_of_le_of_lt (coord_natAbs_le_linfDist u x j) hxr)
    · simpa [ht_abs dir] using coord_natAbs_le_linfDist u (Function.update x dir.1 (rayT dir)) dir.1
  · dsimp only [ray]; rw [lineSeg_length]
    have := lt_of_le_of_lt (coord_natAbs_le_linfDist u x dir.1) hxr
    dsimp only [rayT]; cases dir.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem local_connectivity_general {d : ℕ} (hd : 2 ≤ d) (D : ℕ)
    (S : Finset (ZPt d)) (hS : S.card < 2 * d)
    (u v : ZPt d) (hu : u ∉ S) (hv : v ∉ S) (huv : linfDist u v ≤ D) :
    ∃ γ : List (ZPt d), IsL1Path d u v γ ∧ (∀ w ∈ γ, w ∉ S) ∧
      (∀ w ∈ γ, linfDist u w ≤ D + 2 * d) ∧ γ.length ≤ (2 * d + 12) * (D + 2 * d) + 1 := by
  have hclean : ∃ r ∈ Icc (D + 1) (D + 2 * d), ∀ s ∈ S, linfDist u s ≠ r := by
    by_contra hall; push Not at hall
    have hsub : Icc (D + 1) (D + 2 * d) ⊆ S.image (fun s => linfDist u s) := fun r hr => by
      rcases hall r hr with ⟨s, hs, hsr⟩; exact mem_image.mpr ⟨s, hs, hsr⟩
    have h1 := card_le_card hsub; have h2 : (S.image (fun s => linfDist u s)).card ≤ S.card := card_image_le
    rw [Nat.card_Icc] at h1; omega
  rcases hclean with ⟨r, hr_mem, hr_clean⟩
  have hr_lo := (mem_Icc.mp hr_mem).1; have hr_hi := (mem_Icc.mp hr_mem).2
  rcases exists_escape_ray u u r S hS hu (by rw [linfDist_self]; omega) with ⟨pu, γ₁, hp₁, hpu, hγ₁S, hγ₁b, hl₁⟩
  rcases exists_escape_ray u v r S hS hv (by omega) with ⟨pv, γ₃, hp₃, hpv, hγ₃S, hγ₃b, hl₃⟩
  rcases sphere_path_to_base hd u pu r hpu with ⟨γu, hpu', hsu, hlu⟩
  rcases sphere_path_to_base hd u pv r hpv with ⟨γv, hpv', hsv, hlv⟩
  have hpv_r := reverse_isL1Path hpv'; have hp₃_r := reverse_isL1Path hp₃
  set γm := concatPath γu γv.reverse; have hpm := concatPath_isL1Path hpu' hpv_r
  set γ₁₂ := concatPath γ₁ γm; have hp₁₂ := concatPath_isL1Path hp₁ hpm
  refine ⟨concatPath γ₁₂ γ₃.reverse, concatPath_isL1Path hp₁₂ hp₃_r, ?_, ?_, ?_⟩
  · intro w hw; rcases mem_concatPath hw with h12 | h3
    · rcases mem_concatPath h12 with h1 | hm
      · exact hγ₁S w h1
      · rcases mem_concatPath hm with hu' | hv'
        · exact fun hws => hr_clean w hws (hsu w hu')
        · exact fun hws => hr_clean w hws (hsv w (List.mem_reverse.mp hv'))
    · exact hγ₃S w (List.mem_reverse.mp h3)
  · intro w hw; rcases mem_concatPath hw with h12 | h3
    · rcases mem_concatPath h12 with h1 | hm
      · exact le_trans (hγ₁b w h1) hr_hi
      · rcases mem_concatPath hm with hu' | hv'
        · exact le_trans (le_of_eq (hsu w hu')) hr_hi
        · exact le_trans (le_of_eq (hsv w (List.mem_reverse.mp hv'))) hr_hi
    · exact le_trans (hγ₃b w (List.mem_reverse.mp h3)) hr_hi
  · rw [concatPath_length hp₁₂ hp₃_r, concatPath_length hp₁ hpm, concatPath_length hpu' hpv_r,
      List.length_reverse, List.length_reverse]
    have hmul := Nat.mul_le_mul_left (2 * d + 12) hr_hi
    have : (2 * d + 12) * r = 2 * r + (d + 4) * r + (d + 4) * r + 2 * r := by ring
    omega

theorem local_connectivity {d : ℕ} (hd : 3 ≤ d)
    (S : Finset (ZPt d)) (hS : S.card < 2 * d)
    (u v : ZPt d) (hu : u ∉ S) (hv : v ∉ S) (huv : linfDist u v ≤ 20 * d + 20) :
    ∃ γ : List (ZPt d), IsL1Path d u v γ ∧ (∀ w ∈ γ, w ∉ S) ∧
      (∀ w ∈ γ, linfDist u w ≤ M_star d) ∧ γ.length ≤ L_star d := by
  rcases local_connectivity_general (by omega) (20 * d + 20) S hS u v hu hv huv with ⟨γ, hp, hSγ, hrad, hlen⟩
  refine ⟨γ, hp, hSγ, fun w hw => by have := hrad w hw; unfold M_star; omega, ?_⟩
  unfold L_star; simpa [show 20 * d + 20 + 2 * d = 22 * d + 20 by omega] using hlen

/-! ## Section 2: Discrete Nash Inequality on `Z^d` and Regular Slices (eq (11)) -/

def dirichletZ (d : ℕ) (v : ZPt d → ℝ) (E : Finset (ZPt d)) : ℝ :=
  ∑ x ∈ E, ∑ i : Fin d, (v (x + eVec d i) - v x) ^ 2

def dirichletHole (d : ℕ) (B : Finset (ZPt d)) (v : ZPt d → ℝ) (E : Finset (ZPt d)) : ℝ :=
  ∑ x ∈ E, ∑ i : Fin d, if x ∉ B ∧ x + eVec d i ∉ B then (v (x + eVec d i) - v x) ^ 2 else 0

def dirichletOnH (d : ℕ) (H : Finset (ZPt d)) (v : ZPt d → ℝ) (E : Finset (ZPt d)) : ℝ :=
  ∑ x ∈ E, ∑ i : Fin d, if x ∈ H ∧ x + eVec d i ∈ H then (v (x + eVec d i) - v x) ^ 2 else 0

lemma dirichletZ_nonneg (d : ℕ) (v : ZPt d → ℝ) (E : Finset (ZPt d)) : 0 ≤ dirichletZ d v E :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

lemma dirichletHole_nonneg (d : ℕ) (B : Finset (ZPt d)) (v : ZPt d → ℝ) (E : Finset (ZPt d)) :
    0 ≤ dirichletHole d B v E :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))

private def shiftGrid (d K : ℕ) (hK : 0 < K) (j : Fin d) : Equiv.Perm (Fin d → Fin K) where
  toFun y i := if i = j then ⟨((y i).val + 1) % K, Nat.mod_lt _ hK⟩ else y i
  invFun y i := if i = j then ⟨((y i).val + (K - 1)) % K, Nat.mod_lt _ hK⟩ else y i
  left_inv y := funext fun i => by
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; apply Fin.ext; simp only [Nat.mod_add_mod]
      rw [show (y i).val + 1 + (K - 1) = (y i).val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (y i).isLt]
    · simp [h]
  right_inv y := funext fun i => by
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; apply Fin.ext; simp only [Nat.mod_add_mod]
      rw [show (y i).val + (K - 1) + 1 = (y i).val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (y i).isLt]
    · simp [h]

private noncomputable def rootK (K : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (K : ℂ))

private lemma rootK_pow_eq_exp (K m : ℕ) :
    (rootK K) ^ m = Complex.exp (((-2 * Real.pi * (m : ℝ) / (K : ℝ)) : ℝ) * Complex.I) := by
  unfold rootK; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma norm_rootK (K : ℕ) : ‖rootK K‖ = 1 := by
  have : rootK K = Complex.exp (((-2 * Real.pi / (K : ℝ)) : ℝ) * Complex.I) := by unfold rootK; congr 1; push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

private lemma rootK_pow_mul_star (K m : ℕ) : (rootK K) ^ m * star ((rootK K) ^ m) = 1 := by
  have h1 : rootK K * star (rootK K) = 1 := by
    have h := Complex.mul_conj (rootK K); rw [Complex.normSq_eq_norm_sq, norm_rootK] at h
    simpa [Complex.star_def] using h
  rw [star_pow, ← mul_pow, h1, one_pow]

private lemma star_rootK_pow_eq_exp (K m : ℕ) :
    star ((rootK K) ^ m) = Complex.exp (((2 * Real.pi * (m : ℝ) / (K : ℝ)) : ℝ) * Complex.I) := by
  rw [rootK_pow_eq_exp, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma rootK_pow_K {K : ℕ} (hK : 0 < K) : (rootK K) ^ K = 1 := by
  rw [rootK_pow_eq_exp]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  rw [show -2 * Real.pi * (K : ℝ) / (K : ℝ) = -(2 * Real.pi) by field_simp [hK0],
    show ((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma rootK_pow_mod {K : ℕ} (hK : 0 < K) (n : ℕ) : (rootK K) ^ (n % K) = (rootK K) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n K]
  rw [pow_add, pow_mul, rootK_pow_K hK, one_pow, one_mul]

private lemma rootK_orthog {K : ℕ} (hK : 0 < K) (a b : Fin K) :
    ∑ c : Fin K, (rootK K) ^ (c.val * a.val) * star ((rootK K) ^ (c.val * b.val)) =
      if a = b then (K : ℂ) else 0 := by
  set z : ℂ := (rootK K) ^ a.val * star ((rootK K) ^ b.val)
  have hterm : ∀ c : Fin K,
      (rootK K) ^ (c.val * a.val) * star ((rootK K) ^ (c.val * b.val)) = z ^ c.val := fun c => by
    dsimp only [z]; rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul, Nat.mul_comm a.val, Nat.mul_comm b.val]
  simp_rw [hterm]; by_cases hab : a = b
  · subst hab; simp [z, rootK_pow_mul_star]
  · simp only [hab, ↓reduceIte]
    have hzK : z ^ K = 1 := by
      dsimp only [z]; rw [mul_pow, ← pow_mul, Nat.mul_comm a.val, pow_mul, rootK_pow_K hK, one_pow,
        one_mul, ← star_pow, ← pow_mul, Nat.mul_comm b.val, pow_mul, rootK_pow_K hK, one_pow, star_one]
    have hzne : z ≠ 1 := by
      intro hz1
      have hzexp : z = Complex.exp ((((b.val : ℝ) - (a.val : ℝ)) * (2 * Real.pi / (K : ℝ)) : ℝ) * Complex.I) := by
        dsimp only [z]; rw [rootK_pow_eq_exp, star_rootK_pow_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hzexp, Complex.exp_eq_one_iff] at hz1; rcases hz1 with ⟨n, hn⟩
      have hpiI : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
      have hf : (((b.val : ℝ) - (a.val : ℝ)) / (K : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        rwa [show ((((b.val : ℝ) - (a.val : ℝ)) * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ) * Complex.I =
            (((b.val : ℝ) - (a.val : ℝ)) / (K : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring] at hn
      have hdivR : ((b.val : ℝ) - (a.val : ℝ)) / (K : ℝ) = (n : ℝ) := by
        simpa using congrArg Complex.re (mul_right_cancel₀ hpiI hf)
      have hmulZ : (b.val : ℤ) - (a.val : ℤ) = n * (K : ℤ) := by
        apply Int.cast_injective (α := ℝ); push_cast; field_simp [hK0] at hdivR; linarith
      have haK := a.isLt; have hbK := b.isLt
      have hn0 : n = 0 := by
        by_contra hnz; rcases lt_or_gt_of_ne hnz with hneg | hpos
        · have : n * (K : ℤ) ≤ -(K : ℤ) := by nlinarith
          omega
        · have : (K : ℤ) ≤ n * (K : ℤ) := by nlinarith
          omega
      subst hn0; exact hab (Fin.ext (by omega))
    rw [Fin.sum_univ_eq_sum_range]
    have hmul := geom_sum_mul z K; rw [hzK, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hzne)

private noncomputable def charK (d K : ℕ) (k y : Fin d → Fin K) : ℂ :=
  ∏ j : Fin d, (rootK K) ^ ((k j).val * (y j).val)

private lemma norm_charK (d K : ℕ) (k y : Fin d → Fin K) : ‖charK d K k y‖ = 1 := by
  unfold charK; rw [norm_prod]; exact prod_eq_one (fun _ _ => by rw [norm_pow, norm_rootK, one_pow])

private lemma charK_orthog {d K : ℕ} (hK : 0 < K) (y y' : Fin d → Fin K) :
    ∑ k : Fin d → Fin K, charK d K k y * star (charK d K k y') =
      if y = y' then ((K : ℂ) ^ d) else 0 := by
  have hprod : ∀ k : Fin d → Fin K, charK d K k y * star (charK d K k y') =
      ∏ j : Fin d, ((rootK K) ^ ((k j).val * (y j).val) * star ((rootK K) ^ ((k j).val * (y' j).val))) := fun k => by
    unfold charK; rw [star_prod, ← prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j (c : Fin K) =>
    (rootK K) ^ (c.val * (y j).val) * star ((rootK K) ^ (c.val * (y' j).val)))]
  simp_rw [rootK_orthog hK]
  by_cases hy : y = y'
  · subst hy; simp
  · simp only [hy, ↓reduceIte]
    have hex : ∃ j : Fin d, y j ≠ y' j := by by_contra h; push Not at h; exact hy (funext h)
    rcases hex with ⟨j, hj⟩; exact prod_eq_zero (mem_univ j) (by simp [hj])

private noncomputable def dft (d K : ℕ) (f : (Fin d → Fin K) → ℝ) (k : Fin d → Fin K) : ℂ :=
  ∑ y : Fin d → Fin K, (f y : ℂ) * charK d K k y

private lemma norm_dft_le (d K : ℕ) (f : (Fin d → Fin K) → ℝ) (k : Fin d → Fin K) :
    ‖dft d K f k‖ ≤ ∑ y : Fin d → Fin K, |f y| :=
  le_trans (norm_sum_le _ _) (le_of_eq (sum_congr rfl (fun y _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_charK, mul_one])))

private lemma dft_plancherel {d K : ℕ} (hK : 0 < K) (f : (Fin d → Fin K) → ℝ) :
    ∑ k : Fin d → Fin K, ‖dft d K f k‖ ^ 2 = (K : ℝ) ^ d * ∑ y : Fin d → Fin K, (f y) ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  simp_rw [hsq]
  unfold dft
  calc ∑ k : Fin d → Fin K,
        (∑ y, (f y : ℂ) * charK d K k y) * star (∑ y', (f y' : ℂ) * charK d K k y')
      = ∑ k, ∑ y, ∑ y', (f y : ℂ) * (f y' : ℂ) * (charK d K k y * star (charK d K k y')) :=
        sum_congr rfl (fun k _ => by
          rw [star_sum, sum_mul]; refine sum_congr rfl (fun y _ => ?_); rw [mul_sum]
          exact sum_congr rfl (fun y' _ => by rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring))
    _ = ∑ y, ∑ y', (f y : ℂ) * (f y' : ℂ) * ∑ k, (charK d K k y * star (charK d K k y')) := by
        rw [sum_comm]; refine sum_congr rfl (fun y _ => ?_)
        rw [sum_comm]; exact sum_congr rfl (fun _ _ => (mul_sum _ _ _).symm)
    _ = ∑ y, (f y : ℂ) * (f y : ℂ) * ((K : ℂ) ^ d) := sum_congr rfl (fun y _ => by
        simp_rw [charK_orthog hK]
        rw [sum_eq_single y (fun y' _ hne => by simp [Ne.symm hne]) (fun hy => absurd (mem_univ y) hy)]
        simp)
    _ = (K : ℂ) ^ d * ∑ y, (f y : ℂ) ^ 2 := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)

private lemma charK_unshift {d K : ℕ} (hK : 0 < K) (j : Fin d) (k y : Fin d → Fin K) :
    charK d K k ((shiftGrid d K hK j).symm y) = star ((rootK K) ^ (k j).val) * charK d K k y := by
  unfold charK
  rw [← mul_prod_erase univ _ (mem_univ j)]; conv_rhs => rw [← mul_prod_erase univ _ (mem_univ j)]
  rw [← mul_assoc]; congr 1
  · have hc : ((shiftGrid d K hK j).symm y j).val = ((y j).val + (K - 1)) % K := by simp [shiftGrid]
    rw [hc]
    have hmod : ((k j).val * (((y j).val + (K - 1)) % K) + (k j).val) % K = ((k j).val * (y j).val) % K := by
      rw [Nat.add_mod, show (k j).val * (((y j).val + (K - 1)) % K) % K = ((k j).val * ((y j).val + (K - 1))) % K by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod], ← Nat.add_mod]
      have h2 : (k j).val * ((y j).val + (K - 1)) + (k j).val = (k j).val * (y j).val + (k j).val * K := by
        have hK1 : (K - 1) + 1 = K := by omega
        calc (k j).val * ((y j).val + (K - 1)) + (k j).val
            = (k j).val * (y j).val + (k j).val * ((K - 1) + 1) := by ring
          _ = _ := by rw [hK1]
      rw [h2, Nat.add_mul_mod_self_right]
    have hpow : (rootK K) ^ ((k j).val * (((y j).val + (K - 1)) % K)) * (rootK K) ^ (k j).val =
        (rootK K) ^ ((k j).val * (y j).val) := by rw [← pow_add, ← rootK_pow_mod hK, hmod, rootK_pow_mod hK]
    calc (rootK K) ^ ((k j).val * (((y j).val + (K - 1)) % K))
        = (rootK K) ^ ((k j).val * (((y j).val + (K - 1)) % K)) *
            ((rootK K) ^ (k j).val * star ((rootK K) ^ (k j).val)) := by rw [rootK_pow_mul_star, mul_one]
      _ = ((rootK K) ^ ((k j).val * (((y j).val + (K - 1)) % K)) * (rootK K) ^ (k j).val) *
            star ((rootK K) ^ (k j).val) := by ring
      _ = _ := by rw [hpow]; ring
  · exact prod_congr rfl (fun i hi => by simp [shiftGrid, (mem_erase.mp hi).1])

private noncomputable def sinEig (K : ℕ) (c : Fin K) : ℝ :=
  4 * (Real.sin (Real.pi * (c.val : ℝ) / (K : ℝ))) ^ 2

private lemma dft_dirichlet {d K : ℕ} (hK : 0 < K) (f : (Fin d → Fin K) → ℝ) :
    ∑ k : Fin d → Fin K, (∑ j : Fin d, sinEig K (k j)) * ‖dft d K f k‖ ^ 2 =
      (K : ℝ) ^ d * ∑ y : Fin d → Fin K, ∑ j : Fin d, (f (shiftGrid d K hK j y) - f y) ^ 2 := by
  have hshift : ∀ (j : Fin d) (k : Fin d → Fin K),
      dft d K (fun y => f (shiftGrid d K hK j y) - f y) k = (star ((rootK K) ^ (k j).val) - 1) * dft d K f k := fun j k => by
    unfold dft
    have hsp : ∑ y, (((f (shiftGrid d K hK j y) - f y : ℝ) : ℂ) * charK d K k y) =
        (∑ y, (f (shiftGrid d K hK j y) : ℂ) * charK d K k y) - ∑ y, (f y : ℂ) * charK d K k y := by
      rw [← sum_sub_distrib]; exact sum_congr rfl (fun _ _ => by push_cast; ring)
    rw [hsp, ← Equiv.sum_comp (shiftGrid d K hK j).symm]
    have hs : ∑ y, (f (shiftGrid d K hK j ((shiftGrid d K hK j).symm y)) : ℂ) * charK d K k ((shiftGrid d K hK j).symm y) =
        star ((rootK K) ^ (k j).val) * ∑ y, (f y : ℂ) * charK d K k y := by
      rw [mul_sum]; refine sum_congr rfl (fun y _ => ?_)
      simp only [Equiv.apply_symm_apply, charK_unshift hK]; ring
    rw [hs]; ring
  have hsin : ∀ c : Fin K, ‖star ((rootK K) ^ c.val) - 1‖ ^ 2 = sinEig K c := fun c => by
    rw [star_rootK_pow_eq_exp]; unfold sinEig; set θ : ℝ := Real.pi * (c.val : ℝ) / (K : ℝ)
    rw [show 2 * Real.pi * (c.val : ℝ) / (K : ℝ) = 2 * θ by dsimp only [θ]; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im]
    have hsc := Real.sin_sq_add_cos_sq (2 * θ)
    have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith
  have h1 : ∀ j : Fin d, ∑ k, sinEig K (k j) * ‖dft d K f k‖ ^ 2 =
      (K : ℝ) ^ d * ∑ y, (f (shiftGrid d K hK j y) - f y) ^ 2 := fun j => by
    rw [← dft_plancherel hK (fun y => f (shiftGrid d K hK j y) - f y)]
    exact sum_congr rfl (fun k _ => by rw [hshift j k, norm_mul, mul_pow, hsin])
  simp_rw [sum_mul]; rw [sum_comm]; simp_rw [h1]; rw [← mul_sum, sum_comm]

private def freqDist (K : ℕ) (c : Fin K) : ℕ := min c.val (K - c.val)
private def kNorm {d K : ℕ} (k : Fin d → Fin K) : ℕ := univ.sup (fun j => freqDist K (k j))

private lemma four_sin_sq_ge {K : ℕ} (hK : 0 < K) (c : Fin K) :
    16 * ((freqDist K c : ℝ) / (K : ℝ)) ^ 2 ≤ sinEig K c := by
  unfold sinEig; have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set r : ℕ := freqDist K c
  have hθ_le : Real.pi * (r : ℝ) / (K : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
    have h2r : (2 : ℝ) * (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 * r ≤ K by dsimp only [r, freqDist]; omega)
    nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin (by positivity) hθ_le
  rw [show 2 / Real.pi * (Real.pi * (r : ℝ) / (K : ℝ)) = 2 * ((r : ℝ) / (K : ℝ)) by field_simp [Real.pi_ne_zero]] at hj
  have hsin_eq : Real.sin (Real.pi * (r : ℝ) / (K : ℝ)) = Real.sin (Real.pi * (c.val : ℝ) / (K : ℝ)) := by
    dsimp only [r, freqDist]; by_cases hle : c.val ≤ K - c.val
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle),
        show Real.pi * ((K - c.val : ℕ) : ℝ) / (K : ℝ) = Real.pi - Real.pi * (c.val : ℝ) / (K : ℝ) by
          rw [Nat.cast_sub (le_of_lt c.isLt)]; field_simp [ne_of_gt hKpos], Real.sin_pi_sub]
  rw [hsin_eq] at hj; nlinarith [pow_le_pow_left₀ (by positivity) hj 2]

private lemma card_low_freq (d K M : ℕ) :
    (univ.filter (fun k : Fin d → Fin K => kNorm k < M)).card ≤ (2 * M) ^ d := by
  let A : Finset (Fin K) := univ.filter (fun c : Fin K => freqDist K c < M)
  have hA : A.card ≤ 2 * M := by
    have hsub : A.image Fin.val ⊆ range M ∪ Ico (K - M) K := fun n hn => by
      rcases mem_image.mp hn with ⟨c, hc, rfl⟩
      have hlt : freqDist K c < M := (mem_filter.mp hc).2
      rw [mem_union, mem_range, mem_Ico]; unfold freqDist at hlt; have := c.isLt
      by_cases h1 : c.val < M
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, this⟩
    have h1 := (card_image_of_injective A Fin.val_injective).symm
    have h2 := card_le_card hsub; have h3 := card_union_le (range M) (Ico (K - M) K)
    rw [card_range, Nat.card_Ico] at h3; omega
  have hsub : univ.filter (fun k : Fin d → Fin K => kNorm k < M) ⊆ Fintype.piFinset (fun _ : Fin d => A) := by
    intro k hk; rw [Fintype.mem_piFinset]; intro j
    have hlt : univ.sup (fun i => freqDist K (k i)) < M := (mem_filter.mp hk).2
    have hle := le_sup (f := fun i => freqDist K (k i)) (mem_univ j)
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  calc (univ.filter (fun k : Fin d → Fin K => kNorm k < M)).card
      ≤ (Fintype.piFinset (fun _ : Fin d => A)).card := card_le_card hsub
    _ = A.card ^ d := by simp [Fintype.card_piFinset]
    _ ≤ (2 * M) ^ d := Nat.pow_le_pow_left hA d

private lemma torus_nash_split {d K M : ℕ} (hK : 0 < K) (hM : 1 ≤ M) (f : (Fin d → Fin K) → ℝ) :
    ∑ y : Fin d → Fin K, (f y) ^ 2 ≤
      ((2 * (M : ℝ) / (K : ℝ)) ^ d) * (∑ y : Fin d → Fin K, |f y|) ^ 2 +
      (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 *
        ∑ y : Fin d → Fin K, ∑ j : Fin d, (f (shiftGrid d K hK j y) - f y) ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKdpos : (0 : ℝ) < (K : ℝ) ^ d := pow_pos hKpos d
  let low := univ.filter (fun k : Fin d → Fin K => kNorm k < M)
  let high := univ.filter (fun k : Fin d → Fin K => ¬ kNorm k < M)
  let L1 : ℝ := ∑ y, |f y|
  let E : ℝ := ∑ y, ∑ j : Fin d, (f (shiftGrid d K hK j y) - f y) ^ 2
  have hlow : ∑ k ∈ low, ‖dft d K f k‖ ^ 2 ≤ ((2 * (M : ℝ)) ^ d) * L1 ^ 2 :=
    calc _ ≤ ∑ _k ∈ low, L1 ^ 2 := sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_dft_le d K f k) 2)
      _ = (low.card : ℝ) * L1 ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_low_freq d K M) (sq_nonneg _)
  have hhigh : ∑ k ∈ high, ‖dft d K f k‖ ^ 2 ≤ (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * ((K : ℝ) ^ d * E) := by
    rw [← dft_dirichlet hK f]
    have hcoeff : ∀ k ∈ high, 16 * ((M : ℝ) / (K : ℝ)) ^ 2 ≤ ∑ j : Fin d, sinEig K (k j) := fun k hk => by
      have hge : M ≤ kNorm k := Nat.le_of_not_lt (mem_filter.mp hk).2
      have hex : ∃ j : Fin d, freqDist K (k j) = kNorm k := by
        by_contra hall; push Not at hall
        have hlt : ∀ j : Fin d, freqDist K (k j) < kNorm k := fun j =>
          lt_of_le_of_ne (le_sup (f := fun i => freqDist K (k i)) (mem_univ j)) (hall j)
        have hle : kNorm k ≤ kNorm k - 1 := Finset.sup_le (fun j _ => by have := hlt j; omega)
        omega
      rcases hex with ⟨j, hj⟩
      have hsq := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by rw [hj]; exact_mod_cast hge : (M : ℝ) ≤ (freqDist K (k j) : ℝ)) (le_of_lt hKpos)) 2
      have h2 := four_sin_sq_ge hK (k j)
      have h3 := single_le_sum (f := fun i => sinEig K (k i)) (fun _ _ => by unfold sinEig; positivity) (mem_univ j)
      linarith
    have hmul_le : 16 * ((M : ℝ) / (K : ℝ)) ^ 2 * ∑ k ∈ high, ‖dft d K f k‖ ^ 2 ≤
        ∑ k, (∑ j : Fin d, sinEig K (k j)) * ‖dft d K f k‖ ^ 2 := by
      rw [mul_sum]
      exact le_trans (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (hcoeff k hk) (sq_nonneg _)))
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => mul_nonneg (sum_nonneg (fun _ _ => by unfold sinEig; positivity)) (sq_nonneg _)))
    have hcancel : (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * (16 * ((M : ℝ) / (K : ℝ)) ^ 2) = 1 := by
      field_simp [ne_of_gt hKpos, ne_of_gt hMpos]
    calc _ = (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * (16 * ((M : ℝ) / (K : ℝ)) ^ 2 * ∑ k ∈ high, ‖dft d K f k‖ ^ 2) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul_le (by positivity)
  have htotal : (K : ℝ) ^ d * ∑ y, (f y) ^ 2 ≤ ((2 * (M : ℝ)) ^ d) * L1 ^ 2 +
      (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * ((K : ℝ) ^ d * E) := by
    rw [← dft_plancherel hK f, ← sum_filter_add_sum_filter_not univ (fun k : Fin d → Fin K => kNorm k < M)]; linarith
  have hdiv := div_le_div_of_nonneg_right htotal (le_of_lt hKdpos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hKdpos), add_div,
    show ((2 * (M : ℝ)) ^ d * L1 ^ 2) / (K : ℝ) ^ d = (2 * (M : ℝ) / (K : ℝ)) ^ d * L1 ^ 2 by rw [div_pow]; ring,
    show ((1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * ((K : ℝ) ^ d * E)) / (K : ℝ) ^ d =
      (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * E by field_simp [ne_of_gt hKdpos]] at hdiv
  exact hdiv

private lemma embed_box_bij {d R K : ℕ} (hK : 4 * R + 4 ≤ K) (lo hi : ℕ) (hhi : hi ≤ 2 * R + 2)
    (S : Finset (ZPt d))
    (hmap : ∀ y : Fin d → Fin K, (∀ i, lo ≤ (y i).val ∧ (y i).val ≤ hi) → (fun i => ((y i).val : ℤ) - (R : ℤ) - 1) ∈ S)
    (hinv : ∀ x ∈ S, ∀ i : Fin d, (lo : ℤ) ≤ x i + (R : ℤ) + 1 ∧ x i + (R : ℤ) + 1 ≤ hi)
    (G : (Fin d → Fin K) → ℝ) (H : ZPt d → ℝ)
    (hGH : ∀ y : Fin d → Fin K, (∀ i, lo ≤ (y i).val ∧ (y i).val ≤ hi) → G y = H (fun i => ((y i).val : ℤ) - (R : ℤ) - 1)) :
    ∑ y ∈ univ.filter (fun y : Fin d → Fin K => ∀ i, lo ≤ (y i).val ∧ (y i).val ≤ hi), G y = ∑ x ∈ S, H x := by
  refine sum_bij (fun y _ i => ((y i).val : ℤ) - (R : ℤ) - 1) (fun y hy => hmap y (mem_filter.mp hy).2)
    (fun y₁ _ y₂ _ heq => funext fun i => Fin.ext (by have := congrFun heq i; omega))
    (fun x hx => ?_) (fun y hy => hGH y (mem_filter.mp hy).2)
  let y : Fin d → Fin K := fun i => ⟨(x i + (R : ℤ) + 1).toNat, by have := hinv x hx i; omega⟩
  exact ⟨y, mem_filter.mpr ⟨mem_univ y, fun i => by have := hinv x hx i; dsimp only [y]; omega⟩,
    funext fun i => by have := hinv x hx i; dsimp only [y]; omega⟩

private lemma embed_box_nash_split {d R K M : ℕ} (hK : 4 * R + 4 ≤ K) (hM : 1 ≤ M)
    (v : ZPt d → ℝ) (hsupp : ∀ x : ZPt d, x ∉ linfBall d 0 R → v x = 0) :
    ∑ x ∈ linfBall d 0 R, (v x) ^ 2 ≤ ((2 * (M : ℝ) / (K : ℝ)) ^ d) * (∑ x ∈ linfBall d 0 R, |v x|) ^ 2 +
      (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * dirichletZ d v (linfBall d 0 (R + 1)) := by
  have hKpos : 0 < K := by omega
  let f : (Fin d → Fin K) → ℝ := fun y =>
    if ∀ i : Fin d, 1 ≤ (y i).val ∧ (y i).val ≤ 2 * R + 1 then v (fun i => ((y i).val : ℤ) - (R : ℤ) - 1) else 0
  have hball_iff : ∀ (r : ℕ) (x : ZPt d), x ∈ linfBall d 0 r ↔ ∀ i : Fin d, (x i).natAbs ≤ r := fun r x => by
    rw [mem_linfBall_iff, linfDist_le_iff]; simp
  have hbox : ∀ g : ℝ → ℝ, g 0 = 0 → ∑ y : Fin d → Fin K, g (f y) = ∑ x ∈ linfBall d 0 R, g (v x) := fun g hg0 => by
    have hrest : ∑ y, g (f y) = ∑ y ∈ univ.filter (fun y : Fin d → Fin K => ∀ i, 1 ≤ (y i).val ∧ (y i).val ≤ 2 * R + 1), g (f y) := by
      symm; refine sum_subset (subset_univ _) (fun y _ hy => ?_)
      have hnot : ¬ ∀ i : Fin d, 1 ≤ (y i).val ∧ (y i).val ≤ 2 * R + 1 := fun h => hy (mem_filter.mpr ⟨mem_univ y, h⟩)
      simp only [f, hnot, ↓reduceIte, hg0]
    rw [hrest]
    exact embed_box_bij hK 1 (2 * R + 1) (by omega) (linfBall d 0 R)
      (fun y hy => (hball_iff R _).mpr (fun i => by have := hy i; omega))
      (fun x hx i => by have := (hball_iff R x).mp hx i; omega) _ _ (fun y hy => by simp [f, hy])
  have hdir : ∑ y : Fin d → Fin K, ∑ j : Fin d, (f (shiftGrid d K hKpos j y) - f y) ^ 2 =
      dirichletZ d v (linfBall d 0 (R + 1)) := by
    have hrest : ∑ y, ∑ j : Fin d, (f (shiftGrid d K hKpos j y) - f y) ^ 2 =
        ∑ y ∈ univ.filter (fun y : Fin d → Fin K => ∀ i, 0 ≤ (y i).val ∧ (y i).val ≤ 2 * R + 2),
          ∑ j : Fin d, (f (shiftGrid d K hKpos j y) - f y) ^ 2 := by
      symm; refine sum_subset (subset_univ _) (fun y _ hy => ?_)
      have hex : ∃ i : Fin d, 2 * R + 2 < (y i).val := by
        by_contra hall; push Not at hall
        exact hy (mem_filter.mpr ⟨mem_univ y, fun i => ⟨Nat.zero_le _, hall i⟩⟩)
      rcases hex with ⟨i, hi⟩; refine sum_eq_zero (fun j _ => ?_)
      have hfy : f y = 0 := by
        have hnot : ¬ ∀ l : Fin d, 1 ≤ (y l).val ∧ (y l).val ≤ 2 * R + 1 := fun h => by have := (h i).2; omega
        simp only [f, hnot, ↓reduceIte]
      have hfs : f (shiftGrid d K hKpos j y) = 0 := by
        have hnot : ¬ ∀ l : Fin d, 1 ≤ (shiftGrid d K hKpos j y l).val ∧ (shiftGrid d K hKpos j y l).val ≤ 2 * R + 1 := by
          intro h; have hli := h i; by_cases hij : i = j
          · subst hij; simp only [shiftGrid, Equiv.coe_fn_mk, ↓reduceIte] at hli
            by_cases hw : (y i).val + 1 < K
            · rw [Nat.mod_eq_of_lt hw] at hli; omega
            · have : (y i).val + 1 = K := by have := (y i).isLt; omega
              rw [this, Nat.mod_self] at hli; omega
          · simp only [shiftGrid, Equiv.coe_fn_mk, hij, ↓reduceIte] at hli; omega
        simp only [f, hnot, ↓reduceIte]
      rw [hfy, hfs]; norm_num
    rw [hrest]; unfold dirichletZ
    refine embed_box_bij hK 0 (2 * R + 2) le_rfl (linfBall d 0 (R + 1))
      (fun y hy => (hball_iff (R + 1) _).mpr (fun i => by have := hy i; omega))
      (fun x hx i => by have := (hball_iff (R + 1) x).mp hx i; omega) _ _ (fun y hy => ?_)
    set x : ZPt d := fun i => ((y i).val : ℤ) - (R : ℤ) - 1
    have hfy : f y = v x := by
      dsimp only [f]; split_ifs with hin
      · rfl
      · symm; exact hsupp x (fun hm => hin (fun i => by have := (hball_iff R x).mp hm i; dsimp only [x] at this; omega))
    refine sum_congr rfl (fun j _ => ?_)
    have hsv : ∀ i : Fin d, ((shiftGrid d K hKpos j y i).val : ℤ) - (R : ℤ) - 1 = (x + eVec d j) i := fun i => by
      by_cases hij : i = j
      · subst hij; simp only [shiftGrid, Equiv.coe_fn_mk, ↓reduceIte, Pi.add_apply, eVec, x]
        rw [Nat.mod_eq_of_lt (by have := (hy i).2; omega)]; push_cast; ring
      · simp [shiftGrid, hij, eVec, x]
    have hfs : f (shiftGrid d K hKpos j y) = v (x + eVec d j) := by
      dsimp only [f]; split_ifs with hin
      · congr 1; exact funext hsv
      · symm; exact hsupp (x + eVec d j) (fun hm => hin (fun i => by
          have := (hball_iff R _).mp hm i; rw [← hsv i] at this; omega))
    rw [hfy, hfs]
  have hsplit := torus_nash_split hKpos hM f
  rwa [hbox (fun t => t ^ 2) (by norm_num), hbox abs abs_zero, hdir] at hsplit

private lemma zero_of_dirichletZ_zero {d R : ℕ} (hd : 1 ≤ d) (v : ZPt d → ℝ)
    (hsupp : ∀ x : ZPt d, x ∉ linfBall d 0 R → v x = 0)
    (hD : dirichletZ d v (linfBall d 0 (R + 1)) = 0) : ∀ x : ZPt d, v x = 0 := by
  have hedge : ∀ x ∈ linfBall d 0 (R + 1), ∀ i : Fin d, v (x + eVec d i) = v x := fun x hx i => by
    have h1 := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp hD x hx
    have h2 := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 i (mem_univ i)
    linarith [sq_eq_zero_iff.mp h2]
  let i₀ : Fin d := ⟨0, by omega⟩
  have hwalk : ∀ k : ℕ, ∀ y : ZPt d, y ∈ linfBall d 0 R → ((R : ℤ) + 1 - y i₀).toNat ≤ k → v y = 0 := by
    intro k; induction k with
    | zero =>
      intro y hy hle; rw [mem_linfBall_iff, linfDist_le_iff] at hy
      have := hy i₀; simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at this; omega
    | succ k ih =>
      intro y hy hle; rw [← hedge y (linfBall_mono (Nat.le_succ R) hy) i₀]
      by_cases hnext : y + eVec d i₀ ∈ linfBall d 0 R
      · apply ih _ hnext; rw [mem_linfBall_iff, linfDist_le_iff] at hy
        have := hy i₀; simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg, Pi.add_apply, eVec, ↓reduceIte] at this ⊢; omega
      · exact hsupp _ hnext
  intro x; by_cases hx : x ∈ linfBall d 0 R
  · exact hwalk _ x hx le_rfl
  · exact hsupp x hx

noncomputable def C_nash (d : ℕ) : ℝ := ((2 : ℝ) ^ d + 1) ^ (1 + 2 / (d : ℝ))
lemma C_nash_pos (d : ℕ) : 0 < C_nash d := Real.rpow_pos_of_pos (by positivity) _

private theorem discrete_nash_Z_zero {d R : ℕ} (hd : 1 ≤ d)
    (v : ZPt d → ℝ) (hsupp : ∀ x : ZPt d, x ∉ linfBall d 0 R → v x = 0) :
    (∑ x ∈ linfBall d 0 R, (v x) ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      C_nash d * dirichletZ d v (linfBall d 0 (R + 1)) * (∑ x ∈ linfBall d 0 R, |v x|) ^ (4 / (d : ℝ)) := by
  set L2 : ℝ := ∑ x ∈ linfBall d 0 R, (v x) ^ 2; set L1 : ℝ := ∑ x ∈ linfBall d 0 R, |v x|
  set D : ℝ := dirichletZ d v (linfBall d 0 (R + 1))
  have hL2_nn : 0 ≤ L2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hL1_nn : 0 ≤ L1 := sum_nonneg (fun _ _ => abs_nonneg _)
  have hD_nn : 0 ≤ D := dirichletZ_nonneg d v _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : (0 : ℝ) < 1 + 2 / (d : ℝ) := by positivity
  by_cases hD0 : D = 0
  · have hL20 : L2 = 0 := by simp [L2, zero_of_dirichletZ_zero hd v hsupp hD0]
    rw [hL20, Real.zero_rpow (ne_of_gt hexp_pos), hD0]; simp
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
  by_cases hL10 : L1 = 0
  · have hv0 : ∀ x ∈ linfBall d 0 R, v x = 0 := fun x hx =>
      abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hL10 x hx)
    have hL20 : L2 = 0 := sum_eq_zero (fun x hx => by simp [hv0 x hx])
    rw [hL20, Real.zero_rpow (ne_of_gt hexp_pos)]
    exact mul_nonneg (mul_nonneg (le_of_lt (C_nash_pos d)) hD_nn) (Real.rpow_nonneg hL1_nn _)
  have hL1_pos : 0 < L1 := lt_of_le_of_ne hL1_nn (Ne.symm hL10)
  by_cases hlarge : L1 ^ 2 ≤ D
  · have hL2_le : L2 ≤ L1 ^ 2 := by
      dsimp only [L2, L1]
      rw [show ∑ x ∈ linfBall d 0 R, (v x) ^ 2 = ∑ x ∈ linfBall d 0 R, |v x| ^ 2 from sum_congr rfl (fun _ _ => (sq_abs _).symm)]
      exact sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
    have h2 : (L1 ^ 2) ^ (1 + 2 / (d : ℝ)) = L1 ^ 2 * L1 ^ (4 / (d : ℝ)) := by
      rw [← Real.rpow_two L1, ← Real.rpow_mul (le_of_lt hL1_pos),
        show (2 : ℝ) * (1 + 2 / (d : ℝ)) = 2 + 4 / (d : ℝ) by ring, Real.rpow_add hL1_pos, Real.rpow_two]
    have hC1 : (1 : ℝ) ≤ C_nash d :=
      Real.one_le_rpow (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]) (le_of_lt hexp_pos)
    calc L2 ^ (1 + 2 / (d : ℝ)) ≤ L1 ^ 2 * L1 ^ (4 / (d : ℝ)) := by rw [← h2]; exact Real.rpow_le_rpow hL2_nn hL2_le (le_of_lt hexp_pos)
      _ ≤ D * L1 ^ (4 / (d : ℝ)) := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hL1_nn (4 / (d : ℝ)))
      _ ≤ C_nash d * D * L1 ^ (4 / (d : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hD_nn) (Real.rpow_nonneg hL1_nn (4 / (d : ℝ)))]
  · set α : ℝ := (d : ℝ) / ((d : ℝ) + 2); set β : ℝ := (4 : ℝ) / ((d : ℝ) + 2)
    set s : ℝ := (D / L1 ^ 2) ^ ((1 : ℝ) / ((d : ℝ) + 2))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hD_pos (sq_pos_of_pos hL1_pos)) _
    let K : ℕ := max (4 * R + 4) (Nat.ceil (2 / s) + 1)
    have hK_s : 2 ≤ s * (K : ℝ) := by
      have hdiv : 2 / s ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right (4 * R + 4) _))
      linarith [(div_le_iff₀ hs_pos).mp hdiv]
    let M : ℕ := Nat.floor (s * (K : ℝ))
    have hM_ge2 : 2 ≤ M := Nat.le_floor hK_s
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMK_le : (M : ℝ) / (K : ℝ) ≤ s := (div_le_iff₀ hKpos).mpr (Nat.floor_le (by positivity))
    have hKM_le : (K : ℝ) / (M : ℝ) ≤ 2 / s := by
      have hlt := Nat.lt_floor_add_one (s * (K : ℝ)); have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      rw [div_le_div_iff₀ hMpos hs_pos]; linarith
    have hsplit := embed_box_nash_split (K := K) (M := M) (le_max_left (4 * R + 4) _) (by omega) v hsupp
    have hterm1 : (2 * (M : ℝ) / (K : ℝ)) ^ d * L1 ^ 2 ≤ (2 : ℝ) ^ d * (s ^ d * L1 ^ 2) := by
      have hpow := pow_le_pow_left₀ (by positivity) (show 2 * (M : ℝ) / (K : ℝ) ≤ 2 * s by rw [mul_div_assoc]; linarith) d
      rw [mul_pow] at hpow; nlinarith [sq_nonneg L1]
    have hterm2 : (1 / 16 : ℝ) * ((K : ℝ) / (M : ℝ)) ^ 2 * D ≤ s ^ (-(2 : ℝ)) * D := by
      have hpow := pow_le_pow_left₀ (by positivity) hKM_le 2
      have h2s : (1 / 16 : ℝ) * (2 / s) ^ 2 = (1 / 4 : ℝ) * s ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hs_pos), Real.rpow_two]; field_simp [ne_of_gt hs_pos]; ring
      exact mul_le_mul_of_nonneg_right (by nlinarith [Real.rpow_nonneg (le_of_lt hs_pos) (-(2 : ℝ))]) hD_nn
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
    have hopt1 : s ^ d * L1 ^ 2 = D ^ α * L1 ^ β := by
      dsimp only [s, α, β]; rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt (div_pos hD_pos (sq_pos_of_pos hL1_pos))),
        Real.div_rpow (le_of_lt hD_pos) (le_of_lt (sq_pos_of_pos hL1_pos)), ← Real.rpow_two L1, ← Real.rpow_mul (le_of_lt hL1_pos),
        show (1 : ℝ) / ((d : ℝ) + 2) * (d : ℝ) = (d : ℝ) / ((d : ℝ) + 2) by ring,
        show D ^ ((d : ℝ) / ((d : ℝ) + 2)) / L1 ^ (2 * ((d : ℝ) / ((d : ℝ) + 2))) * L1 ^ (2 : ℝ) =
          D ^ ((d : ℝ) / ((d : ℝ) + 2)) * (L1 ^ (2 : ℝ) / L1 ^ (2 * ((d : ℝ) / ((d : ℝ) + 2)))) by ring,
        ← Real.rpow_sub hL1_pos, show (2 : ℝ) - 2 * ((d : ℝ) / ((d : ℝ) + 2)) = 4 / ((d : ℝ) + 2) by field_simp [hd2_ne]; ring]
    have hopt2 : s ^ (-(2 : ℝ)) * D = D ^ α * L1 ^ β := by
      dsimp only [s, α, β]; rw [← Real.rpow_mul (le_of_lt (div_pos hD_pos (sq_pos_of_pos hL1_pos))),
        Real.div_rpow (le_of_lt hD_pos) (le_of_lt (sq_pos_of_pos hL1_pos)), ← Real.rpow_two L1, ← Real.rpow_mul (le_of_lt hL1_pos),
        show (1 : ℝ) / ((d : ℝ) + 2) * -(2 : ℝ) = -(2 : ℝ) / ((d : ℝ) + 2) by ring,
        show D ^ (-(2 : ℝ) / ((d : ℝ) + 2)) / L1 ^ (2 * (-(2 : ℝ) / ((d : ℝ) + 2))) * D =
          (D ^ (-(2 : ℝ) / ((d : ℝ) + 2)) * D ^ (1 : ℝ)) * L1 ^ (-(2 * (-(2 : ℝ) / ((d : ℝ) + 2)))) by
            rw [Real.rpow_one, Real.rpow_neg (le_of_lt hL1_pos)]; ring,
        ← Real.rpow_add hD_pos,
        show -(2 : ℝ) / ((d : ℝ) + 2) + 1 = (d : ℝ) / ((d : ℝ) + 2) by field_simp [hd2_ne]; ring,
        show -(2 * (-(2 : ℝ) / ((d : ℝ) + 2))) = 4 / ((d : ℝ) + 2) by ring]
    have hL2_bound : L2 ≤ ((2 : ℝ) ^ d + 1) * (D ^ α * L1 ^ β) := by
      have : L2 ≤ (2 : ℝ) ^ d * (s ^ d * L1 ^ 2) + s ^ (-(2 : ℝ)) * D := by linarith
      rw [hopt1, hopt2] at this; linarith
    have hpow := Real.rpow_le_rpow hL2_nn hL2_bound (le_of_lt hexp_pos)
    rw [Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg hL1_nn _)),
      Real.mul_rpow (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg hL1_nn _), ← Real.rpow_mul hD_nn, ← Real.rpow_mul hL1_nn,
      show α * (1 + 2 / (d : ℝ)) = 1 by dsimp only [α]; field_simp [ne_of_gt hd_pos, hd2_ne],
      show β * (1 + 2 / (d : ℝ)) = 4 / (d : ℝ) by dsimp only [β]; field_simp [ne_of_gt hd_pos, hd2_ne],
      Real.rpow_one] at hpow
    unfold C_nash; linarith

theorem discrete_nash_Z {d R : ℕ} (hd : 1 ≤ d) (u : ZPt d)
    (v : ZPt d → ℝ) (hsupp : ∀ x : ZPt d, x ∉ linfBall d u R → v x = 0) :
    (∑ x ∈ linfBall d u R, (v x) ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      C_nash d * dirichletZ d v (linfBall d u (R + 1)) * (∑ x ∈ linfBall d u R, |v x|) ^ (4 / (d : ℝ)) := by
  let w : ZPt d → ℝ := fun y => v (u + y)
  have hmem_add : ∀ (r : ℕ) (y : ZPt d), u + y ∈ linfBall d u r ↔ y ∈ linfBall d 0 r := fun r y => by
    rw [mem_linfBall_iff, mem_linfBall_iff, linfDist_le_iff, linfDist_le_iff]
    exact forall_congr' (fun i => by simp only [Pi.add_apply, Pi.zero_apply]; rw [show u i - (u i + y i) = 0 - y i by ring])
  have hshift : ∀ (r : ℕ) (g : ZPt d → ℝ), ∑ y ∈ linfBall d 0 r, g (u + y) = ∑ x ∈ linfBall d u r, g x :=
    fun r g => sum_bij (fun y _ => u + y) (fun y hy => (hmem_add r y).mpr hy)
      (fun y₁ _ y₂ _ heq => funext fun i => by have := congrFun heq i; simp only [Pi.add_apply] at this; omega)
      (fun x hx => ⟨x - u, (hmem_add r (x - u)).mp (by simpa [add_sub_cancel] using hx), by ext i; simp⟩) (fun _ _ => rfl)
  have hmain := discrete_nash_Z_zero hd w (fun y hy => hsupp (u + y) (fun h => hy ((hmem_add R y).mp h)))
  have hdir : dirichletZ d w (linfBall d 0 (R + 1)) = dirichletZ d v (linfBall d u (R + 1)) := by
    unfold dirichletZ
    have h1 : ∀ y : ZPt d, ∑ i : Fin d, (w (y + eVec d i) - w y) ^ 2 =
        ∑ i : Fin d, (v ((u + y) + eVec d i) - v (u + y)) ^ 2 := fun y =>
      sum_congr rfl (fun i _ => by simp only [w, show u + (y + eVec d i) = (u + y) + eVec d i by ext j; simp; ring])
    simp_rw [h1]; exact hshift (R + 1) (fun z => ∑ i : Fin d, (v (z + eVec d i) - v z) ^ 2)
  rwa [hshift R (fun z => (v z) ^ 2), hshift R (fun z => |v z|), hdir] at hmain

def L_small (d : ℕ) : ℕ := (2 * d + 12) * (3 + 2 * d) + 1
noncomputable def C_reg (d : ℕ) : ℝ :=
  C_nash d * ((L_small d : ℝ) ^ 2 * (d : ℝ) * ((4 * (d : ℝ) + 9) ^ d)) * ((2 * (d : ℝ) + 1) ^ (4 / (d : ℝ)))

lemma C_reg_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C_reg d := by
  unfold C_reg L_small; have h1 := C_nash_pos d; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 : (0 : ℝ) < (2 * (d : ℝ) + 1) ^ (4 / (d : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  positivity

private lemma exists_hole_neighbor {d : ℕ} {B : Finset (ZPt d)} {y : ZPt d}
    (hreg : (linfBall d y (M_star d) ∩ B).card < 2 * d) : ∃ h : ZPt d, h ∉ B ∧ l1Adj d y h := by
  let nbr : Fin d × Bool → ZPt d := fun dir => if dir.2 then y + eVec d dir.1 else y - eVec d dir.1
  have hfree : ∃ dir : Fin d × Bool, nbr dir ∉ B := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective nbr := fun d₁ d₂ heq => by
      have hi : d₁.1 = d₂.1 := by
        by_contra hne; have h1 := congrFun heq d₁.1; dsimp only [nbr] at h1
        cases h1b : d₁.2 <;> cases h2b : d₂.2 <;> simp [h1b, h2b, eVec, hne] at h1
      have hb : d₁.2 = d₂.2 := by
        have h1 := congrFun heq d₁.1; dsimp only [nbr] at h1; rw [← hi] at h1
        cases h1b : d₁.2 <;> cases h2b : d₂.2 <;> simp [h1b, h2b, eVec] at h1 ⊢ <;> omega
      exact Prod.ext hi hb
    have hsub : univ.image nbr ⊆ linfBall d y (M_star d) ∩ B := fun w hw => by
      rcases mem_image.mp hw with ⟨dir, _, rfl⟩; rw [mem_inter, mem_linfBall_iff]
      have hadj : l1Adj d y (nbr dir) := by dsimp only [nbr]; cases dir.2; exact l1Adj_sub_eVec y dir.1; exact l1Adj_add_eVec y dir.1
      have := linfDist_le_one_of_l1Adj hadj; exact ⟨by unfold M_star; omega, hall dir⟩
    have hc : Fintype.card (Fin d × Bool) ≤ (linfBall d y (M_star d) ∩ B).card := by
      rw [← card_univ, ← card_image_of_injective univ hinj]; exact card_le_card hsub
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc; omega
  rcases hfree with ⟨dir, hdir⟩
  exact ⟨nbr dir, hdir, by dsimp only [nbr]; cases dir.2; exact l1Adj_sub_eVec y dir.1; exact l1Adj_add_eVec y dir.1⟩

private lemma path_sq_diff_le {d : ℕ} {u w : ZPt d} {γ : List (ZPt d)}
    (hpath : IsL1Path d u w γ) (v : ZPt d → ℝ) (M : ℝ)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < γ.length), (v (γ[k + 1]'hk) - v (γ[k]'(Nat.lt_of_succ_lt hk))) ^ 2 ≤ M) :
    (v w - v u) ^ 2 ≤ ((γ.length - 1 : ℕ) : ℝ) ^ 2 * M := by
  rcases hpath with ⟨hhead, hlast, _⟩
  have hγpos : 0 < γ.length := List.length_pos_of_ne_nil (fun h => by rw [h] at hhead; simp at hhead)
  set m : ℕ := γ.length - 1
  have hγ0 : γ[0]'hγpos = u := by
    have hh : γ.head? = some (γ[0]'hγpos) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hγpos]
    rw [hhead] at hh; exact (Option.some.inj hh).symm
  have hγm : γ[m]'(by omega) = w := by
    have hl : γ.getLast? = some (γ[m]'(by omega)) := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [hlast] at hl; exact (Option.some.inj hl).symm
  let g : ℕ → ℝ := fun k => if hk : k + 1 < γ.length then v (γ[k + 1]'hk) - v (γ[k]'(Nat.lt_of_succ_lt hk)) else 0
  have htele : ∀ n : ℕ, (hn : n < γ.length) → ∑ k ∈ range n, g k = v (γ[n]'hn) - v (γ[0]'hγpos) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih => intro hn; rw [sum_range_succ, ih (Nat.lt_of_succ_lt hn)]; simp [g, hn]
  have hcs := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  have hsum_le : ∑ k ∈ range m, (g k) ^ 2 ≤ (m : ℝ) * M :=
    calc _ ≤ ∑ _k ∈ range m, M := sum_le_sum (fun k hk => by
            have hk' : k + 1 < γ.length := by have := mem_range.mp hk; omega
            simp only [g, hk', ↓reduceDIte]; exact hstep k hk')
      _ = (m : ℝ) * M := by simp
  rw [show v w - v u = ∑ k ∈ range m, g k by rw [htele m (by omega), hγ0, hγm]]
  calc (∑ k ∈ range m, g k) ^ 2 ≤ (m : ℝ) * ∑ k ∈ range m, (g k) ^ 2 := hcs
    _ ≤ (m : ℝ) * ((m : ℝ) * M) := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg m)
    _ = (m : ℝ) ^ 2 * M := by ring

private lemma regular_slice_l1_le {d A : ℕ} (x : ZPt d) (B : Finset (ZPt d)) (π : ZPt d → ZPt d)
    (hπ_hole : ∀ y ∈ linfBall d x (A + 3), y ∉ B → π y = y)
    (hπ_adj : ∀ y ∈ linfBall d x (A + 3), y ∈ B → l1Adj d y (π y))
    (v : ZPt d → ℝ) (hsupp : ∀ y : ZPt d, y ∉ (linfBall d x A \ B) → v y = 0) :
    ∑ y ∈ linfBall d x (A + 1), |v (π y)| ≤ (2 * (d : ℝ) + 1) * ∑ h ∈ linfBall d x A \ B, |v h| := by
  let B1 := linfBall d x (A + 1); let H := linfBall d x A \ B
  have hpre : ∀ h : ZPt d, (B1.filter (fun y => π y = h)).card ≤ 2 * d + 1 := fun h => by
    let imgs := (univ : Finset (Fin d × Bool)).image (fun dir => if dir.2 then h + eVec d dir.1 else h - eVec d dir.1)
    have hsub : B1.filter (fun y => π y = h) ⊆ insert h imgs := fun y hy => by
      have hy3 : y ∈ linfBall d x (A + 3) := linfBall_mono (show A + 1 ≤ A + 3 by omega) (mem_filter.mp hy).1
      have hπy := (mem_filter.mp hy).2
      by_cases hyB : y ∈ B
      · rcases l1Adj_iff_exists_eVec.mp (hπy ▸ hπ_adj y hy3 hyB) with ⟨i, hp | hn⟩
        · exact mem_insert_of_mem (mem_image.mpr ⟨(i, false), mem_univ _,
            by simp only [Bool.false_eq_true, ↓reduceIte]; ext j; have := congrFun hp j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega⟩)
        · exact mem_insert_of_mem (mem_image.mpr ⟨(i, true), mem_univ _, by simp [hn.symm]⟩)
      · rw [← hπy, hπ_hole y hy3 hyB]; exact mem_insert_self _ _
    have h1 := card_le_card hsub; have h2 := card_insert_le h imgs
    have h3 : imgs.card ≤ (univ : Finset (Fin d × Bool)).card := card_image_le
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h3; omega
  have hpart : ∑ h ∈ H, ∑ _y ∈ B1.filter (fun y => π y = h), |v h| = ∑ y ∈ B1, |v (π y)| := by
    have hfg := sum_fiberwise_of_maps_to (s := B1.filter (fun y => π y ∈ H)) (t := H) (g := π)
      (f := fun y => |v (π y)|) (fun _ hy => (mem_filter.mp hy).2)
    have hc : ∑ h ∈ H, ∑ _y ∈ B1.filter (fun y => π y = h), |v h| =
        ∑ h ∈ H, ∑ y ∈ (B1.filter (fun y => π y ∈ H)).filter (fun y => π y = h), |v (π y)| :=
      sum_congr rfl (fun h hh => sum_congr (by ext y; simp only [mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, b ▸ hh⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
        (fun y hy => by rw [(mem_filter.mp hy).2]))
    rw [hc, hfg]
    exact sum_subset (filter_subset _ _) (fun y hy hnot => by rw [hsupp (π y) (fun hm => hnot (mem_filter.mpr ⟨hy, hm⟩)), abs_zero])
  change ∑ y ∈ B1, |v (π y)| ≤ (2 * (d : ℝ) + 1) * ∑ h ∈ H, |v h|
  rw [← hpart, mul_sum]; refine sum_le_sum (fun h _ => ?_)
  simp only [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpre h) (abs_nonneg _)

private lemma regular_slice_dirichlet_le {d A : ℕ} (hd : 3 ≤ d) (x : ZPt d) (B : Finset (ZPt d))
    (hreg : ∀ z ∈ linfBall d x (A + 3), (linfBall d z (M_star d) ∩ B).card < 2 * d)
    (π : ZPt d → ZPt d)
    (hπ_notB : ∀ y ∈ linfBall d x (A + 3), π y ∉ B)
    (hπ_dist : ∀ y ∈ linfBall d x (A + 3), linfDist y (π y) ≤ 1)
    (v : ZPt d → ℝ) (hsupp : ∀ y : ZPt d, y ∉ (linfBall d x A \ B) → v y = 0) :
    ∑ z ∈ linfBall d x (A + 2), ∑ i : Fin d, (v (π (z + eVec d i)) - v (π z)) ^ 2 ≤
      ((L_small d : ℝ) ^ 2 * (d : ℝ) * ((4 * (d : ℝ) + 9) ^ d)) * dirichletHole d B v (linfBall d x (A + 1)) := by
  let B1 := linfBall d x (A + 1); let B2 := linfBall d x (A + 2); let B3 := linfBall d x (A + 3)
  let termW : ZPt d → ℝ := fun w => ∑ j : Fin d, if w ∉ B ∧ w + eVec d j ∉ B then (v (w + eVec d j) - v w) ^ 2 else 0
  let localE : ZPt d → ℝ := fun z => ∑ w ∈ linfBall d z (2 * d + 4) ∩ B1, termW w
  have htermW_nn : ∀ w, 0 ≤ termW w := fun _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hloc_nn : ∀ z, 0 ≤ localE z := fun _ => sum_nonneg (fun w _ => htermW_nn w)
  have hedge : ∀ z ∈ B2, ∀ i : Fin d, (v (π (z + eVec d i)) - v (π z)) ^ 2 ≤ ((L_small d : ℝ) ^ 2) * localE z := by
    intro z hz i
    have hz3 : z ∈ B3 := linfBall_mono (show A + 2 ≤ A + 3 by omega) hz
    have hzi3 : z + eVec d i ∈ B3 := by
      rw [mem_linfBall_iff] at hz ⊢
      have := linfDist_triangle x z (z + eVec d i); have := linfDist_le_one_of_l1Adj (l1Adj_add_eVec z i); omega
    have hπz3 : π z ∈ B3 := by
      rw [mem_linfBall_iff] at hz ⊢; have := linfDist_triangle x z (π z); have := hπ_dist z hz3; omega
    have hdist_π : linfDist (π z) (π (z + eVec d i)) ≤ 3 := by
      have := linfDist_triangle (π z) z (z + eVec d i); have := linfDist_triangle (π z) (z + eVec d i) (π (z + eVec d i))
      have ha : linfDist (π z) z ≤ 1 := by rw [linfDist_comm]; exact hπ_dist z hz3
      have hb := linfDist_le_one_of_l1Adj (l1Adj_add_eVec z i); have hc := hπ_dist _ hzi3; omega
    let Sloc := linfBall d (π z) (M_star d) ∩ B
    rcases local_connectivity_general (by omega) 3 Sloc (hreg (π z) hπz3) (π z) (π (z + eVec d i))
        (fun h => hπ_notB z hz3 (mem_inter.mp h).2)
        (fun h => hπ_notB _ hzi3 (mem_inter.mp h).2) hdist_π with ⟨γ, hpath, hγS, hγrad, hγlen⟩
    have hterm_le : ∀ (w : ZPt d) (j : Fin d), w ∈ linfBall d z (2 * d + 4) → w ∉ B → w + eVec d j ∉ B →
        (v (w + eVec d j) - v w) ^ 2 ≤ localE z := fun w j hwz hwB hwjB => by
      by_cases hwA : w ∈ B1
      · have h1 := single_le_sum (f := fun j' => if w ∉ B ∧ w + eVec d j' ∉ B then (v (w + eVec d j') - v w) ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ j)
        rw [show (if w ∉ B ∧ w + eVec d j ∉ B then (v (w + eVec d j) - v w) ^ 2 else 0) = (v (w + eVec d j) - v w) ^ 2 by
          simp [hwB, hwjB]] at h1
        exact le_trans h1 (single_le_sum (f := termW) (fun w' _ => htermW_nn w') (mem_inter.mpr ⟨hwz, hwA⟩))
      · have hvw : v w = 0 := hsupp w (fun hm => hwA (linfBall_mono (show A ≤ A + 1 by omega) (mem_sdiff.mp hm).1))
        have hvwj : v (w + eVec d j) = 0 := hsupp _ (fun hm => hwA (by
          rw [mem_linfBall_iff]
          have h1 := (mem_linfBall_iff x _ A).mp (mem_sdiff.mp hm).1; have := linfDist_triangle x (w + eVec d j) w
          have : linfDist (w + eVec d j) w ≤ 1 := by rw [linfDist_comm]; exact linfDist_le_one_of_l1Adj (l1Adj_add_eVec w j)
          omega))
        rw [hvw, hvwj]; simpa using hloc_nn z
    have hstep : ∀ (k : ℕ) (hk : k + 1 < γ.length), (v (γ[k + 1]'hk) - v (γ[k]'(Nat.lt_of_succ_lt hk))) ^ 2 ≤ localE z := fun k hk => by
      set a := γ[k]'(Nat.lt_of_succ_lt hk); set b := γ[k + 1]'hk
      have ha_notB : a ∉ B := fun haB => hγS a (List.getElem_mem _) (mem_inter.mpr ⟨(mem_linfBall_iff _ _ _).mpr (by have := hγrad a (List.getElem_mem _); unfold M_star; omega), haB⟩)
      have hb_notB : b ∉ B := fun hbB => hγS b (List.getElem_mem _) (mem_inter.mpr ⟨(mem_linfBall_iff _ _ _).mpr (by have := hγrad b (List.getElem_mem _); unfold M_star; omega), hbB⟩)
      have ha_z : a ∈ linfBall d z (2 * d + 4) := (mem_linfBall_iff _ _ _).mpr (by
        have := linfDist_triangle z (π z) a; have := hπ_dist z hz3; have := hγrad a (List.getElem_mem _); omega)
      have hb_z : b ∈ linfBall d z (2 * d + 4) := (mem_linfBall_iff _ _ _).mpr (by
        have := linfDist_triangle z (π z) b; have := hπ_dist z hz3; have := hγrad b (List.getElem_mem _); omega)
      rcases l1Adj_iff_exists_eVec.mp (hpath.2.2 k hk) with ⟨j, hp | hn⟩
      · change b = a + eVec d j at hp; rw [hp]; exact hterm_le a j ha_z ha_notB (hp ▸ hb_notB)
      · change a = b + eVec d j at hn; rw [show (v b - v a) ^ 2 = (v a - v b) ^ 2 by ring, hn]
        exact hterm_le b j hb_z hb_notB (hn ▸ ha_notB)
    have hm_le : ((γ.length - 1 : ℕ) : ℝ) ≤ (L_small d : ℝ) := by
      unfold L_small; exact_mod_cast (show γ.length - 1 ≤ (2 * d + 12) * (3 + 2 * d) + 1 by omega)
    exact le_trans (path_sq_diff_le hpath v (localE z) hstep)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2) (hloc_nn z))
  have hsum_loc : ∑ z ∈ B2, localE z ≤ ((4 * (d : ℝ) + 9) ^ d) * dirichletHole d B v B1 := by
    have hswap : ∑ z ∈ B2, localE z = ∑ w ∈ B1, ((B2.filter (fun z => w ∈ linfBall d z (2 * d + 4))).card : ℝ) * termW w := by
      have h1 : ∀ z ∈ B2, localE z = ∑ w ∈ B1, if w ∈ linfBall d z (2 * d + 4) then termW w else 0 := fun z _ => by
        dsimp only [localE]; rw [← sum_filter]
        exact sum_congr (by ext w; simp [mem_inter, mem_filter, and_comm]) (fun _ _ => rfl)
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl (fun _ _ => by rw [← sum_filter, sum_const, nsmul_eq_mul])
    rw [hswap]; unfold dirichletHole; rw [mul_sum]
    refine sum_le_sum (fun w _ => mul_le_mul_of_nonneg_right ?_ (htermW_nn w))
    have hc := card_le_card (fun z hz => by have hm := (mem_filter.mp hz).2; rw [mem_linfBall_iff] at hm ⊢; rwa [linfDist_comm] :
      B2.filter (fun z => w ∈ linfBall d z (2 * d + 4)) ⊆ linfBall d w (2 * d + 4))
    rw [card_linfBall] at hc
    rw [show (4 * (d : ℝ) + 9) ^ d = ((2 * (2 * d + 4) + 1) ^ d : ℝ) by congr 1; ring]; exact_mod_cast hc
  calc ∑ z ∈ B2, ∑ i : Fin d, (v (π (z + eVec d i)) - v (π z)) ^ 2
      ≤ ∑ z ∈ B2, ∑ _i : Fin d, ((L_small d : ℝ) ^ 2) * localE z := sum_le_sum (fun z hz => sum_le_sum (fun i _ => hedge z hz i))
    _ = ((L_small d : ℝ) ^ 2 * (d : ℝ)) * ∑ z ∈ B2, localE z := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; simp_rw [← mul_sum]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsum_loc (show (0 : ℝ) ≤ (L_small d : ℝ) ^ 2 * (d : ℝ) by positivity)]

theorem regular_slice_nash {d A : ℕ} (hd : 3 ≤ d) (x : ZPt d) (B : Finset (ZPt d))
    (hreg : ∀ z ∈ linfBall d x (A + 3), (linfBall d z (M_star d) ∩ B).card < 2 * d)
    (v : ZPt d → ℝ) (hsupp : ∀ y : ZPt d, y ∉ (linfBall d x A \ B) → v y = 0) :
    (∑ y ∈ linfBall d x A \ B, (v y) ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      C_reg d * dirichletHole d B v (linfBall d x (A + 1)) * (∑ y ∈ linfBall d x A \ B, |v y|) ^ (4 / (d : ℝ)) := by
  let B1 := linfBall d x (A + 1); let B2 := linfBall d x (A + 2); let B3 := linfBall d x (A + 3); let H := linfBall d x A \ B
  have hborrow : ∀ y ∈ B3, ∃ h : ZPt d, h ∉ B ∧ (y ∉ B → h = y) ∧ (y ∈ B → l1Adj d y h) := fun y hy => by
    by_cases hyB : y ∈ B
    · rcases exists_hole_neighbor (hreg y hy) with ⟨h, hhB, hadj⟩
      exact ⟨h, hhB, fun hn => absurd hyB hn, fun _ => hadj⟩
    · exact ⟨y, hyB, fun _ => rfl, fun h => absurd h hyB⟩
  classical
  let π : ZPt d → ZPt d := fun y => if hy : y ∈ B3 then (hborrow y hy).choose else y
  have hπ_notB : ∀ y ∈ B3, π y ∉ B := fun y hy => by simp only [π, hy, ↓reduceDIte]; exact (hborrow y hy).choose_spec.1
  have hπ_hole : ∀ y ∈ B3, y ∉ B → π y = y := fun y hy hyB => by simp only [π, hy, ↓reduceDIte]; exact (hborrow y hy).choose_spec.2.1 hyB
  have hπ_adj : ∀ y ∈ B3, y ∈ B → l1Adj d y (π y) := fun y hy hyB => by simp only [π, hy, ↓reduceDIte]; exact (hborrow y hy).choose_spec.2.2 hyB
  have hπ_dist : ∀ y ∈ B3, linfDist y (π y) ≤ 1 := fun y hy => by
    by_cases hyB : y ∈ B
    · exact linfDist_le_one_of_l1Adj (hπ_adj y hy hyB)
    · rw [hπ_hole y hy hyB, linfDist_self]; exact Nat.zero_le 1
  let vext : ZPt d → ℝ := fun y => if y ∈ B3 then v (π y) else 0
  have hvext_supp : ∀ y : ZPt d, y ∉ B1 → vext y = 0 := fun y hy => by
    dsimp only [vext]; split_ifs with hy3
    · apply hsupp (π y); intro hmem
      have h1 := (mem_linfBall_iff x (π y) A).mp (mem_sdiff.mp hmem).1
      have htri := linfDist_triangle x (π y) y; rw [linfDist_comm (π y) y] at htri; have := hπ_dist y hy3
      exact hy ((mem_linfBall_iff x y (A + 1)).mpr (by omega))
    · rfl
  have hl2_le : ∑ y ∈ H, (v y) ^ 2 ≤ ∑ y ∈ B1, (vext y) ^ 2 :=
    calc ∑ y ∈ H, (v y) ^ 2 = ∑ y ∈ H, (vext y) ^ 2 := sum_congr rfl (fun y hy => by
          have hy3 : y ∈ B3 := linfBall_mono (show A ≤ A + 3 by omega) (mem_sdiff.mp hy).1
          simp only [vext, hy3, ↓reduceIte, hπ_hole y hy3 (mem_sdiff.mp hy).2])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Subset.trans sdiff_subset (linfBall_mono (show A ≤ A + 1 by omega))) (fun _ _ _ => sq_nonneg _)
  have hl1_eq : ∑ y ∈ B1, |vext y| = ∑ y ∈ B1, |v (π y)| :=
    sum_congr rfl (fun y hy => by
      have hy3 : y ∈ B3 := linfBall_mono (show A + 1 ≤ A + 3 by omega) hy
      simp only [vext, hy3, ↓reduceIte])
  have hl1_le := hl1_eq.symm ▸ regular_slice_l1_le x B π hπ_hole hπ_adj v hsupp
  have hdir_eq : dirichletZ d vext B2 = ∑ z ∈ B2, ∑ i : Fin d, (v (π (z + eVec d i)) - v (π z)) ^ 2 := by
    unfold dirichletZ; refine sum_congr rfl (fun z hz => sum_congr rfl (fun i _ => ?_))
    have hz3 : z ∈ B3 := linfBall_mono (show A + 2 ≤ A + 3 by omega) hz
    have hzi3 : z + eVec d i ∈ B3 := by
      rw [mem_linfBall_iff] at hz ⊢; have := linfDist_triangle x z (z + eVec d i)
      have := linfDist_le_one_of_l1Adj (l1Adj_add_eVec z i); omega
    simp only [vext, hz3, hzi3, ↓reduceIte]
  have hdir_le := hdir_eq.symm ▸ regular_slice_dirichlet_le hd x B hreg π hπ_notB hπ_dist v hsupp
  have hnash := discrete_nash_Z (R := A + 1) (by omega : 1 ≤ d) x vext hvext_supp
  rw [show A + 1 + 1 = A + 2 by omega] at hnash
  have hl1_pow : (∑ y ∈ B1, |vext y|) ^ (4 / (d : ℝ)) ≤ ((2 * (d : ℝ) + 1) ^ (4 / (d : ℝ))) * (∑ h ∈ H, |v h|) ^ (4 / (d : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (sum_nonneg (fun _ _ => abs_nonneg _))]
    exact Real.rpow_le_rpow (sum_nonneg (fun _ _ => abs_nonneg _)) hl1_le (by positivity)
  have h1 := Real.rpow_le_rpow (sum_nonneg (fun _ _ => sq_nonneg _)) hl2_le (by positivity : (0 : ℝ) ≤ 1 + 2 / (d : ℝ))
  calc (∑ y ∈ H, (v y) ^ 2) ^ (1 + 2 / (d : ℝ))
      ≤ C_nash d * dirichletZ d vext B2 * (∑ y ∈ B1, |vext y|) ^ (4 / (d : ℝ)) := le_trans h1 hnash
    _ ≤ C_nash d * (((L_small d : ℝ) ^ 2 * (d : ℝ) * ((4 * (d : ℝ) + 9) ^ d)) * dirichletHole d B v B1) *
          (((2 * (d : ℝ) + 1) ^ (4 / (d : ℝ))) * (∑ h ∈ H, |v h|) ^ (4 / (d : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdir_le (le_of_lt (C_nash_pos d))) hl1_pow
          (Real.rpow_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) _)
          (mul_nonneg (le_of_lt (C_nash_pos d)) (mul_nonneg (by positivity) (dirichletHole_nonneg d B v _)))
    _ = C_reg d * dirichletHole d B v B1 * (∑ y ∈ H, |v y|) ^ (4 / (d : ℝ)) := by unfold C_reg; ring

theorem regular_slice_nash_of_holes {d A : ℕ} (hd : 3 ≤ d) (x : ZPt d) (H : Finset (ZPt d))
    (hreg : ∀ z ∈ linfBall d x (A + 3), (linfBall d z (M_star d) \ H).card < 2 * d)
    (v : ZPt d → ℝ) (hsupp : ∀ y : ZPt d, y ∉ (linfBall d x A ∩ H) → v y = 0) :
    (∑ y ∈ linfBall d x A ∩ H, (v y) ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      C_reg d * dirichletOnH d H v (linfBall d x (A + 1)) * (∑ y ∈ linfBall d x A ∩ H, |v y|) ^ (4 / (d : ℝ)) := by
  let B : Finset (ZPt d) := linfBall d x (A + 3 + M_star d) \ H
  have hB : ∀ w ∈ linfBall d x (A + 3 + M_star d), (w ∉ B ↔ w ∈ H) := fun w hw => by simp [B, hw]
  have hregB : ∀ z ∈ linfBall d x (A + 3), (linfBall d z (M_star d) ∩ B).card < 2 * d := fun z hz =>
    lt_of_le_of_lt (card_le_card (fun w hw => by rw [mem_inter] at hw; exact mem_sdiff.mpr ⟨hw.1, (mem_sdiff.mp hw.2).2⟩)) (hreg z hz)
  have hset : linfBall d x A \ B = linfBall d x A ∩ H := by
    ext y; by_cases hy : y ∈ linfBall d x A
    · simp [hy, hB y (linfBall_mono (show A ≤ A + 3 + M_star d by omega) hy)]
    · simp [hy]
  have hdir : dirichletHole d B v (linfBall d x (A + 1)) = dirichletOnH d H v (linfBall d x (A + 1)) := by
    unfold dirichletHole dirichletOnH
    refine sum_congr rfl (fun w hw => sum_congr rfl (fun i _ => ?_))
    have hwi : w + eVec d i ∈ linfBall d x (A + 3 + M_star d) := by
      rw [mem_linfBall_iff] at hw ⊢
      have := linfDist_triangle x w (w + eVec d i); have := linfDist_le_one_of_l1Adj (l1Adj_add_eVec w i); unfold M_star; omega
    simp [hB w (linfBall_mono (show A + 1 ≤ A + 3 + M_star d by omega) hw), hB _ hwi]
  have hmain := regular_slice_nash hd x B hregB v (by rwa [hset])
  rwa [hset, hdir] at hmain

end Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
