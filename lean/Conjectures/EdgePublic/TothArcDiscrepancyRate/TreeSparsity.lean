import Mathlib

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity

/-!
Combinatorial and analytic tools for Sections 3, 5, and 10.1:
1. Binary tree splitting of step-`R` paths into `2^j` sparse leaf roots, exact tree count
   `≤ ((3 * h0 * b^2)^d)^(2^j)`, and stretched-exponential cluster radius tail (eq (9) and (b)).
2. Discrete Nash decay lemma via convexity of `x ↦ x^(-2/d)` (Section 5).
3. Time-ordered walk counting on finite `N`-slice Bernoulli(`p`) switch networks and
   exponential ball-exit bound (Sections 5 and 10.1).
-/

abbrev ZPt (d : ℕ) : Type := Fin d → ℤ

def linfDist {d : ℕ} (u v : ZPt d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (u i - v i).natAbs)

theorem linfDist_self {d : ℕ} (u : ZPt d) : linfDist u u = 0 := by
  unfold linfDist
  simp

theorem linfDist_comm {d : ℕ} (u v : ZPt d) : linfDist u v = linfDist v u := by
  unfold linfDist
  congr 1
  funext i
  rw [← Int.natAbs_neg, neg_sub]

theorem linfDist_triangle {d : ℕ} (u v w : ZPt d) :
    linfDist u w ≤ linfDist u v + linfDist v w := by
  unfold linfDist
  rw [Finset.sup_le_iff]
  intro i _
  have h1 : (u i - w i).natAbs ≤ (u i - v i).natAbs + (v i - w i).natAbs := by
    have heq : u i - w i = (u i - v i) + (v i - w i) := by ring
    rw [heq]
    exact Int.natAbs_add_le _ _
  have h2 : (u i - v i).natAbs ≤ Finset.univ.sup (fun j => (u j - v j).natAbs) :=
    Finset.le_sup (f := fun j => (u j - v j).natAbs) (Finset.mem_univ i)
  have h3 : (v i - w i).natAbs ≤ Finset.univ.sup (fun j => (v j - w j).natAbs) :=
    Finset.le_sup (f := fun j => (v j - w j).natAbs) (Finset.mem_univ i)
  omega

theorem eq_of_linfDist_eq_zero {d : ℕ} {u v : ZPt d} (h : linfDist u v = 0) : u = v := by
  funext i
  have hi : (u i - v i).natAbs ≤ 0 := by
    rw [← h]
    exact Finset.le_sup (f := fun j => (u j - v j).natAbs) (Finset.mem_univ i)
  have h0 : u i - v i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
  exact sub_eq_zero.mp h0

def boxZ (d : ℕ) (z : ZPt d) (r : ℕ) : Finset (ZPt d) :=
  Fintype.piFinset (fun i : Fin d => Finset.Icc (z i - (r : ℤ)) (z i + (r : ℤ)))

theorem mem_boxZ_iff {d : ℕ} (z y : ZPt d) (r : ℕ) :
    y ∈ boxZ d z r ↔ linfDist z y ≤ r := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc, linfDist, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    have hi := h i
    omega

theorem card_boxZ {d : ℕ} (z : ZPt d) (r : ℕ) :
    (boxZ d z r).card = (2 * r + 1) ^ d := by
  unfold boxZ
  rw [Fintype.card_piFinset]
  have hIcc : ∀ i : Fin d, (Finset.Icc (z i - (r : ℤ)) (z i + (r : ℤ))).card = 2 * r + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp [hIcc]

/-! ### Part 1: Binary tree splitting, sparsity, exact counting, and cluster tail -/

def IsSparse {d : ℕ} (M0 α : ℝ) (S : Finset (ZPt d)) : Prop :=
  ∀ (x : ZPt d) (u : ℕ),
    ((S.filter (fun y => linfDist x y ≤ u)).card : ℝ) ≤ M0 * (1 + (u : ℝ)) ^ α

def IsStepPath {d : ℕ} (R : ℕ) : List (ZPt d) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => linfDist u v ≤ R ∧ IsStepPath R (v :: rest)

theorem isStepPath_tail {d : ℕ} {R : ℕ} {u v : ZPt d} {rest : List (ZPt d)}
    (h : IsStepPath R (u :: v :: rest)) : IsStepPath R (v :: rest) := h.2

inductive SplitTree (d : ℕ) : ℕ → Type
  | leaf (x : ZPt d) : SplitTree d 0
  | node {k : ℕ} (L R : SplitTree d k) : SplitTree d (k + 1)
  deriving DecidableEq

def SplitTree.root {d : ℕ} : ∀ {k : ℕ}, SplitTree d k → ZPt d
  | _, .leaf x => x
  | _, .node L _ => L.root

def SplitTree.leaves {d : ℕ} : ∀ {k : ℕ}, SplitTree d k → Finset (ZPt d)
  | _, .leaf x => {x}
  | _, .node L R => L.leaves ∪ R.leaves

def SplitTree.Valid {d : ℕ} (h0 b : ℕ) : ∀ {k : ℕ}, SplitTree d k → Prop
  | _, .leaf _ => True
  | k + 1, .node L R =>
      L.Valid h0 b ∧ R.Valid h0 b ∧
      linfDist L.root R.root ≤ h0 * b ^ (k + 1) ∧
      ∀ u ∈ L.leaves, ∀ v ∈ R.leaves, h0 * b ^ (k + 1) / 4 ≤ linfDist u v

theorem SplitTree.root_mem_leaves {d : ℕ} : ∀ {k : ℕ} (T : SplitTree d k), T.root ∈ T.leaves
  | _, .leaf x => Finset.mem_singleton_self x
  | _, .node L _ => Finset.mem_union_left _ (root_mem_leaves L)

theorem SplitTree.leaves_card_eq {d : ℕ} {h0 b : ℕ} (hh0 : 4 ≤ h0) (hb : 1 ≤ b) :
    ∀ {k : ℕ} (T : SplitTree d k), T.Valid h0 b → T.leaves.card = 2 ^ k
  | 0, .leaf _, _ => by simp [SplitTree.leaves]
  | k + 1, .node L R, hV => by
    have hdisj : Disjoint L.leaves R.leaves := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      have hsep := hV.2.2.2 x hxL x hxR
      rw [linfDist_self] at hsep
      have hpow : 1 ≤ b ^ (k + 1) := Nat.one_le_pow _ _ hb
      have hge : 1 ≤ h0 * b ^ (k + 1) / 4 := by
        have : 4 ≤ h0 * b ^ (k + 1) := by nlinarith
        omega
      omega
    simp only [SplitTree.leaves]
    rw [Finset.card_union_of_disjoint hdisj,
      leaves_card_eq hh0 hb L hV.1, leaves_card_eq hh0 hb R hV.2.1]
    ring

theorem SplitTree.leaves_ball_le {d : ℕ} {h0 b : ℕ} (hh0 : 16 ≤ h0) (hb : 1 ≤ b) :
    ∀ {k : ℕ} (T : SplitTree d k), T.Valid h0 b →
      ∀ (m : ℕ), m ≤ k → ∀ (x : ZPt d) (u : ℕ),
        u < h0 * b ^ (m + 1) / 8 →
        (T.leaves.filter (fun y => linfDist x y ≤ u)).card ≤ 2 ^ m
  | 0, .leaf y, _, m, hm, x, u, _ => by
    have hm0 : m = 0 := by omega
    subst hm0
    calc (({y} : Finset (ZPt d)).filter (fun w => linfDist x w ≤ u)).card
        ≤ ({y} : Finset (ZPt d)).card := Finset.card_filter_le _ _
      _ = 1 := Finset.card_singleton y
  | k + 1, .node L R, hV, m, hm, x, u, hu => by
    by_cases hmk : m = k + 1
    · subst hmk
      calc ((L.leaves ∪ R.leaves).filter (fun w => linfDist x w ≤ u)).card
          ≤ (L.leaves ∪ R.leaves).card := Finset.card_filter_le _ _
        _ = 2 ^ (k + 1) := leaves_card_eq (by omega) hb (.node L R) hV
    · have hle : m ≤ k := by omega
      have hbm : b ^ (m + 1) ≤ b ^ (k + 1) := Nat.pow_le_pow_right hb (by omega)
      have hu' : 2 * u < h0 * b ^ (k + 1) / 4 := by
        have h1 : h0 * b ^ (m + 1) ≤ h0 * b ^ (k + 1) := Nat.mul_le_mul_left h0 hbm
        omega
      have hnotboth : ¬ ((∃ a ∈ L.leaves, linfDist x a ≤ u) ∧ (∃ c ∈ R.leaves, linfDist x c ≤ u)) := by
        rintro ⟨⟨a, haL, hxa⟩, ⟨c, hcR, hxc⟩⟩
        have hsep := hV.2.2.2 a haL c hcR
        have htri : linfDist a c ≤ linfDist a x + linfDist x c := linfDist_triangle a x c
        rw [linfDist_comm a x] at htri
        omega
      have hsplit : (L.leaves ∪ R.leaves).filter (fun w => linfDist x w ≤ u) =
          L.leaves.filter (fun w => linfDist x w ≤ u) ∪
            R.leaves.filter (fun w => linfDist x w ≤ u) := Finset.filter_union _ _ _
      simp only [SplitTree.leaves]
      rw [hsplit]
      by_cases hL : ∃ a ∈ L.leaves, linfDist x a ≤ u
      · have hR_empty : R.leaves.filter (fun w => linfDist x w ≤ u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c hc hxc
          exact hnotboth ⟨hL, c, hc, hxc⟩
        rw [hR_empty, Finset.union_empty]
        exact leaves_ball_le hh0 hb L hV.1 m hle x u hu
      · have hL_empty : L.leaves.filter (fun w => linfDist x w ≤ u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha hxa
          exact hL ⟨a, ha, hxa⟩
        rw [hL_empty, Finset.empty_union]
        exact leaves_ball_le hh0 hb R hV.2.1 m hle x u hu

theorem SplitTree.leaves_sparse {d : ℕ} {h0 b : ℕ} {α : ℝ}
    (hh0 : 16 ≤ h0) (hb : 2 ≤ b) (hα0 : 0 < α) (hbα : (2 : ℝ) ≤ (b : ℝ) ^ α)
    {k : ℕ} (T : SplitTree d k) (hV : T.Valid h0 b) :
    IsSparse (max 1 ((16 / (h0 : ℝ)) ^ α)) α T.leaves := by
  intro x u
  have hb1 : 1 ≤ b := by omega
  have hM1 : (1 : ℝ) ≤ max 1 ((16 / (h0 : ℝ)) ^ α) := le_max_left _ _
  have hM2 : (16 / (h0 : ℝ)) ^ α ≤ max 1 ((16 / (h0 : ℝ)) ^ α) := le_max_right _ _
  have h1u : (1 : ℝ) ≤ (1 + (u : ℝ)) ^ α := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) u]) (le_of_lt hα0)
  by_cases hu0 : u < h0 * b / 8
  · have hcard : (T.leaves.filter (fun y => linfDist x y ≤ u)).card ≤ 2 ^ 0 :=
      leaves_ball_le hh0 hb1 T hV 0 (Nat.zero_le k) x u (by simpa using hu0)
    have hle1 : ((T.leaves.filter (fun y => linfDist x y ≤ u)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    calc ((T.leaves.filter (fun y => linfDist x y ≤ u)).card : ℝ)
        ≤ 1 := hle1
      _ ≤ 1 * (1 + (u : ℝ)) ^ α := by linarith
      _ ≤ max 1 ((16 / (h0 : ℝ)) ^ α) * (1 + (u : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_right hM1 (by positivity)
  · by_cases huk : u < h0 * b ^ (k + 1) / 8
    · -- Find smallest m ≤ k with u < h0 * b ^ (m + 1) / 8
      have hex : ∃ m : ℕ, m ≤ k ∧ u < h0 * b ^ (m + 1) / 8 := ⟨k, le_rfl, huk⟩
      classical
      let m := Nat.find hex
      have hm_spec : m ≤ k ∧ u < h0 * b ^ (m + 1) / 8 := Nat.find_spec hex
      have hcard : (T.leaves.filter (fun y => linfDist x y ≤ u)).card ≤ 2 ^ m :=
        leaves_ball_le hh0 hb1 T hV m hm_spec.1 x u hm_spec.2
      by_cases hm0 : m = 0
      · rw [hm0] at hcard
        have hle1 : ((T.leaves.filter (fun y => linfDist x y ≤ u)).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        calc ((T.leaves.filter (fun y => linfDist x y ≤ u)).card : ℝ)
            ≤ 1 * (1 + (u : ℝ)) ^ α := by linarith
          _ ≤ max 1 ((16 / (h0 : ℝ)) ^ α) * (1 + (u : ℝ)) ^ α :=
              mul_le_mul_of_nonneg_right hM1 (by positivity)
      · have hm_ge : h0 * b ^ m / 8 ≤ u := by
          have hnot := Nat.find_min hex (show m - 1 < m by omega)
          have hle_k : m - 1 ≤ k := by omega
          have hsub : m - 1 + 1 = m := by omega
          rw [hsub] at hnot
          have : ¬ (u < h0 * b ^ m / 8) := fun h => hnot ⟨hle_k, h⟩
          omega
        have hpow_le : (b : ℝ) ^ m ≤ (16 / (h0 : ℝ)) * (1 + (u : ℝ)) := by
          have hh0pos : (0 : ℝ) < h0 := by exact_mod_cast (show 0 < h0 by omega)
          have hbm_nat : h0 * b ^ m ≤ 8 * (u + 1) := by omega
          have hbm_real : (h0 : ℝ) * (b : ℝ) ^ m ≤ 8 * ((u : ℝ) + 1) := by exact_mod_cast hbm_nat
          rw [div_mul_eq_mul_div, le_div_iff₀ hh0pos]
          linarith
        have h2m : ((2 : ℝ) ^ m) ≤ ((b : ℝ) ^ m) ^ α := by
          rw [← Real.rpow_natCast (b : ℝ), ← Real.rpow_mul (Nat.cast_nonneg b), mul_comm,
            Real.rpow_mul (Nat.cast_nonneg b), Real.rpow_natCast]
          exact pow_le_pow_left₀ (by norm_num) hbα m
        calc ((T.leaves.filter (fun y => linfDist x y ≤ u)).card : ℝ)
            ≤ (2 : ℝ) ^ m := by exact_mod_cast hcard
          _ ≤ ((b : ℝ) ^ m) ^ α := h2m
          _ ≤ ((16 / (h0 : ℝ)) * (1 + (u : ℝ))) ^ α :=
              Real.rpow_le_rpow (by positivity) hpow_le (le_of_lt hα0)
          _ = (16 / (h0 : ℝ)) ^ α * (1 + (u : ℝ)) ^ α :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ max 1 ((16 / (h0 : ℝ)) ^ α) * (1 + (u : ℝ)) ^ α :=
              mul_le_mul_of_nonneg_right hM2 (by positivity)
    · -- u ≥ h0 * b ^ (k + 1) / 8 ≥ h0 * b ^ k / 8
      have hcard : (T.leaves.filter (fun y => linfDist x y ≤ u)).card ≤ 2 ^ k := by
        calc (T.leaves.filter (fun y => linfDist x y ≤ u)).card
            ≤ T.leaves.card := Finset.card_filter_le _ _
          _ = 2 ^ k := leaves_card_eq (by omega) hb1 T hV
      have hbk_le : h0 * b ^ k ≤ h0 * b ^ (k + 1) :=
        Nat.mul_le_mul_left h0 (Nat.pow_le_pow_right hb1 (Nat.le_succ k))
      have hpow_le : (b : ℝ) ^ k ≤ (16 / (h0 : ℝ)) * (1 + (u : ℝ)) := by
        have hh0pos : (0 : ℝ) < h0 := by exact_mod_cast (show 0 < h0 by omega)
        have hbk_nat : h0 * b ^ k ≤ 8 * (u + 1) := by omega
        have hbk_real : (h0 : ℝ) * (b : ℝ) ^ k ≤ 8 * ((u : ℝ) + 1) := by exact_mod_cast hbk_nat
        rw [div_mul_eq_mul_div, le_div_iff₀ hh0pos]
        linarith
      have h2k : ((2 : ℝ) ^ k) ≤ ((b : ℝ) ^ k) ^ α := by
        rw [← Real.rpow_natCast (b : ℝ), ← Real.rpow_mul (Nat.cast_nonneg b), mul_comm,
          Real.rpow_mul (Nat.cast_nonneg b), Real.rpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) hbα k
      calc ((T.leaves.filter (fun y => linfDist x y ≤ u)).card : ℝ)
          ≤ (2 : ℝ) ^ k := by exact_mod_cast hcard
        _ ≤ ((b : ℝ) ^ k) ^ α := h2k
        _ ≤ ((16 / (h0 : ℝ)) * (1 + (u : ℝ))) ^ α :=
            Real.rpow_le_rpow (by positivity) hpow_le (le_of_lt hα0)
        _ = (16 / (h0 : ℝ)) ^ α * (1 + (u : ℝ)) ^ α :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ max 1 ((16 / (h0 : ℝ)) ^ α) * (1 + (u : ℝ)) ^ α :=
            mul_le_mul_of_nonneg_right hM2 (by positivity)

/-! ### Path splitting into a valid binary tree -/

private theorem split_stepPath_at_radius {d : ℕ} {R : ℕ} {z : ZPt d} {r : ℕ}
    (γ : List (ZPt d)) (hpath : IsStepPath R γ) (hhead : γ.head? = some z)
    (hreach : ∃ w ∈ γ, r ≤ linfDist z w) :
    ∃ (γ₁ γ₂ : List (ZPt d)) (y : ZPt d),
      IsStepPath R γ₁ ∧ γ₁.head? = some z ∧ (∀ u ∈ γ₁, u ∈ γ) ∧
      (∀ u ∈ γ₁, linfDist z u ≤ r + R) ∧ (∃ w ∈ γ₁, r ≤ linfDist z w) ∧
      IsStepPath R γ₂ ∧ γ₂.head? = some y ∧ (∀ u ∈ γ₂, u ∈ γ) ∧
      r ≤ linfDist z y ∧ linfDist z y ≤ r + R ∧
      (∀ w ∈ γ, r ≤ linfDist z w → (∃ u ∈ γ₁, u = w) ∨ w ∈ γ₂) ∧
      (∃ w ∈ γ₂, ∀ u ∈ γ, linfDist z u ≤ linfDist z w) := by
  -- Find first index where linfDist z (γ[i]) ≥ r
  induction γ generalizing z with
  | nil => simp [IsStepPath] at hpath
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    by_cases hr0 : r = 0
    · subst hr0
      -- Take γ₁ = [a], γ₂ = a :: rest, y = a
      have hexmax : ∃ w ∈ (a :: rest), ∀ u ∈ (a :: rest), linfDist a u ≤ linfDist a w := by
        have hne : (a :: rest).toFinset.Nonempty := ⟨a, by simp⟩
        obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image _ (fun u => linfDist a u) hne
        exact ⟨w, List.mem_toFinset.mp hw, fun u hu => hmax u (List.mem_toFinset.mpr hu)⟩
      refine ⟨[a], a :: rest, a, trivial, rfl, fun u hu => by simp at hu; subst hu; simp,
        fun u hu => by simp at hu; subst hu; simp [linfDist_self],
        ⟨a, by simp, by simp [linfDist_self]⟩, hpath, rfl, fun u hu => hu,
        Nat.zero_le _, by simp [linfDist_self], fun w hw _ => Or.inr hw, hexmax⟩
    · -- r > 0, so a does not reach r; rest must be nonempty
      cases rest with
      | nil =>
        rcases hreach with ⟨w, hw, hwr⟩
        simp only [List.mem_singleton] at hw
        subst hw
        rw [linfDist_self] at hwr
        omega
      | cons b rest' =>
        have hstep : linfDist a b ≤ R := hpath.1
        have hpath' : IsStepPath R (b :: rest') := hpath.2
        -- Check whether the first point reaching r is b itself or later in b :: rest'
        -- Work by induction on length of (a :: b :: rest') keeping anchor z fixed
        clear ih
        -- Direct index-based construction on the full list L := a :: b :: rest'
        let L : List (ZPt d) := a :: b :: rest'
        have hL_path : IsStepPath R L := hpath
        have hL_ne : L ≠ [] := List.cons_ne_nil _ _
        have hex_idx : ∃ i : ℕ, ∃ hi : i < L.length, r ≤ linfDist a (L[i]'hi) := by
          rcases hreach with ⟨w, hw, hwr⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          exact ⟨i, hi, hwr⟩
        classical
        let i₀ := Nat.find hex_idx
        have hi₀_spec : ∃ hi : i₀ < L.length, r ≤ linfDist a (L[i₀]'hi) := Nat.find_spec hex_idx
        obtain ⟨hi₀_lt, hi₀_ge⟩ := hi₀_spec
        have hi₀_pos : 0 < i₀ := by
          by_contra h0
          have hi0 : i₀ = 0 := by omega
          have h0eq : L[i₀]'hi₀_lt = a := by
            have : L[0]'(by simp [L]) = a := rfl
            simpa [hi0] using this
          rw [h0eq, linfDist_self] at hi₀_ge
          omega
        have hi₀_prev : linfDist a (L[i₀ - 1]'(by omega)) < r := by
          by_contra hge
          push Not at hge
          exact Nat.find_min hex_idx (show i₀ - 1 < i₀ by omega) ⟨by omega, hge⟩
        have hstep_list : ∀ (M : List (ZPt d)), IsStepPath R M →
            ∀ (j : ℕ) (hj : j + 1 < M.length),
              linfDist (M[j]'(by omega)) (M[j + 1]'hj) ≤ R := by
          intro M hM
          induction M with
          | nil => intro j hj; simp at hj
          | cons x xs ihM =>
            cases xs with
            | nil => intro j hj; simp at hj
            | cons y ys =>
              intro j hj
              cases j with
              | zero => exact hM.1
              | succ j' => exact ihM hM.2 j' (by simpa using hj)
        have hprev_step : linfDist (L[i₀ - 1]'(by omega)) (L[i₀]'hi₀_lt) ≤ R := by
          have h := hstep_list L hL_path (i₀ - 1) (by omega)
          have heq : i₀ - 1 + 1 = i₀ := by omega
          simpa [heq] using h
        let y : ZPt d := L[i₀]'hi₀_lt
        have hy_le : linfDist a y ≤ r + R := by
          have htri := linfDist_triangle a (L[i₀ - 1]'(by omega)) y
          dsimp only [y] at htri ⊢
          omega
        let γ₁ : List (ZPt d) := L.take (i₀ + 1)
        let γ₂ : List (ZPt d) := L.drop i₀
        have hpath_take : ∀ (M : List (ZPt d)) (n : ℕ), IsStepPath R M → 0 < n → IsStepPath R (M.take n) := by
          intro M n hM hn
          induction M generalizing n with
          | nil => simp [IsStepPath] at hM
          | cons x xs ihM =>
            cases n with
            | zero => omega
            | succ n' =>
              cases n' with
              | zero => simp [IsStepPath]
              | succ n'' =>
                cases xs with
                | nil => simp [IsStepPath]
                | cons u us =>
                  simp only [List.take_succ_cons]
                  exact ⟨hM.1, ihM (n'' + 1) hM.2 (by omega)⟩
        have hpath_drop : ∀ (M : List (ZPt d)) (n : ℕ), IsStepPath R M → n < M.length → IsStepPath R (M.drop n) := by
          intro M n hM hn
          induction M generalizing n with
          | nil => simp at hn
          | cons x xs ihM =>
            cases n with
            | zero => simpa using hM
            | succ n' =>
              cases xs with
              | nil => simp at hn
              | cons u us =>
                simp only [List.drop_succ_cons]
                exact ihM n' hM.2 (by simpa using hn)
        have hγ₁_head : γ₁.head? = some a := by
          simp [γ₁, L]
        have hγ₂_head : γ₂.head? = some y := by
          rw [List.head?_drop, List.getElem?_eq_getElem hi₀_lt]
        have hγ₁_bound : ∀ u ∈ γ₁, linfDist a u ≤ r + R := by
          intro u hu
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          have hj_len : j < i₀ + 1 := by
            have : γ₁.length = min (i₀ + 1) L.length := List.length_take
            omega
          have hj_L : j < L.length := by omega
          rw [List.getElem_take]
          by_cases hjeq : j = i₀
          · subst hjeq; exact hy_le
          · have hlt : j < i₀ := by omega
            have hnot := Nat.find_min hex_idx hlt
            have : ¬ (r ≤ linfDist a (L[j]'hj_L)) := fun h => hnot ⟨hj_L, h⟩
            omega
        have hy_mem_γ₁ : y ∈ γ₁ := by
          rw [List.mem_iff_getElem]
          refine ⟨i₀, ?_, ?_⟩
          · rw [List.length_take]; omega
          · rw [List.getElem_take]
        have hexmax : ∃ w ∈ γ₂, ∀ u ∈ L, linfDist a u ≤ linfDist a w := by
          have hne : L.toFinset.Nonempty := ⟨a, by simp [L]⟩
          obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image _ (fun u => linfDist a u) hne
          have hwL : w ∈ L := List.mem_toFinset.mp hw
          have hwr : r ≤ linfDist a w := le_trans hi₀_ge (hmax y (List.mem_toFinset.mpr (List.getElem_mem hi₀_lt)))
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwL
          have hj_ge : i₀ ≤ j := by
            by_contra hlt
            exact Nat.find_min hex_idx (by omega) ⟨hj, hwr⟩
          refine ⟨L[j]'hj, ?_, fun u hu => hmax u (List.mem_toFinset.mpr hu)⟩
          rw [List.mem_iff_getElem]
          refine ⟨j - i₀, ?_, ?_⟩
          · rw [List.length_drop]; omega
          · rw [List.getElem_drop]
            congr 1; omega
        refine ⟨γ₁, γ₂, y,
          hpath_take L (i₀ + 1) hL_path (by omega), hγ₁_head,
          fun u hu => List.mem_of_mem_take hu,
          hγ₁_bound, ⟨y, hy_mem_γ₁, hi₀_ge⟩,
          hpath_drop L i₀ hL_path hi₀_lt, hγ₂_head,
          fun u hu => List.mem_of_mem_drop hu,
          hi₀_ge, hy_le, ?_, hexmax⟩
        intro w hw hwr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        have hjL : j < L.length := hj
        have hj_ge : i₀ ≤ j := by
          by_contra hlt
          exact Nat.find_min hex_idx (by omega) ⟨hjL, hwr⟩
        right
        rw [List.mem_iff_getElem]
        refine ⟨j - i₀, ?_, ?_⟩
        · rw [List.length_drop]; omega
        · rw [List.getElem_drop]; congr 1; omega

theorem exists_valid_tree_of_stepPath {d : ℕ} {R h0 b : ℕ}
    (hh0 : 16 * R ≤ h0) (hh0' : 16 ≤ h0) (hb : 101 ≤ b) :
    ∀ (j : ℕ) (z : ZPt d) (γ : List (ZPt d)),
      IsStepPath R γ → γ.head? = some z →
      (∃ w ∈ γ, h0 * b ^ j ≤ linfDist z w) →
      ∃ T : SplitTree d j,
        T.Valid h0 b ∧ T.root = z ∧
        (∀ u ∈ T.leaves, u ∈ γ ∧ linfDist z u ≤ h0 * b ^ j + R) := by
  intro j
  induction j with
  | zero =>
    intro z γ hpath hhead _
    have hzmem : z ∈ γ := by
      cases γ with
      | nil => simp at hhead
      | cons a rest => simp at hhead; subst hhead; simp
    refine ⟨SplitTree.leaf z, trivial, rfl, ?_⟩
    intro u hu
    simp only [SplitTree.leaves, Finset.mem_singleton] at hu
    subst hu
    exact ⟨hzmem, by simp [linfDist_self]⟩
  | succ k ih =>
    intro z γ hpath hhead hreach
    set H := h0 * b ^ (k + 1) with hH_def
    set hprev := h0 * b ^ k with hprev_def
    have hHb : H = hprev * b := by
      simp only [hH_def, hprev_def, pow_succ]
      ring
    have hH_big : 100 * hprev ≤ H := by nlinarith
    have hR_small : 16 * R ≤ hprev := by
      have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
      nlinarith
    -- First split γ at radius H / 2 to find midpoint y and suffix γ₂
    obtain ⟨_, γ₂, y, _, _, _, _, _, hpath₂, hhead₂, hsub₂, hzy_ge, hzy_le, _, ⟨wmax, hwmax_mem, hwmax⟩⟩ :=
      split_stepPath_at_radius (r := H / 2) γ hpath hhead (by
        rcases hreach with ⟨w, hw, hwr⟩
        exact ⟨w, hw, by omega⟩)
    -- Subpath 1: split γ at radius hprev to get γ₁ bounded within hprev + R of z
    obtain ⟨γ₁, _, _, hpath₁, hhead₁, hsub₁, hbound₁, hreach₁, _, _, _, _, _, _, _⟩ :=
      split_stepPath_at_radius (r := hprev) γ hpath hhead (by
        rcases hreach with ⟨w, hw, hwr⟩
        exact ⟨w, hw, by omega⟩)
    -- Verify γ₂ reaches distance ≥ hprev from y (via wmax)
    have hreach₂ : ∃ w ∈ γ₂, hprev ≤ linfDist y w := by
      rcases hreach with ⟨w0, hw0, hw0r⟩
      have hzm : H ≤ linfDist z wmax := le_trans hw0r (hwmax w0 hw0)
      have htri := linfDist_triangle z y wmax
      refine ⟨wmax, hwmax_mem, ?_⟩
      omega
    -- Split γ₂ at radius hprev from y to get γ₂' bounded within hprev + R of y
    obtain ⟨γ₂', _, _, hpath₂', hhead₂', hsub₂', hbound₂', hreach₂', _, _, _, _, _, _, _⟩ :=
      split_stepPath_at_radius (r := hprev) γ₂ hpath₂ hhead₂ hreach₂
    -- Apply induction hypothesis to γ₁ (root z) and γ₂' (root y)
    obtain ⟨TL, hVL, hrootL, hleavesL⟩ := ih z γ₁ hpath₁ hhead₁ hreach₁
    obtain ⟨TR, hVR, hrootR, hleavesR⟩ := ih y γ₂' hpath₂' hhead₂' hreach₂'
    refine ⟨SplitTree.node TL TR, ?_, ?_, ?_⟩
    · refine ⟨hVL, hVR, ?_, ?_⟩
      · rw [hrootL, hrootR]
        omega
      · intro u huL v hvR
        have hu := (hleavesL u huL).2
        have hv := (hleavesR v hvR).2
        have htri1 := linfDist_triangle z u y
        have htri2 := linfDist_triangle u v y
        rw [linfDist_comm v y] at htri2
        omega
    · simpa [SplitTree.root] using hrootL
    · intro u hu
      simp only [SplitTree.leaves, Finset.mem_union] at hu
      rcases hu with huL | huR
      · obtain ⟨huγ₁, hudist⟩ := hleavesL u huL
        exact ⟨hsub₁ u huγ₁, by omega⟩
      · obtain ⟨huγ₂', hudist⟩ := hleavesR u huR
        have htri := linfDist_triangle z y u
        exact ⟨hsub₂ u (hsub₂' u huγ₂'), by omega⟩

/-! ### Exact counting of valid binary trees -/

def validTrees (d h0 b : ℕ) : (k : ℕ) → ZPt d → Finset (SplitTree d k)
  | 0, z => {SplitTree.leaf z}
  | k + 1, z =>
      (validTrees d h0 b k z).biUnion (fun L =>
        (boxZ d z (h0 * b ^ (k + 1))).biUnion (fun y =>
          (validTrees d h0 b k y).image (fun R => SplitTree.node L R)))

theorem mem_validTrees_of_valid {d h0 b : ℕ} :
    ∀ {k : ℕ} (T : SplitTree d k), T.Valid h0 b → T ∈ validTrees d h0 b k T.root
  | 0, .leaf x, _ => by simp [validTrees, SplitTree.root]
  | k + 1, .node L R, hV => by
    simp only [validTrees, SplitTree.root, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨L, mem_validTrees_of_valid L hV.1, R.root, (mem_boxZ_iff L.root R.root _).mpr hV.2.2.1,
      R, mem_validTrees_of_valid R hV.2.1, rfl⟩

private theorem card_validTrees_exact (d h0 b : ℕ) (hh0 : 1 ≤ h0) (hb : 1 ≤ b) :
    ∀ (k : ℕ) (z : ZPt d),
      (validTrees d h0 b k z).card ≤
        (3 * h0) ^ (d * (2 ^ k - 1)) * (b ^ d) ^ (2 ^ (k + 1) - k - 2) := by
  intro k
  induction k with
  | zero =>
    intro z
    simp [validTrees]
  | succ k ih =>
    intro z
    have hstep : (validTrees d h0 b (k + 1) z).card ≤
        (2 * (h0 * b ^ (k + 1)) + 1) ^ d *
          ((3 * h0) ^ (d * (2 ^ k - 1)) * (b ^ d) ^ (2 ^ (k + 1) - k - 2)) ^ 2 := by
      unfold validTrees
      set B := (3 * h0) ^ (d * (2 ^ k - 1)) * (b ^ d) ^ (2 ^ (k + 1) - k - 2)
      calc ((validTrees d h0 b k z).biUnion (fun L =>
              (boxZ d z (h0 * b ^ (k + 1))).biUnion (fun y =>
                (validTrees d h0 b k y).image (fun R => SplitTree.node L R)))).card
          ≤ ∑ L ∈ validTrees d h0 b k z,
              ((boxZ d z (h0 * b ^ (k + 1))).biUnion (fun y =>
                (validTrees d h0 b k y).image (fun R => SplitTree.node L R))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _L ∈ validTrees d h0 b k z,
              ((2 * (h0 * b ^ (k + 1)) + 1) ^ d * B) := by
            apply Finset.sum_le_sum
            intro L _
            calc ((boxZ d z (h0 * b ^ (k + 1))).biUnion (fun y =>
                    (validTrees d h0 b k y).image (fun R => SplitTree.node L R))).card
                ≤ ∑ y ∈ boxZ d z (h0 * b ^ (k + 1)),
                    ((validTrees d h0 b k y).image (fun R => SplitTree.node L R)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _y ∈ boxZ d z (h0 * b ^ (k + 1)), B := by
                  apply Finset.sum_le_sum
                  intro y _
                  exact (Finset.card_image_le).trans (ih y)
              _ = (2 * (h0 * b ^ (k + 1)) + 1) ^ d * B := by
                  rw [Finset.sum_const, card_boxZ, smul_eq_mul]
        _ = (validTrees d h0 b k z).card * ((2 * (h0 * b ^ (k + 1)) + 1) ^ d * B) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B * ((2 * (h0 * b ^ (k + 1)) + 1) ^ d * B) :=
            Nat.mul_le_mul_right _ (ih z)
        _ = (2 * (h0 * b ^ (k + 1)) + 1) ^ d * B ^ 2 := by ring
    have hbox_le : 2 * (h0 * b ^ (k + 1)) + 1 ≤ 3 * h0 * b ^ (k + 1) := by
      have h1 : 1 ≤ h0 * b ^ (k + 1) := Nat.mul_pos hh0 (Nat.pow_pos hb)
      nlinarith
    have hpow_le : (2 * (h0 * b ^ (k + 1)) + 1) ^ d ≤ (3 * h0) ^ d * (b ^ d) ^ (k + 1) := by
      calc (2 * (h0 * b ^ (k + 1)) + 1) ^ d
          ≤ (3 * h0 * b ^ (k + 1)) ^ d := Nat.pow_le_pow_left hbox_le d
        _ = (3 * h0) ^ d * (b ^ (k + 1)) ^ d := mul_pow _ _ d
        _ = (3 * h0) ^ d * (b ^ d) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, mul_comm (k + 1) d]
    have h1_le_2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hk_le : k + 2 ≤ 2 ^ (k + 1) := by
      have aux : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1) := by
        intro m
        induction m with
        | zero => decide
        | succ m ihm =>
          have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
          omega
      exact aux k
    have hexp1 : d + 2 * (d * (2 ^ k - 1)) = d * (2 ^ (k + 1) - 1) := by
      zify [h1_le_2k, show 1 ≤ 2 ^ (k + 1) from Nat.one_le_pow _ 2 (by omega)]
      ring
    have hexp2 : (k + 1) + 2 * (2 ^ (k + 1) - k - 2) = 2 ^ (k + 2) - (k + 1) - 2 := by
      have hk2 : k + 3 ≤ 2 ^ (k + 2) := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      have h1' : k + 2 ≤ 2 ^ (k + 1) := hk_le
      have hsub1 : 2 ^ (k + 1) - k - 2 = 2 ^ (k + 1) - (k + 2) := Nat.sub_sub _ _ _
      have hsub2 : 2 ^ (k + 2) - (k + 1) - 2 = 2 ^ (k + 2) - (k + 3) := by
        rw [Nat.sub_sub]
      rw [hsub1, hsub2]
      zify [h1', hk2]
      have : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
      linarith
    calc (validTrees d h0 b (k + 1) z).card
        ≤ (2 * (h0 * b ^ (k + 1)) + 1) ^ d *
            ((3 * h0) ^ (d * (2 ^ k - 1)) * (b ^ d) ^ (2 ^ (k + 1) - k - 2)) ^ 2 := hstep
      _ ≤ ((3 * h0) ^ d * (b ^ d) ^ (k + 1)) *
            ((3 * h0) ^ (d * (2 ^ k - 1)) * (b ^ d) ^ (2 ^ (k + 1) - k - 2)) ^ 2 :=
          Nat.mul_le_mul_right _ hpow_le
      _ = ((3 * h0) ^ d * ((3 * h0) ^ (d * (2 ^ k - 1))) ^ 2) *
            ((b ^ d) ^ (k + 1) * ((b ^ d) ^ (2 ^ (k + 1) - k - 2)) ^ 2) := by ring
      _ = (3 * h0) ^ (d + 2 * (d * (2 ^ k - 1))) *
            (b ^ d) ^ ((k + 1) + 2 * (2 ^ (k + 1) - k - 2)) := by
          congr 1
          · rw [← pow_mul (3 * h0), ← pow_add (3 * h0), mul_comm (d * (2 ^ k - 1)) 2]
          · rw [← pow_mul (b ^ d), ← pow_add (b ^ d), mul_comm (2 ^ (k + 1) - k - 2) 2]
      _ = (3 * h0) ^ (d * (2 ^ (k + 1) - 1)) * (b ^ d) ^ (2 ^ (k + 2) - (k + 1) - 2) := by
          rw [hexp1, hexp2]

def treeCountBase (d h0 b : ℕ) : ℝ := ((3 * h0 * b ^ 2 : ℕ) : ℝ) ^ d

theorem card_validTrees_le (d h0 b : ℕ) (hh0 : 1 ≤ h0) (hb : 1 ≤ b) (k : ℕ) (z : ZPt d) :
    ((validTrees d h0 b k z).card : ℝ) ≤ (treeCountBase d h0 b) ^ (2 ^ k) := by
  have hnat : (validTrees d h0 b k z).card ≤ ((3 * h0 * b ^ 2) ^ d) ^ (2 ^ k) := by
    have h1 := card_validTrees_exact d h0 b hh0 hb k z
    have he1 : d * (2 ^ k - 1) ≤ d * 2 ^ k := Nat.mul_le_mul_left d (Nat.sub_le _ _)
    have he2 : 2 ^ (k + 1) - k - 2 ≤ 2 * 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    calc (validTrees d h0 b k z).card
        ≤ (3 * h0) ^ (d * (2 ^ k - 1)) * (b ^ d) ^ (2 ^ (k + 1) - k - 2) := h1
      _ ≤ (3 * h0) ^ (d * 2 ^ k) * (b ^ d) ^ (2 * 2 ^ k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he1)
            (Nat.pow_le_pow_right (Nat.pow_pos hb) he2)
      _ = ((3 * h0) ^ d) ^ (2 ^ k) * ((b ^ 2) ^ d) ^ (2 ^ k) := by
          congr 1
          · rw [← pow_mul]
          · rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = ((3 * h0 * b ^ 2) ^ d) ^ (2 ^ k) := by
          rw [← mul_pow, ← mul_pow]
  unfold treeCountBase
  exact_mod_cast hnat

open Classical in
theorem cluster_radius_tail {Ω : Type*} [Fintype Ω] {d R h0 b : ℕ} {α p : ℝ}
    (hh0 : 16 * R ≤ h0) (hh0' : 16 ≤ h0) (hb : 101 ≤ b)
    (hα0 : 0 < α) (hbα : (2 : ℝ) ≤ (b : ℝ) ^ α)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (bad : Ω → ZPt d → Prop)
    (hp0 : 0 ≤ p) (hp_small : treeCountBase d h0 b * p ≤ Real.exp (-1))
    (hsparse : ∀ S : Finset (ZPt d), IsSparse (max 1 ((16 / (h0 : ℝ)) ^ α)) α S →
      ∑ ω ∈ Finset.univ.filter (fun ω => ∀ u ∈ S, bad ω u), w ω ≤ p ^ S.card)
    (z : ZPt d) (h : ℕ) :
    let γ_exp : ℝ := Real.log 2 / Real.log (b : ℝ)
    let c : ℝ := ((h0 * b : ℕ) : ℝ) ^ (-γ_exp)
    let C : ℝ := Real.exp (c * (h0 : ℝ) ^ γ_exp)
    ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
        ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
          (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u)),
      w ω ≤ C * Real.exp (-c * (h : ℝ) ^ γ_exp) := by
  classical
  dsimp only
  set γ_exp : ℝ := Real.log 2 / Real.log (b : ℝ)
  set c : ℝ := ((h0 * b : ℕ) : ℝ) ^ (-γ_exp)
  set C : ℝ := Real.exp (c * (h0 : ℝ) ^ γ_exp)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hγ_pos : 0 < γ_exp := div_pos (Real.log_pos (by norm_num)) hlogb_pos
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by exact_mod_cast Nat.mul_pos (by omega) (by omega)) _
  by_cases hlt : h < h0
  · -- For h < h0, LHS ≤ 1 ≤ C * exp(-c * h^γ)
    have hsum_le1 : ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
          ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
            (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u)),
        w ω ≤ 1 := by
      rw [← hw_sum]
      exact Finset.sum_le_univ_sum_of_nonneg hw_nn
    have hrhs_ge1 : 1 ≤ C * Real.exp (-c * (h : ℝ) ^ γ_exp) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hhle : (h : ℝ) ^ γ_exp ≤ (h0 : ℝ) ^ γ_exp :=
        Real.rpow_le_rpow (Nat.cast_nonneg h) (by exact_mod_cast le_of_lt hlt) (le_of_lt hγ_pos)
      nlinarith
    exact hsum_le1.trans hrhs_ge1
  · -- h ≥ h0: find j with h0 * b^j ≤ h < h0 * b^(j+1)
    have hge : h0 ≤ h := by omega
    have hex_j : ∃ j : ℕ, h < h0 * b ^ (j + 1) := by
      refine ⟨h, ?_⟩
      have h2 : h + 1 ≤ b ^ (h + 1) := le_of_lt (by
        calc h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
          _ ≤ b ^ (h + 1) := Nat.pow_le_pow_left (by omega) (h + 1))
      nlinarith
    let j := Nat.find hex_j
    have hj_lt : h < h0 * b ^ (j + 1) := Nat.find_spec hex_j
    have hj_ge : h0 * b ^ j ≤ h := by
      cases hj : j with
      | zero => simpa using hge
      | succ j' =>
        have hnot := Nat.find_min hex_j (show j' < j by omega)
        omega
    -- Every event ω has a valid tree T ∈ validTrees d h0 b j z with all leaves bad
    have hcover : ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
          ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
            (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u)), w ω ≤
        ∑ T ∈ validTrees d h0 b j z,
          if T.Valid h0 b then
            ∑ ω ∈ Finset.univ.filter (fun ω => ∀ u ∈ T.leaves, bad ω u), w ω
          else 0 := by
      have hpt : ∀ ω : Ω,
          (if ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
              (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u) then w ω else 0) ≤
          ∑ T ∈ validTrees d h0 b j z,
            if T.Valid h0 b ∧ (∀ u ∈ T.leaves, bad ω u) then w ω else 0 := by
        intro ω
        by_cases hω : ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
            (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u)
        · rw [if_pos hω]
          rcases hω with ⟨γ, hpath, hhead, hbad, u, hu, hdist⟩
          obtain ⟨T, hVT, hrootT, hleavesT⟩ := exists_valid_tree_of_stepPath hh0 hh0' hb j z γ
            hpath hhead ⟨u, hu, le_trans hj_ge hdist⟩
          have hTmem : T ∈ validTrees d h0 b j z := by
            rw [← hrootT]; exact mem_validTrees_of_valid T hVT
          have hTbad : ∀ v ∈ T.leaves, bad ω v := fun v hv => hbad v (hleavesT v hv).1
          calc w ω = (if T.Valid h0 b ∧ (∀ v ∈ T.leaves, bad ω v) then w ω else 0) := by
                rw [if_pos ⟨hVT, hTbad⟩]
            _ ≤ ∑ T' ∈ validTrees d h0 b j z,
                if T'.Valid h0 b ∧ (∀ v ∈ T'.leaves, bad ω v) then w ω else 0 :=
                Finset.single_le_sum
                  (f := fun T' => if T'.Valid h0 b ∧ (∀ v ∈ T'.leaves, bad ω v) then w ω else 0)
                  (fun T' _ => by split_ifs; exact hw_nn ω; exact le_rfl) hTmem
        · rw [if_neg hω]
          exact Finset.sum_nonneg (fun T' _ => by split_ifs; exact hw_nn ω; exact le_rfl)
      calc ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
              ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
                (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u)), w ω
          = ∑ ω : Ω, if ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
              (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u) then w ω else 0 :=
            Finset.sum_filter _ _
        _ ≤ ∑ ω : Ω, ∑ T ∈ validTrees d h0 b j z,
              if T.Valid h0 b ∧ (∀ u ∈ T.leaves, bad ω u) then w ω else 0 :=
            Finset.sum_le_sum (fun ω _ => hpt ω)
        _ = ∑ T ∈ validTrees d h0 b j z, ∑ ω : Ω,
              if T.Valid h0 b ∧ (∀ u ∈ T.leaves, bad ω u) then w ω else 0 :=
            Finset.sum_comm
        _ = ∑ T ∈ validTrees d h0 b j z,
              if T.Valid h0 b then
                ∑ ω ∈ Finset.univ.filter (fun ω => ∀ u ∈ T.leaves, bad ω u), w ω
              else 0 := by
            apply Finset.sum_congr rfl
            intro T _
            by_cases hVT : T.Valid h0 b
            · simp [hVT, Finset.sum_filter]
            · simp [hVT]
    -- Bound each valid tree by p^(2^j)
    have htree_sum : ∑ T ∈ validTrees d h0 b j z,
          (if T.Valid h0 b then
            ∑ ω ∈ Finset.univ.filter (fun ω => ∀ u ∈ T.leaves, bad ω u), w ω
          else 0) ≤ Real.exp (-((2 ^ j : ℕ) : ℝ)) := by
      calc ∑ T ∈ validTrees d h0 b j z,
            (if T.Valid h0 b then
              ∑ ω ∈ Finset.univ.filter (fun ω => ∀ u ∈ T.leaves, bad ω u), w ω
            else 0)
          ≤ ∑ _T ∈ validTrees d h0 b j z, p ^ (2 ^ j) := by
            apply Finset.sum_le_sum
            intro T _
            by_cases hVT : T.Valid h0 b
            · rw [if_pos hVT]
              have hcard := SplitTree.leaves_card_eq (by omega) (by omega) T hVT
              have hsp := SplitTree.leaves_sparse hh0' (by omega) hα0 hbα T hVT
              simpa [hcard] using hsparse T.leaves hsp
            · rw [if_neg hVT]; exact pow_nonneg hp0 _
        _ = ((validTrees d h0 b j z).card : ℝ) * p ^ (2 ^ j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (treeCountBase d h0 b) ^ (2 ^ j) * p ^ (2 ^ j) :=
            mul_le_mul_of_nonneg_right (card_validTrees_le d h0 b (by omega) (by omega) j z)
              (pow_nonneg hp0 _)
        _ = (treeCountBase d h0 b * p) ^ (2 ^ j) := (mul_pow _ _ _).symm
        _ ≤ (Real.exp (-1)) ^ (2 ^ j) :=
            pow_le_pow_left₀ (by unfold treeCountBase; positivity) hp_small (2 ^ j)
        _ = Real.exp (-((2 ^ j : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    -- Compare 2^j with c * h^γ_exp
    have h2j_ge : c * (h : ℝ) ^ γ_exp ≤ ((2 ^ j : ℕ) : ℝ) := by
      have hbh : (h : ℝ) ≤ ((h0 * b : ℕ) : ℝ) * (b : ℝ) ^ j := by
        have : h ≤ (h0 * b) * b ^ j := by
          have : h0 * b ^ (j + 1) = (h0 * b) * b ^ j := by rw [pow_succ]; ring
          omega
        exact_mod_cast this
      have hbpow : ((b : ℝ) ^ j) ^ γ_exp = ((2 ^ j : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
        have hmul : (j : ℝ) * γ_exp = Real.log ((2 : ℝ) ^ j) / Real.log (b : ℝ) := by
          simp only [γ_exp, Real.log_pow]; ring
        rw [hmul, Real.rpow_def_of_pos (by positivity)]
        have hne : Real.log (b : ℝ) ≠ 0 := ne_of_gt hlogb_pos
        rw [mul_div_cancel₀ _ hne, Real.exp_log (by positivity)]
        norm_cast
      have hrpow : (h : ℝ) ^ γ_exp ≤ ((h0 * b : ℕ) : ℝ) ^ γ_exp * ((2 ^ j : ℕ) : ℝ) := by
        calc (h : ℝ) ^ γ_exp
            ≤ (((h0 * b : ℕ) : ℝ) * (b : ℝ) ^ j) ^ γ_exp :=
              Real.rpow_le_rpow (Nat.cast_nonneg h) hbh (le_of_lt hγ_pos)
          _ = ((h0 * b : ℕ) : ℝ) ^ γ_exp * ((b : ℝ) ^ j) ^ γ_exp :=
              Real.mul_rpow (Nat.cast_nonneg _) (by positivity)
          _ = ((h0 * b : ℕ) : ℝ) ^ γ_exp * ((2 ^ j : ℕ) : ℝ) := by rw [hbpow]
      have hc_mul : c * ((h0 * b : ℕ) : ℝ) ^ γ_exp = 1 := by
        simp only [c]
        rw [← Real.rpow_add (by exact_mod_cast Nat.mul_pos (by omega) (by omega)), neg_add_cancel,
          Real.rpow_zero]
      calc c * (h : ℝ) ^ γ_exp
          ≤ c * (((h0 * b : ℕ) : ℝ) ^ γ_exp * ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow (le_of_lt hc_pos)
        _ = (c * ((h0 * b : ℕ) : ℝ) ^ γ_exp) * ((2 ^ j : ℕ) : ℝ) := by ring
        _ = ((2 ^ j : ℕ) : ℝ) := by rw [hc_mul, one_mul]
    have hC_ge1 : (1 : ℝ) ≤ C := Real.one_le_exp (by positivity)
    calc ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
            ∃ γ : List (ZPt d), IsStepPath R γ ∧ γ.head? = some z ∧
              (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u)), w ω
        ≤ Real.exp (-((2 ^ j : ℕ) : ℝ)) := hcover.trans htree_sum
      _ ≤ Real.exp (-c * (h : ℝ) ^ γ_exp) := by
          apply Real.exp_le_exp.mpr; linarith
      _ ≤ C * Real.exp (-c * (h : ℝ) ^ γ_exp) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) hC_ge1

/-! ### Part 2: Discrete Nash decay lemma (Section 5) -/

private theorem rpow_neg_sub_ge {q x y : ℝ} (hq : 0 < q) (hy : 0 < y) (hyx : y ≤ x) :
    y ^ (-q) - x ^ (-q) ≥ q * x ^ (-q - 1) * (x - y) := by
  -- Use convexity of t ↦ t^(-q) on (0, ∞) via MVT: y^(-q) - x^(-q) = q * c^(-q-1) * (x - y) for c ∈ [y, x]
  by_cases heq : y = x
  · subst heq; simp
  · have hlt : y < x := lt_of_le_of_ne hyx heq
    have hderiv : ∀ t ∈ Set.Icc y x,
        HasDerivAt (fun s : ℝ => s ^ (-q)) ((-q) * t ^ (-q - 1)) t := by
      intro t ht
      exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le hy ht.1)))
    have hcont : ContinuousOn (fun s : ℝ => s ^ (-q)) (Set.Icc y x) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ (-q))
      (fun t => (-q) * t ^ (-q - 1)) hlt hcont (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
    have hc_pos : 0 < c := lt_trans hy hc.1
    have hsub_pos : 0 < x - y := sub_pos.mpr hlt
    have heq_mv : x ^ (-q) - y ^ (-q) = (-q) * c ^ (-q - 1) * (x - y) := by
      rw [eq_div_iff (ne_of_gt hsub_pos)] at hmv
      linarith
    have hpow_ge : x ^ (-q - 1) ≤ c ^ (-q - 1) := by
      have hexp_neg : -q - 1 ≤ 0 := by linarith
      exact Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc.2) hexp_neg
    have hmul : q * x ^ (-q - 1) * (x - y) ≤ q * c ^ (-q - 1) * (x - y) := by
      have h1 : q * x ^ (-q - 1) ≤ q * c ^ (-q - 1) :=
        mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hq)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hsub_pos)
    linarith

theorem discrete_nash_decay (d : ℕ) (hd : 1 ≤ d) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (H : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good]
    (hH_nn : ∀ k, 0 ≤ H k) (hH0 : H 0 ≤ 1)
    (hmono : ∀ k, H (k + 1) ≤ H k)
    (hgood : ∀ k, good k → H (k + 1) ≤ H k - c * δ * (H k) ^ (1 + 2 / (d : ℝ)))
    (n : ℕ) :
    H n ≤ (1 + (2 / (d : ℝ)) * c * δ * (((Finset.range n).filter good).card : ℝ)) ^ (-(d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq_pos : (0 : ℝ) < 2 / (d : ℝ) := div_pos (by norm_num) hd_pos
  have hmono_le : ∀ a b : ℕ, a ≤ b → H b ≤ H a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hmono m).trans ih
  by_cases hHn0 : H n = 0
  · rw [hHn0]
    exact Real.rpow_nonneg (by positivity) _
  · have hHn_pos : 0 < H n := lt_of_le_of_ne (hH_nn n) (Ne.symm hHn0)
    have hH_pos : ∀ k ≤ n, 0 < H k := fun k hk => lt_of_lt_of_le hHn_pos (hmono_le k n hk)
    -- Induction on m ≤ n: (H m)^(-2/d) ≥ 1 + (2/d) * c * δ * (# good < m)
    have hphi : ∀ m ≤ n,
        1 + (2 / (d : ℝ)) * c * δ * (((Finset.range m).filter good).card : ℝ) ≤
          (H m) ^ (-(2 / (d : ℝ))) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
          mul_zero, add_zero]
        have h1 : (1 : ℝ) ^ (-(2 / (d : ℝ))) ≤ (H 0) ^ (-(2 / (d : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (hH_pos 0 (Nat.zero_le n)) hH0 (by linarith)
        simpa using h1
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hHk1_pos : 0 < H (k + 1) := hH_pos (k + 1) hk
        have hHk_pos : 0 < H k := hH_pos k (by omega)
        have hstep_phi : (H k) ^ (-(2 / (d : ℝ))) ≤ (H (k + 1)) ^ (-(2 / (d : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hHk1_pos (hmono k) (by linarith)
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hgk : good k
        · rw [if_pos hgk, Finset.card_insert_of_notMem (by simp)]
          have hdiff := rpow_neg_sub_ge hq_pos hHk1_pos (hmono k)
          have hdrop : c * δ * (H k) ^ (1 + 2 / (d : ℝ)) ≤ H k - H (k + 1) := by
            linarith [hgood k hgk]
          have hcancel : (H k) ^ (-(2 / (d : ℝ)) - 1) * (H k) ^ (1 + 2 / (d : ℝ)) = 1 := by
            rw [← Real.rpow_add hHk_pos]
            have : -(2 / (d : ℝ)) - 1 + (1 + 2 / (d : ℝ)) = 0 := by ring
            rw [this, Real.rpow_zero]
          have hinc : (2 / (d : ℝ)) * c * δ ≤ (H (k + 1)) ^ (-(2 / (d : ℝ))) - (H k) ^ (-(2 / (d : ℝ))) := by
            calc (2 / (d : ℝ)) * c * δ
                = (2 / (d : ℝ)) * ((H k) ^ (-(2 / (d : ℝ)) - 1) * (c * δ * (H k) ^ (1 + 2 / (d : ℝ)))) := by
                  calc (2 / (d : ℝ)) * c * δ
                      = (2 / (d : ℝ)) * (c * δ * 1) := by ring
                    _ = (2 / (d : ℝ)) * (c * δ * ((H k) ^ (-(2 / (d : ℝ)) - 1) * (H k) ^ (1 + 2 / (d : ℝ)))) := by
                        rw [hcancel]
                    _ = _ := by ring
              _ ≤ (2 / (d : ℝ)) * ((H k) ^ (-(2 / (d : ℝ)) - 1) * (H k - H (k + 1))) := by
                  apply mul_le_mul_of_nonneg_left _ (le_of_lt hq_pos)
                  exact mul_le_mul_of_nonneg_left hdrop (Real.rpow_nonneg (le_of_lt hHk_pos) _)
              _ = (2 / (d : ℝ)) * (H k) ^ (-(2 / (d : ℝ)) - 1) * (H k - H (k + 1)) := by ring
              _ ≤ (H (k + 1)) ^ (-(2 / (d : ℝ))) - (H k) ^ (-(2 / (d : ℝ))) := hdiff
          push_cast
          linarith
        · rw [if_neg hgk]
          linarith
    have hfinal := hphi n le_rfl
    set B := 1 + (2 / (d : ℝ)) * c * δ * (((Finset.range n).filter good).card : ℝ)
    have hB_pos : 0 < B := by positivity
    have hinv : ((H n) ^ (-(2 / (d : ℝ)))) ^ (-(d : ℝ) / 2) = H n := by
      rw [← Real.rpow_mul (le_of_lt hHn_pos)]
      have : -(2 / (d : ℝ)) * (-(d : ℝ) / 2) = 1 := by field_simp [ne_of_gt hd_pos]
      rw [this, Real.rpow_one]
    rw [← hinv]
    exact Real.rpow_le_rpow_of_nonpos hB_pos hfinal (by linarith)

/-! ### Part 3: Time-ordered walk counting and exponential ball-exit bound -/

theorem pow_div_factorial_le_half_pow {u : ℝ} (hu : 0 ≤ u) (A : ℕ)
    (hA : 2 * Real.exp 1 * u ≤ (A : ℝ)) :
    u ^ A / (A.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ A := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    have hexp_ge : (A : ℝ) ^ A / (A.factorial : ℝ) ≤ Real.exp (A : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg A) (A + 1)
      have hmem : A ∈ Finset.range (A + 1) := Finset.mem_range.mpr (Nat.lt_succ_self A)
      exact (Finset.single_le_sum (f := fun k => (A : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) hmem).trans hsum
    have hfac_ge : ((A : ℝ) / Real.exp 1) ^ A ≤ (A.factorial : ℝ) := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
      have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos A))).mp hexp_ge
      linarith
    have hu_le : u ≤ (1 / 2 : ℝ) * ((A : ℝ) / Real.exp 1) := by
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      rw [mul_div_assoc', le_div_iff₀ he]
      linarith
    have hpow_le : u ^ A ≤ (1 / 2 : ℝ) ^ A * ((A : ℝ) / Real.exp 1) ^ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hu hu_le A
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos A))]
    exact hpow_le.trans (mul_le_mul_of_nonneg_left hfac_ge (by positivity))

private theorem card_monotone_fin_le (N j : ℕ) (hN : 1 ≤ N) :
    (Finset.univ.filter (fun s : Fin j → Fin N => Monotone s)).card ≤
      Nat.choose (N + j - 1) j := by
  classical
  -- Inject Monotone (s : Fin j → Fin N) into powersetCard j (Fin (N + j - 1)) via i ↦ s i + i
  let f : (Fin j → Fin N) → Finset (Fin (N + j - 1)) := fun s =>
    Finset.univ.image (fun i : Fin j => ⟨(s i).val + i.val, by
      have h1 := (s i).isLt
      have h2 := i.isLt
      omega⟩)
  have hf_card : ∀ s : Fin j → Fin N, Monotone s → (f s).card = j := by
    intro s hs
    unfold f
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    have hval : (s a).val + a.val = (s b).val + b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : (s a).val ≤ (s b).val := hs (le_of_lt hlt)
      omega
    · have hle : (s b).val ≤ (s a).val := hs (le_of_lt hlt)
      omega
  have hf_inj : Set.InjOn f (Finset.univ.filter (fun s : Fin j → Fin N => Monotone s)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hm₁ : Monotone s₁ := (Finset.mem_filter.mp hs₁).2
    have hm₂ : Monotone s₂ := (Finset.mem_filter.mp hs₂).2
    -- Strictly monotone functions Fin j → Fin (N + j - 1) with equal images are equal
    let g₁ : Fin j ↪o Fin (N + j - 1) := OrderEmbedding.ofStrictMono
      (fun i => ⟨(s₁ i).val + i.val, by have := (s₁ i).isLt; have := i.isLt; omega⟩)
      (fun a b hab => by
        show (s₁ a).val + a.val < (s₁ b).val + b.val
        have hle : (s₁ a).val ≤ (s₁ b).val := hm₁ (le_of_lt hab)
        have : a.val < b.val := hab
        omega)
    let g₂ : Fin j ↪o Fin (N + j - 1) := OrderEmbedding.ofStrictMono
      (fun i => ⟨(s₂ i).val + i.val, by have := (s₂ i).isLt; have := i.isLt; omega⟩)
      (fun a b hab => by
        show (s₂ a).val + a.val < (s₂ b).val + b.val
        have hle : (s₂ a).val ≤ (s₂ b).val := hm₂ (le_of_lt hab)
        have : a.val < b.val := hab
        omega)
    have hlists : (List.finRange j).map g₁ = (List.finRange j).map g₂ := by
      have hp1 : ((List.finRange j).map g₁).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange j).imp (fun h => g₁.strictMono h)
      have hp2 : ((List.finRange j).map g₂).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange j).imp (fun h => g₂.strictMono h)
      have huniq_sorted : ∀ L₁ L₂ : List (Fin (N + j - 1)),
          L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
        intro L₁
        induction L₁ with
        | nil =>
          intro L₂ _ _ hiff
          cases L₂ with
          | nil => rfl
          | cons y ys => exact absurd ((hiff y).mpr List.mem_cons_self) (by simp)
        | cons x xs ihL =>
          intro L₂ hp1 hp2 hiff
          cases L₂ with
          | nil => exact absurd ((hiff x).mp List.mem_cons_self) (by simp)
          | cons y ys =>
            have hxy : x = y := by
              have hx2 : x ∈ y :: ys := (hiff x).mp List.mem_cons_self
              have hy1 : y ∈ x :: xs := (hiff y).mpr List.mem_cons_self
              rcases List.mem_cons.mp hx2 with rfl | hxs
              · rfl
              · rcases List.mem_cons.mp hy1 with rfl | hys
                · rfl
                · have hlt1 : y < x := (List.pairwise_cons.mp hp2).1 x hxs
                  have hlt2 : x < y := (List.pairwise_cons.mp hp1).1 y hys
                  exact absurd (lt_trans hlt1 hlt2) (lt_irrefl y)
            subst hxy
            congr 1
            apply ihL ys (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
            intro z
            have hmem := hiff z
            have hnx : x ∉ xs := fun hx => lt_irrefl x ((List.pairwise_cons.mp hp1).1 x hx)
            have hny : x ∉ ys := fun hx => lt_irrefl x ((List.pairwise_cons.mp hp2).1 x hx)
            constructor
            · intro hz
              have hne : z ≠ x := fun h => hnx (h ▸ hz)
              exact (List.mem_cons.mp (hmem.mp (List.mem_cons_of_mem x hz))).resolve_left hne
            · intro hz
              have hne : z ≠ x := fun h => hny (h ▸ hz)
              exact (List.mem_cons.mp (hmem.mpr (List.mem_cons_of_mem x hz))).resolve_left hne
      apply huniq_sorted _ _ hp1 hp2
      intro x
      have h1 : x ∈ (List.finRange j).map g₁ ↔ x ∈ f s₁ := by
        simp [f, g₁, OrderEmbedding.ofStrictMono]
      have h2 : x ∈ (List.finRange j).map g₂ ↔ x ∈ f s₂ := by
        simp [f, g₂, OrderEmbedding.ofStrictMono]
      rw [h1, h2, heq]
    funext i
    have hget : ((List.finRange j).map g₁)[i.val]'(by simp) =
        ((List.finRange j).map g₂)[i.val]'(by simp) := by
      simp [hlists]
    simp only [List.getElem_map, List.getElem_finRange] at hget
    have hval : (s₁ i).val + i.val = (s₂ i).val + i.val := congrArg Fin.val hget
    exact Fin.ext (by omega)
  calc (Finset.univ.filter (fun s : Fin j → Fin N => Monotone s)).card
      = ((Finset.univ.filter (fun s : Fin j → Fin N => Monotone s)).image f).card :=
        (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Finset.powersetCard j (Finset.univ : Finset (Fin (N + j - 1)))).card := by
        apply Finset.card_le_card
        intro S hS
        rw [Finset.mem_image] at hS
        rcases hS with ⟨s, hs, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf_card s (Finset.mem_filter.mp hs).2⟩
    _ = Nat.choose (N + j - 1) j := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem choose_add_sub_div_pow_le (N j : ℕ) (hN : j ≤ N) (hN1 : 1 ≤ N) :
    (Nat.choose (N + j - 1) j : ℝ) / (N : ℝ) ^ j ≤ (2 : ℝ) ^ j / (j.factorial : ℝ) := by
  have hdesc_nat : Nat.choose (N + j - 1) j * j.factorial = Nat.descFactorial (N + j - 1) j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hdesc_le : Nat.descFactorial (N + j - 1) j ≤ (2 * N) ^ j := by
    calc Nat.descFactorial (N + j - 1) j
        ≤ (N + j - 1) ^ j := Nat.descFactorial_le_pow _ _
      _ ≤ (2 * N) ^ j := Nat.pow_le_pow_left (by omega) j
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hfac_pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [div_le_div_iff₀ (pow_pos hNpos j) hfac_pos]
  have hmul : (Nat.choose (N + j - 1) j : ℝ) * (j.factorial : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ j := by
    exact_mod_cast (hdesc_nat ▸ hdesc_le)
  push_cast at hmul
  rw [mul_pow] at hmul
  linarith

theorem bernoulli_tuple_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {j : ℕ} (pts : Fin j → Fin N × ι) (hinj : Function.Injective pts) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → ι → Bool => ∀ r : Fin j, ω (pts r).1 (pts r).2 = true),
      (∏ s : Fin N, ∏ e : ι, if ω s e then p else 1 - p) = p ^ j := by
  classical
  let S : Finset (Fin N × ι) := Finset.univ.image pts
  have hScard : S.card = j := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let eqv : (Fin N → ι → Bool) ≃ (Fin N × ι → Bool) := Equiv.curry (Fin N) ι Bool |>.symm
  have hsum_eq :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → ι → Bool => ∀ r : Fin j, ω (pts r).1 (pts r).2 = true),
        (∏ s : Fin N, ∏ e : ι, if ω s e then p else 1 - p) =
      ∑ τ : Fin N × ι → Bool, ∏ q : Fin N × ι,
        if q ∈ S then (if τ q then p else 0) else (if τ q then p else 1 - p) := by
    rw [Finset.sum_filter]
    rw [← Equiv.sum_comp eqv.symm]
    apply Finset.sum_congr rfl
    intro τ _
    have hprod : (∏ s : Fin N, ∏ e : ι, if (eqv.symm τ) s e then p else 1 - p) =
        ∏ q : Fin N × ι, if τ q then p else 1 - p := by
      rw [← Fintype.prod_prod_type']
      rfl
    rw [hprod]
    by_cases hcond : ∀ r : Fin j, (eqv.symm τ) (pts r).1 (pts r).2 = true
    · rw [if_pos hcond]
      apply Finset.prod_congr rfl
      intro q _
      by_cases hq : q ∈ S
      · rw [if_pos hq]
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
        have htr : τ (pts r) = true := hcond r
        rw [htr]; simp
      · rw [if_neg hq]
    · rw [if_neg hcond]
      push Not at hcond
      rcases hcond with ⟨r, hr⟩
      have hfalse : τ (pts r) = false := by
        cases h : τ (pts r) with
        | false => rfl
        | true => exact absurd h hr
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (pts r))
      have hmem : pts r ∈ S := Finset.mem_image_of_mem pts (Finset.mem_univ r)
      simp [hmem, hfalse]
  rw [hsum_eq]
  rw [← Fintype.prod_sum (fun (q : Fin N × ι) (b : Bool) =>
      if q ∈ S then (if b then p else 0) else (if b then p else 1 - p))]
  have heval : ∀ q : Fin N × ι,
      (∑ b : Bool, if q ∈ S then (if b then p else 0) else (if b then p else 1 - p)) =
        if q ∈ S then p else 1 := by
    intro q
    by_cases hq : q ∈ S
    · simp [hq, Fintype.sum_bool]
    · simp [hq, Fintype.sum_bool]
  simp_rw [heval]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hfilt : Finset.univ.filter (fun q : Fin N × ι => q ∈ S) = S := by
    ext q; simp
  rw [hfilt, hScard]

private theorem card_walks_le {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (j Δ : ℕ) (adj : α → ι → α → Prop) [∀ u e v, Decidable (adj u e v)]
    (hdeg : ∀ u : α, (Finset.univ.filter (fun q : ι × α => adj u q.1 q.2)).card ≤ Δ)
    (x : α) :
    (Finset.univ.filter (fun P : (Fin (j + 1) → α) × (Fin j → ι) =>
      P.1 0 = x ∧ ∀ r : Fin j, adj (P.1 r.castSucc) (P.2 r) (P.1 r.succ))).card ≤ Δ ^ j := by
  classical
  induction j with
  | zero =>
    have hsing : Finset.univ.filter (fun P : (Fin 1 → α) × (Fin 0 → ι) =>
        P.1 0 = x ∧ ∀ r : Fin 0, adj (P.1 r.castSucc) (P.2 r) (P.1 r.succ)) ⊆
        {((fun _ => x), Fin.elim0)} := by
      intro P hP
      rw [Finset.mem_singleton]
      have h0 := (Finset.mem_filter.mp hP).2.1
      ext i
      · have hi : i = 0 := Fin.eq_zero i
        subst hi; exact h0
      · exact Fin.elim0 i
    simpa using (Finset.card_le_card hsing).trans (by simp)
  | succ k ih =>
    let Walks_k : Finset ((Fin (k + 1) → α) × (Fin k → ι)) :=
      Finset.univ.filter (fun P => P.1 0 = x ∧ ∀ r : Fin k, adj (P.1 r.castSucc) (P.2 r) (P.1 r.succ))
    let extWalk : ((Fin (k + 1) → α) × (Fin k → ι)) → (ι × α) →
        ((Fin (k + 2) → α) × (Fin (k + 1) → ι)) := fun P q =>
      (Fin.snoc P.1 q.2, Fin.snoc P.2 q.1)
    have hcover_w : Finset.univ.filter (fun P : (Fin (k + 2) → α) × (Fin (k + 1) → ι) =>
        P.1 0 = x ∧ ∀ r : Fin (k + 1), adj (P.1 r.castSucc) (P.2 r) (P.1 r.succ)) ⊆
        Walks_k.biUnion (fun P =>
          (Finset.univ.filter (fun q : ι × α => adj (P.1 (Fin.last k)) q.1 q.2)).image (extWalk P)) := by
      intro W hW
      have hW' := (Finset.mem_filter.mp hW).2
      rw [Finset.mem_biUnion]
      let P : (Fin (k + 1) → α) × (Fin k → ι) :=
        (fun i => W.1 i.castSucc, fun r => W.2 r.castSucc)
      let q : ι × α := (W.2 (Fin.last k), W.1 (Fin.last (k + 1)))
      refine ⟨P, ?_, Finset.mem_image.mpr ⟨q, ?_, ?_⟩⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hW'.1, fun r => ?_⟩
        have hr := hW'.2 r.castSucc
        change adj (W.1 r.castSucc.castSucc) (W.2 r.castSucc) (W.1 r.succ.castSucc)
        rw [← Fin.succ_castSucc]
        exact hr
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hr := hW'.2 (Fin.last k)
        change adj (W.1 (Fin.last k).castSucc) (W.2 (Fin.last k)) (W.1 (Fin.last (k + 1)))
        rw [← Fin.succ_last]
        exact hr
      · unfold extWalk
        ext i
        · refine Fin.lastCases ?_ ?_ i
          · simp [q]
          · intro i'; simp [P, Fin.snoc_castSucc]
        · refine Fin.lastCases ?_ ?_ i
          · simp [q]
          · intro i'; simp [P, Fin.snoc_castSucc]
    calc (Finset.univ.filter (fun P : (Fin (k + 2) → α) × (Fin (k + 1) → ι) =>
            P.1 0 = x ∧ ∀ r : Fin (k + 1), adj (P.1 r.castSucc) (P.2 r) (P.1 r.succ))).card
        ≤ (Walks_k.biUnion (fun P =>
            (Finset.univ.filter (fun q : ι × α => adj (P.1 (Fin.last k)) q.1 q.2)).image
              (extWalk P))).card := Finset.card_le_card hcover_w
      _ ≤ ∑ P ∈ Walks_k,
            ((Finset.univ.filter (fun q : ι × α => adj (P.1 (Fin.last k)) q.1 q.2)).image
              (extWalk P)).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ Walks_k, Δ := Finset.sum_le_sum (fun P _ => Finset.card_image_le.trans (hdeg _))
      _ = Walks_k.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ ^ k * Δ := Nat.mul_le_mul_right Δ ih
      _ = Δ ^ (k + 1) := by ring

/-- General time-ordered walk probability bound on an `N`-slice Bernoulli(`p`) switch network.
Any strictly ordered sequence of `j` active switches along a walk of degree `≤ Δ` from `x`
has total probability `≤ Δ^j * choose(N + j - 1, j) * p^j`. -/
theorem ordered_walk_prob_le {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (N j Δ : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (adj : α → ι → α → Prop) [∀ u e v, Decidable (adj u e v)]
    (hdeg : ∀ u : α, (Finset.univ.filter (fun q : ι × α => adj u q.1 q.2)).card ≤ Δ)
    (x : α) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → ι → Bool =>
        ∃ (v : Fin (j + 1) → α) (s : Fin j → Fin N) (e : Fin j → ι),
          v 0 = x ∧ Monotone s ∧
          Function.Injective (fun r : Fin j => (s r, e r)) ∧
          ∀ r : Fin j, adj (v r.castSucc) (e r) (v r.succ) ∧ ω (s r) (e r) = true),
      (∏ s : Fin N, ∏ e : ι, if ω s e then p else 1 - p) ≤
    (Δ : ℝ) ^ j * (Nat.choose (N + j - 1) j : ℝ) * p ^ j := by
  classical
  let Walks : Finset ((Fin (j + 1) → α) × (Fin j → ι)) :=
    Finset.univ.filter (fun P => P.1 0 = x ∧ ∀ r : Fin j, adj (P.1 r.castSucc) (P.2 r) (P.1 r.succ))
  have hWalks_card : Walks.card ≤ Δ ^ j := card_walks_le j Δ adj hdeg x
  let Times : Finset (Fin j → Fin N) := Finset.univ.filter Monotone
  have hTimes_card : Times.card ≤ Nat.choose (N + j - 1) j := card_monotone_fin_le N j hN
  let wt : (Fin N → ι → Bool) → ℝ := fun ω => ∏ s : Fin N, ∏ e : ι, if ω s e then p else 1 - p
  have hwt_nn : ∀ ω : Fin N → ι → Bool, 0 ≤ wt ω := by
    intro ω
    apply Finset.prod_nonneg; intro s _
    apply Finset.prod_nonneg; intro e _
    split_ifs <;> linarith
  let term : (Fin N → ι → Bool) → ((Fin (j + 1) → α) × (Fin j → ι)) → (Fin j → Fin N) → ℝ :=
    fun ω P s' =>
      if Function.Injective (fun r : Fin j => (s' r, P.2 r)) ∧
          (∀ r : Fin j, ω (s' r) (P.2 r) = true) then wt ω else 0
  have hterm_nn : ∀ ω P s', 0 ≤ term ω P s' := fun ω P s' => by
    dsimp only [term]; split_ifs; exact hwt_nn ω; exact le_rfl
  have hpt : ∀ ω : Fin N → ι → Bool,
      (if ∃ (v : Fin (j + 1) → α) (s : Fin j → Fin N) (e : Fin j → ι),
          v 0 = x ∧ Monotone s ∧
          Function.Injective (fun r : Fin j => (s r, e r)) ∧
          ∀ r : Fin j, adj (v r.castSucc) (e r) (v r.succ) ∧ ω (s r) (e r) = true
        then wt ω else 0) ≤
      ∑ P ∈ Walks, ∑ s' ∈ Times, term ω P s' := by
    intro ω
    by_cases hω : ∃ (v : Fin (j + 1) → α) (s : Fin j → Fin N) (e : Fin j → ι),
        v 0 = x ∧ Monotone s ∧
        Function.Injective (fun r : Fin j => (s r, e r)) ∧
        ∀ r : Fin j, adj (v r.castSucc) (e r) (v r.succ) ∧ ω (s r) (e r) = true
    · rw [if_pos hω]
      rcases hω with ⟨v, s, e, hv0, hs_mono, hinj, hstep⟩
      have hPmem : (v, e) ∈ Walks := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv0, fun r => (hstep r).1⟩
      have hsmem : s ∈ Times := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_mono⟩
      have hterm_eq : term ω (v, e) s = wt ω := by
        dsimp only [term]; exact if_pos ⟨hinj, fun r => (hstep r).2⟩
      have h1 : wt ω ≤ ∑ s' ∈ Times, term ω (v, e) s' := by
        rw [← hterm_eq]
        exact Finset.single_le_sum (f := fun s' => term ω (v, e) s')
          (fun s' _ => hterm_nn ω (v, e) s') hsmem
      have h2 : (∑ s' ∈ Times, term ω (v, e) s') ≤ ∑ P ∈ Walks, ∑ s' ∈ Times, term ω P s' :=
        Finset.single_le_sum (f := fun P => ∑ s' ∈ Times, term ω P s')
          (fun P _ => Finset.sum_nonneg (fun s' _ => hterm_nn ω P s')) hPmem
      exact h1.trans h2
    · rw [if_neg hω]
      exact Finset.sum_nonneg (fun P _ => Finset.sum_nonneg (fun s' _ => hterm_nn ω P s'))
  change ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → ι → Bool =>
          ∃ (v : Fin (j + 1) → α) (s : Fin j → Fin N) (e : Fin j → ι),
            v 0 = x ∧ Monotone s ∧
            Function.Injective (fun r : Fin j => (s r, e r)) ∧
            ∀ r : Fin j, adj (v r.castSucc) (e r) (v r.succ) ∧ ω (s r) (e r) = true),
        wt ω ≤ (Δ : ℝ) ^ j * (Nat.choose (N + j - 1) j : ℝ) * p ^ j
  calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → ι → Bool =>
          ∃ (v : Fin (j + 1) → α) (s : Fin j → Fin N) (e : Fin j → ι),
            v 0 = x ∧ Monotone s ∧
            Function.Injective (fun r : Fin j => (s r, e r)) ∧
            ∀ r : Fin j, adj (v r.castSucc) (e r) (v r.succ) ∧ ω (s r) (e r) = true),
        wt ω
      = ∑ ω : Fin N → ι → Bool,
          if ∃ (v : Fin (j + 1) → α) (s : Fin j → Fin N) (e : Fin j → ι),
            v 0 = x ∧ Monotone s ∧
            Function.Injective (fun r : Fin j => (s r, e r)) ∧
            ∀ r : Fin j, adj (v r.castSucc) (e r) (v r.succ) ∧ ω (s r) (e r) = true
          then wt ω else 0 := Finset.sum_filter _ _
    _ ≤ ∑ ω : Fin N → ι → Bool, ∑ P ∈ Walks, ∑ s' ∈ Times, term ω P s' :=
        Finset.sum_le_sum (fun ω _ => hpt ω)
    _ = ∑ P ∈ Walks, ∑ s ∈ Times, ∑ ω : Fin N → ι → Bool, term ω P s := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro P _
        rw [Finset.sum_comm]
    _ ≤ ∑ _P ∈ Walks, ∑ _s ∈ Times, p ^ j := by
        apply Finset.sum_le_sum; intro P _
        apply Finset.sum_le_sum; intro s _
        by_cases hinj : Function.Injective (fun r : Fin j => (s r, P.2 r))
        · have hrew : (∑ ω : Fin N → ι → Bool, term ω P s) =
              ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → ι → Bool => ∀ r : Fin j, ω (s r) (P.2 r) = true),
                wt ω := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro ω _
            simp [term, hinj]
          rw [hrew]
          exact le_of_eq (bernoulli_tuple_prob N p hp0 hp1 (fun r => (s r, P.2 r)) hinj)
        · have hzero : (∑ ω : Fin N → ι → Bool, term ω P s) = 0 := by
            apply Finset.sum_eq_zero; intro ω _
            simp [term, hinj]
          rw [hzero]; exact pow_nonneg hp0 j
    _ = (Walks.card : ℝ) * (Times.card : ℝ) * p ^ j := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (Δ : ℝ) ^ j * (Nat.choose (N + j - 1) j : ℝ) * p ^ j := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp0 j)
        exact mul_le_mul (by exact_mod_cast hWalks_card) (by exact_mod_cast hTimes_card)
          (Nat.cast_nonneg _) (by positivity)

end Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
