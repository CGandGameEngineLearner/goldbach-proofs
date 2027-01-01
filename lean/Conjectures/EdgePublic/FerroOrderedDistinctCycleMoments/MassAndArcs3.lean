import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.MassAndArcs2

/-
Directed cycle arcs, double-swap cycle identity, and uniform arc
equidistribution (arc_equidist).
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section MassAndArcs3

/-! ### Directed cycle arcs and the merge-split identity -/

def arcLen {X : Type*} [Fintype X] [DecidableEq X] (π : Perm X) (u v : X) : ℕ :=
  if h : π.SameCycle u v then Nat.find (sameCycle_exists_nat π u v h) else 0

lemma arcLen_spec {X : Type*} [Fintype X] [DecidableEq X] {π : Perm X} {u v : X}
    (h : π.SameCycle u v) : (π ^ arcLen π u v) u = v := by
  simp only [arcLen, dite_eq_left h]; exact Nat.find_spec (sameCycle_exists_nat π u v h)

lemma arcLen_min {X : Type*} [Fintype X] [DecidableEq X] {π : Perm X} {u v : X}
    (h : π.SameCycle u v) {t : ℕ} (ht : t < arcLen π u v) : (π ^ t) u ≠ v := by
  simp only [arcLen, dite_eq_left h] at ht; exact Nat.find_min (sameCycle_exists_nat π u v h) ht

lemma arcLen_self {X : Type*} [Fintype X] [DecidableEq X] (π : Perm X) (u : X) :
    arcLen π u u = 0 := by
  have h : π.SameCycle u u := SameCycle.rfl
  by_contra hne
  exact arcLen_min h (Nat.pos_of_ne_zero hne) (by simp)

lemma arcLen_pos_of_ne {X : Type*} [Fintype X] [DecidableEq X] {π : Perm X} {u v : X}
    (h : π.SameCycle u v) (hne : u ≠ v) : 0 < arcLen π u v := by
  by_contra h0; push Not at h0
  have he : arcLen π u v = 0 := Nat.le_zero.mp h0
  have hs := arcLen_spec h; rw [he, pow_zero, Perm.one_apply] at hs; exact hne hs

lemma arcLen_lt_len {X : Type*} [Fintype X] [DecidableEq X] {π : Perm X} {u v : X}
    (h : π.SameCycle u v) : arcLen π u v < Function.minimalPeriod π u := by
  by_contra hge; push Not at hge
  set m := Function.minimalPeriod π u
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (by
    obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ, 0 < k ∧ (π ^ k) u = u := by
      have hf : ¬Function.Injective (fun n : ℕ => (π ^ n) u) := not_injective_infinite_finite _
      rw [Function.Injective] at hf; push Not at hf
      obtain ⟨a, b, hab, hne⟩ := hf
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨b - a, by omega, (π ^ a).injective ?_⟩
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hab.symm
      · refine ⟨a - b, by omega, (π ^ b).injective ?_⟩
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact hab
    exact ⟨k, hk0, by simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using hk⟩)
  have hper : (π ^ m) u = u := by
    have hp : (π^[m]) u = u := Function.isPeriodicPt_minimalPeriod π u
    exact (congrFun (Perm.coe_pow π m) u).trans hp
  have hlt : arcLen π u v - m < arcLen π u v := by omega
  refine arcLen_min h hlt ?_
  have heq : (π ^ (arcLen π u v - m)) u = (π ^ arcLen π u v) u := by
    conv_rhs => rw [show arcLen π u v = (arcLen π u v - m) + m by omega, pow_add, Perm.mul_apply, hper]
  exact heq.trans (arcLen_spec h)

/-- Directed arc `{π u, π^2 u, ..., v}` along `π` (empty if `u = v` or not same cycle). -/
def arc {X : Type*} [Fintype X] [DecidableEq X] (π : Perm X) (u v : X) : Finset X :=
  (Finset.Icc 1 (arcLen π u v)).image (fun t => (π ^ t) u)

lemma arc_subset_cycSet {X : Type*} [Fintype X] [DecidableEq X] (π : Perm X) (u v : X) :
    arc π u v ⊆ cycSet π u := by
  intro w hw; obtain ⟨t, _, rfl⟩ := mem_image.mp hw
  exact (mem_cycSet π u _).mpr ⟨t, by simp⟩

lemma arc_self {X : Type*} [Fintype X] [DecidableEq X] (π : Perm X) (u : X) :
    arc π u u = ∅ := by simp [arc, arcLen_self]

lemma card_arc_eq_arcLen {X : Type*} [Fintype X] [DecidableEq X] {π : Perm X} {u v : X}
    (h : π.SameCycle u v) : (arc π u v).card = arcLen π u v := by
  unfold arc
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    have ha1 := (mem_Icc.mp ha).1; have ha2 := (mem_Icc.mp ha).2
    have hb1 := (mem_Icc.mp hb).1; have hb2 := (mem_Icc.mp hb).2
    have hlt := arcLen_lt_len h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hp : IsPeriodicPt π (b - a) u := by
        rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
        apply (π ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h1.le]; exact hab.symm
      have := hp.minimalPeriod_le (by omega)
      omega
    · have hp : IsPeriodicPt π (a - b) u := by
        rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
        apply (π ^ b).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h2.le]; exact hab
      have := hp.minimalPeriod_le (by omega)
      omega

/-- Merging two distinct cycles via `swap x1 y1` and splitting via `swap x2 y2`
    yields the exact disjoint union `arc π x1 x2 ∪ arc π y2 y1`. -/
lemma cycSet_double_swap_eq {X : Type*} [Fintype X] [DecidableEq X]
    (π : Perm X) {x1 x2 y1 y2 : X}
    (hC : π.SameCycle x1 x2) (hD : π.SameCycle y2 y1)
    (hdist : ¬π.SameCycle x1 y1) (hxne : x1 ≠ x2) (hyne : y1 ≠ y2) :
    let ρ := (π * Equiv.swap x1 y1) * Equiv.swap x2 y2
    cycSet ρ (π x1) = arc π x1 x2 ∪ arc π y2 y1 := by
  intro ρ
  have hx1_ne_y1 : x1 ≠ y1 := fun h => hdist (h ▸ SameCycle.rfl)
  have hx1_ne_y2 : x1 ≠ y2 := fun h => hdist (h ▸ hD)
  have hx2_ne_y1 : x2 ≠ y1 := fun h => hdist (hC.trans (h ▸ SameCycle.rfl))
  have hx2_ne_y2 : x2 ≠ y2 := fun h => hdist (hC.trans (h ▸ hD))
  set m := arcLen π x1 x2
  set n := arcLen π y2 y1
  have hm_pos : 0 < m := arcLen_pos_of_ne hC hxne
  have hn_pos : 0 < n := arcLen_pos_of_ne hD hyne.symm
  have hm_lt : m < Function.minimalPeriod π x1 := arcLen_lt_len hC
  have hn_lt : n < Function.minimalPeriod π y2 := arcLen_lt_len hD
  have hρ_not : ∀ z : X, z ≠ x1 → z ≠ x2 → z ≠ y1 → z ≠ y2 → ρ z = π z := fun z a b c d => by
    dsimp only [ρ, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne b d, Equiv.swap_apply_of_ne_of_ne a c]
  have hρ_y1 : ρ y1 = π x1 := by
    dsimp only [ρ, Perm.mul_apply]; rw [Equiv.swap_apply_of_ne_of_ne hx2_ne_y1.symm hyne, Equiv.swap_apply_right]
  have hρ_x2 : ρ x2 = π y2 := by
    dsimp only [ρ, Perm.mul_apply]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx1_ne_y2.symm hyne.symm]
  have hne_x1_step : ∀ t : ℕ, 1 ≤ t → t < m → (π ^ t) x1 ≠ x1 := fun t ht1 ht2 he => by
    have hp : IsPeriodicPt π t x1 := by simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using he
    have := hp.minimalPeriod_le (by omega); omega
  have hne_y2_step : ∀ t : ℕ, 1 ≤ t → t < n → (π ^ t) y2 ≠ y2 := fun t ht1 ht2 he => by
    have hp : IsPeriodicPt π t y2 := by simpa [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] using he
    have := hp.minimalPeriod_le (by omega); omega
  have hpow1 : ∀ t : ℕ, t < m → (ρ ^ t) (π x1) = (π ^ (t + 1)) x1 := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have ht1 : 1 ≤ t + 1 := by omega
      have ha : (π ^ (t + 1)) x1 ≠ x1 := hne_x1_step (t + 1) ht1 (by omega)
      have hb : (π ^ (t + 1)) x1 ≠ x2 := arcLen_min hC (by omega)
      have hc : (π ^ (t + 1)) x1 ≠ y1 := fun he => hdist ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact he⟩
      have hd : (π ^ (t + 1)) x1 ≠ y2 := fun he => hdist (Perm.SameCycle.trans ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact he⟩ hD)
      rw [hρ_not _ ha hb hc hd, ← Perm.mul_apply, ← pow_succ']
  have hpow_m : (ρ ^ m) (π x1) = π y2 := by
    rw [show m = (m - 1) + 1 by omega, pow_succ', Perm.mul_apply, hpow1 (m - 1) (by omega),
      show m - 1 + 1 = m by omega, arcLen_spec hC, hρ_x2]
  have hpow2 : ∀ t : ℕ, t < n → (ρ ^ (m + t)) (π x1) = (π ^ (t + 1)) y2 := by
    intro t; induction t with
    | zero => intro _; simpa using hpow_m
    | succ t ih =>
      intro ht
      rw [show m + (t + 1) = (m + t) + 1 by omega, pow_succ', Perm.mul_apply, ih (by omega)]
      have ht1 : 1 ≤ t + 1 := by omega
      have ha : (π ^ (t + 1)) y2 ≠ x1 := fun he => hdist (Perm.SameCycle.trans (Perm.SameCycle.symm ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact he⟩) hD)
      have hb : (π ^ (t + 1)) y2 ≠ x2 := fun he => hdist (hC.trans (Perm.SameCycle.trans (Perm.SameCycle.symm ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact he⟩) hD))
      have hc : (π ^ (t + 1)) y2 ≠ y1 := arcLen_min hD (by omega)
      have hd : (π ^ (t + 1)) y2 ≠ y2 := hne_y2_step (t + 1) ht1 (by omega)
      rw [hρ_not _ ha hb hc hd, ← Perm.mul_apply, ← pow_succ']
  have hpow_mn : (ρ ^ (m + n)) (π x1) = π x1 := by
    rw [show m + n = (m + (n - 1)) + 1 by omega, pow_succ', Perm.mul_apply,
      hpow2 (n - 1) (by omega), show n - 1 + 1 = n by omega, arcLen_spec hD, hρ_y1]
  have hsub1 : arc π x1 x2 ∪ arc π y2 y1 ⊆ cycSet ρ (π x1) := by
    intro w hw; rw [mem_cycSet]
    rcases mem_union.mp hw with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h1
      have ht1 := (mem_Icc.mp ht).1; have ht2 := (mem_Icc.mp ht).2
      exact ⟨((t - 1 : ℕ) : ℤ), by rw [zpow_natCast, hpow1 (t - 1) (by omega), show t - 1 + 1 = t by omega]⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h2
      have ht1 := (mem_Icc.mp ht).1; have ht2 := (mem_Icc.mp ht).2
      exact ⟨((m + (t - 1) : ℕ) : ℤ), by rw [zpow_natCast, hpow2 (t - 1) (by omega), show t - 1 + 1 = t by omega]⟩
  have hsub2 : cycSet ρ (π x1) ⊆ arc π x1 x2 ∪ arc π y2 y1 := by
    intro w hw
    obtain ⟨k, hk⟩ := sameCycle_exists_nat ρ (π x1) w ((mem_cycSet ρ _ _).mp hw)
    set r := k % (m + n)
    have hr_lt : r < m + n := Nat.mod_lt k (by omega)
    have hmod_eq : (ρ ^ r) (π x1) = (ρ ^ k) (π x1) := by
      have hdiv : k = (m + n) * (k / (m + n)) + r := (Nat.div_add_mod k (m + n)).symm
      have hrep : ∀ q : ℕ, (ρ ^ ((m + n) * q)) (π x1) = π x1 := fun q => by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hpow_mn, ih]
      conv_rhs => rw [hdiv, add_comm, pow_add, Perm.mul_apply, hrep]
    have hwr : (ρ ^ r) (π x1) = w := hmod_eq.trans hk
    rw [← hwr]
    by_cases hrm : r < m
    · rw [hpow1 r hrm]; exact mem_union_left _ (mem_image.mpr ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
    · rw [show r = m + (r - m) by omega, hpow2 (r - m) (by omega)]
      exact mem_union_right _ (mem_image.mpr ⟨r - m + 1, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
  exact Finset.Subset.antisymm hsub2 hsub1

/-! ### Step 5: Uniform arc equidistribution (`arc_equidist`) -/

def pB {l r : ℕ} (z : Tor l) (A : Finset (Tor l)) : ℝ :=
  ((A ∩ boxSet l r z).card : ℝ) / ((boxSet l r z).card : ℝ)

def pV {l : ℕ} (A : Finset (Tor l)) : ℝ :=
  (A.card : ℝ) / (Vol l : ℝ)

lemma sum_indicator_boxSet {l r : ℕ} (hr : r ≤ l + 2) (x : Tor l) :
    ∑ z : Tor l, (if x ∈ boxSet l r z then (1 : ℝ) else 0) = ((r + 1 : ℝ) ^ 3) := by
  have hbij : (univ.filter fun z : Tor l => x ∈ boxSet l r z).card = (univ : Finset (Cube r)).card := by
    refine Finset.card_bij (fun z hz => (mem_image.mp (mem_filter.mp hz).2).choose)
      (fun _ _ => mem_univ _)
      (fun z1 hz1 z2 hz2 heq => by
        have h1 := (mem_image.mp (mem_filter.mp hz1).2).choose_spec.2
        have h2 := (mem_image.mp (mem_filter.mp hz2).2).choose_spec.2
        rw [heq] at h1
        funext i; exact add_right_cancel (congrFun (h1.trans h2.symm) i))
      (fun c _ => by
        let z : Tor l := fun i => x i - ((c i).val : ZMod (l + 3))
        have hmem : x ∈ boxSet l r z := mem_image.mpr ⟨c, mem_univ _, by
          funext i; change z i + ((c i).val : ZMod (l + 3)) = x i; simp [z]⟩
        refine ⟨z, mem_filter.mpr ⟨mem_univ _, hmem⟩, ?_⟩
        have hsp := (mem_image.mp hmem).choose_spec.2
        have he : boxEmbed l r z (mem_image.mp hmem).choose = boxEmbed l r z c := by
          rw [hsp]; funext i; change x i = z i + ((c i).val : ZMod (l + 3)); simp [z]
        exact boxEmbed_injective hr z he)
  rw [Finset.sum_boole, hbij, card_univ, card_cube]; push_cast; rfl

def arcErr {l r : ℕ} (z3 : Tor l) (π : Perm (Tor l)) : ℝ :=
  ∑ C ∈ univ.image (cycSet π),
    (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ C, ∑ x2 ∈ C,
      (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2

private lemma cycSet_disj3 {l : ℕ} (π : Perm (Tor l)) :
    Set.PairwiseDisjoint (univ.image (cycSet π) : Set (Finset (Tor l))) id := by
  intro C1 h1 C2 h2 hne
  obtain ⟨x1, _, rfl⟩ := mem_image.mp h1; obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
  refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
  have hs1 := (mem_cycSet π x1 y).mp hy1; have hs2 := (mem_cycSet π x2 y).mp hy2
  ext w; simp only [mem_cycSet]
  exact ⟨fun hw => hs2.trans (hs1.symm.trans hw), fun hw => hs1.trans (hs2.symm.trans hw)⟩

private lemma pB_mem_Icc {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) (A : Finset (Tor l)) :
    0 ≤ pB (r := r) z A ∧ pB (r := r) z A ≤ 1 := by
  have hBz : (0 : ℝ) < (boxSet l r z).card := by rw [card_boxSet hr z]; positivity
  exact ⟨by unfold pB; positivity,
    (div_le_one hBz).mpr (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)⟩

private lemma pV_mem_Icc {l : ℕ} (A : Finset (Tor l)) :
    0 ≤ pV A ∧ pV A ≤ 1 := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  exact ⟨by unfold pV; positivity,
    (div_le_one hVpos).mpr (by exact_mod_cast (Finset.card_le_univ A).trans_eq (card_tor l))⟩

private lemma sum_pB_eq_one {l r : ℕ} (hr : r ≤ l + 2) (π : Perm (Tor l)) (z : Tor l) :
    ∑ C ∈ univ.image (cycSet π), pB (r := r) z C = 1 := by
  have hBz : (0 : ℝ) < (boxSet l r z).card := by rw [card_boxSet hr z]; positivity
  unfold pB; rw [← Finset.sum_div, ← Nat.cast_sum]
  have hdj : Set.PairwiseDisjoint (univ.image (cycSet π) : Set (Finset (Tor l))) (fun C => C ∩ boxSet l r z) :=
    fun C1 h1 C2 h2 hne => (cycSet_disj3 π h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hb : (univ.image (cycSet π)).biUnion (fun C => C ∩ boxSet l r z) = boxSet l r z := by
    ext y; simp only [mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, _, hy⟩ => hy, fun hy => ⟨cycSet π y, mem_image_of_mem _ (mem_univ y),
      (mem_cycSet _ _ _).mpr SameCycle.rfl, hy⟩⟩
  rw [← Finset.card_biUnion hdj, hb, div_self hBz.ne']

private lemma sum_pV_eq_one {l : ℕ} (π : Perm (Tor l)) :
    ∑ C ∈ univ.image (cycSet π), pV C = 1 := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  unfold pV; rw [← Finset.sum_div, ← Nat.cast_sum]
  have hc : ∑ C ∈ univ.image (cycSet π), C.card = ((univ.image (cycSet π)).biUnion id).card :=
    (Finset.card_biUnion (cycSet_disj3 π)).symm
  have hun : (univ.image (cycSet π)).biUnion id = univ := by
    ext y; simp only [mem_biUnion, id_eq, mem_image, mem_univ, true_and, iff_true]
    exact ⟨cycSet π y, ⟨y, rfl⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
  rw [hc, hun, card_univ, card_tor l, div_self hVpos.ne']

private lemma avg_Z9Of_eq_zero {l r : ℕ} {β : ℝ} (z3 : Tor l) :
    av l β 0 (Z9Of (r := r) z3) = av l β 0 (Z9Of (r := r) 0) := by
  rw [← av_conj_torShift l β z3 (Z9Of (r := r) z3)]
  congr 1; funext π; dsimp only [Z9Of]
  let sh := Equiv.addLeft z3
  have hcyc_sh : ∀ x : Tor l, cycSet (sh.permCongr π) (sh x) = (cycSet π x).image sh := fun x => by
    ext y; simp only [mem_cycSet, mem_image]
    exact ⟨fun hsc => ⟨sh.symm y, (sameCycle_conj sh π x (sh.symm y)).mp (by simpa [sh.apply_symm_apply] using hsc), sh.apply_symm_apply y⟩,
      fun ⟨w, hw, hw'⟩ => hw' ▸ (sameCycle_conj sh π x w).mpr hw⟩
  have hbox_sh : boxSet l r z3 = (boxSet l r 0).image sh := by
    ext y; simp only [boxSet, mem_image, mem_univ, true_and, sh, Equiv.coe_addLeft]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨boxEmbed l r 0 x, ⟨x, rfl⟩, ?_⟩
      rw [← hx]; funext i; change z3 i + (0 + ((x i).val : ZMod (l + 3))) = z3 i + ((x i).val : ZMod (l + 3)); ring
    · rintro ⟨_, ⟨x, rfl⟩, hy⟩
      refine ⟨x, ?_⟩
      rw [← hy]; funext i; change z3 i + ((x i).val : ZMod (l + 3)) = z3 i + (0 + ((x i).val : ZMod (l + 3))); ring
  symm
  refine Finset.sum_bij (fun C _ => C.image sh)
    (fun C hC => by obtain ⟨x, _, rfl⟩ := mem_image.mp hC; exact mem_image.mpr ⟨sh x, mem_univ _, hcyc_sh x⟩)
    (fun C1 _ C2 _ heq => by
      ext x; constructor
      · intro hx; obtain ⟨y, hy, hxy⟩ := mem_image.mp (heq ▸ mem_image_of_mem sh hx); exact (sh.injective hxy) ▸ hy
      · intro hx; obtain ⟨y, hy, hxy⟩ := mem_image.mp (heq.symm ▸ mem_image_of_mem sh hx); exact (sh.injective hxy) ▸ hy)
    (fun C hC => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp hC
      exact ⟨cycSet π (sh.symm y), mem_image_of_mem _ (mem_univ _), by rw [← hcyc_sh, sh.apply_symm_apply]⟩)
    (fun C _ => by
      have hcard_inter : (C.image sh ∩ boxSet l r z3).card = (C ∩ boxSet l r 0).card := by
        rw [hbox_sh]; symm
        exact Finset.card_bij (fun x _ => sh x)
          (fun x hx => mem_inter.mpr ⟨mem_image_of_mem sh (mem_inter.mp hx).1, mem_image_of_mem sh (mem_inter.mp hx).2⟩)
          (fun _ _ _ _ he => sh.injective he)
          (fun y hy => by
            obtain ⟨x1, hx1, rfl⟩ := mem_image.mp (mem_inter.mp hy).1
            obtain ⟨x2, hx2, hx12⟩ := mem_image.mp (mem_inter.mp hy).2
            exact ⟨x1, mem_inter.mpr ⟨hx1, (sh.injective hx12) ▸ hx2⟩, rfl⟩)
      rw [hcard_inter, hbox_sh, Finset.card_image_of_injective _ sh.injective,
        Finset.card_image_of_injective _ sh.injective])

private lemma avgTwoSwap_nonneg {l r : ℕ} (F : Perm (Tor l) → ℝ) (hF : ∀ π, 0 ≤ F π) (π : Perm (Tor l)) :
    0 ≤ avgTwoSwap l r F π :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF _))

private lemma sum_injTuples_two {l : ℕ} (B : Finset (Tor l)) (F : Tor l → Tor l → ℝ) :
    ∑ f ∈ injTuples 2 B, F (f 0).1 (f 1).1 =
    ∑ x ∈ B, ∑ y ∈ B, if x ≠ y then F x y else 0 := by
  rw [← Finset.sum_product']
  rw [show ∑ p ∈ B ×ˢ B, (if p.1 ≠ p.2 then F p.1 p.2 else 0) =
      ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 ≠ p.2), F p.1 p.2 from (Finset.sum_filter _ _).symm]
  refine Finset.sum_bij (fun f _ => ((f 0).1, (f 1).1))
    (fun f hf => by
      have hi := (mem_filter.mp hf).2
      have hne : (f 0).1 ≠ (f 1).1 := fun h => absurd (hi (Subtype.ext h)) (by decide)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(f 0).2, (f 1).2⟩, hne⟩)
    (fun f1 _ f2 _ heq => by
      have h0 : (f1 0).1 = (f2 0).1 := congrArg Prod.fst heq
      have h1 : (f1 1).1 = (f2 1).1 := congrArg Prod.snd heq
      funext i; fin_cases i
      · exact Subtype.ext h0
      · exact Subtype.ext h1)
    (fun p hp => by
      obtain ⟨hmem, hne⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hmem
      let f : Fin 2 → B := fun i => if i = 0 then ⟨p.1, hx⟩ else ⟨p.2, hy⟩
      have hfinj : Function.Injective f := fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [f]
      exact ⟨f, mem_filter.mpr ⟨mem_univ _, hfinj⟩, by simp [f]⟩)
    (fun _ _ => rfl)

private lemma abs_pV_sub_pB_le_sqrt_Z9Of {l r : ℕ} (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π)) (z : Tor l) :
    |pV D - pB (r := r) z D| ≤ Real.sqrt (Z9Of (r := r) z π) := by
  rw [abs_sub_comm]
  have hsq : (pB (r := r) z D - pV D) ^ 2 ≤ Z9Of (r := r) z π :=
    Finset.single_le_sum (s := univ.image (cycSet π))
      (f := fun C => (pB (r := r) z C - pV C) ^ 2) (fun _ _ => sq_nonneg _) hD_mem
  exact Real.le_sqrt_of_sq_le ((sq_abs _).trans_le hsq)

private lemma box_swap_id {l r : ℕ} (hr_le : r ≤ l + 2) (C : Finset (Tor l)) (f : Tor l → ℝ) :
    (Vol l : ℝ)⁻¹ * ∑ z : Tor l, ((boxSet l r z).card : ℝ)⁻¹ * ∑ x ∈ C ∩ boxSet l r z, f x =
    (Vol l : ℝ)⁻¹ * ∑ x ∈ C, f x := by
  have hBpos : (0 : ℝ) < (r + 1 : ℝ) ^ 3 := by positivity
  have hrew : ∀ z : Tor l, ((boxSet l r z).card : ℝ)⁻¹ * ∑ x ∈ C ∩ boxSet l r z, f x =
      ((r + 1 : ℝ) ^ 3)⁻¹ * ∑ x ∈ C, if x ∈ boxSet l r z then f x else 0 := fun z => by
    rw [card_boxSet hr_le z, ← Finset.sum_filter, Finset.filter_mem_eq_inter]; push_cast; rfl
  simp_rw [hrew, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : ∑ x ∈ C, ∑ z : Tor l, (if x ∈ boxSet l r z then f x else 0) =
      ((r + 1 : ℝ) ^ 3) * ∑ x ∈ C, f x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ z : Tor l, (if x ∈ boxSet l r z then f x else 0)
        = (∑ z : Tor l, if x ∈ boxSet l r z then (1 : ℝ) else 0) * f x := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      _ = ((r + 1 : ℝ) ^ 3) * f x := by rw [sum_indicator_boxSet hr_le x]
  rw [hsum]
  field_simp

private lemma arc_diff1_inner_bd {l r : ℕ} (hr_le : r ≤ l + 2)
    (g : Tor l → Tor l → ℝ) (hg_01 : ∀ x1 x2, 0 ≤ g x1 x2 ∧ g x1 x2 ≤ 1)
    (C : Finset (Tor l)) (z1 : Tor l) :
    let inner := ((boxSet l r z1).card : ℝ)⁻¹ * ∑ x1 ∈ C ∩ boxSet l r z1,
      (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2
    0 ≤ inner ∧ inner ≤ pB (r := r) z1 C := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x2 _ => (hg_01 _ x2).1))), ?_⟩
  calc _ ≤ ((boxSet l r z1).card : ℝ)⁻¹ * ∑ _x1 ∈ C ∩ boxSet l r z1,
          (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ _x2 ∈ C ∩ boxSet l r z2, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x2 _ => (hg_01 _ x2).2)
              (by positivity)) (by positivity)) (by positivity)
    _ ≤ ((boxSet l r z1).card : ℝ)⁻¹ * ∑ _x1 ∈ C ∩ boxSet l r z1, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ?_) (by positivity)
        calc _ ≤ (Vol l : ℝ)⁻¹ * ∑ _z2 : Tor l, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z2 _ => by
                have hBz2 : (0 : ℝ) < (boxSet l r z2).card := by rw [card_boxSet hr_le z2]; positivity
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_eq_div, div_le_one hBz2]
                exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (by positivity)
          _ = 1 := by rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hVpos.ne']
    _ = pB (r := r) z1 C := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, pB, div_eq_inv_mul]

private lemma arc_diff1_step2 {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π)) :
    ∑ C ∈ (univ.image (cycSet π)).erase D,
      (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, |pV D - pB (r := r) z1 D| * pB (r := r) z1 C ≤
    (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π) := by
  simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ => ?_) (by positivity)
  rw [← Finset.mul_sum]
  have hsumC : ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z1 C ≤ 1 := by
    rw [← sum_pB_eq_one hr_le π z1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => (pB_mem_Icc hr_le z1 _).1
  have habs := abs_pV_sub_pB_le_sqrt_Z9Of (r := r) π D hD_mem z1
  exact (mul_le_mul habs hsumC (Finset.sum_nonneg fun _ _ => (pB_mem_Icc hr_le z1 _).1)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

private lemma arc_diff1_core {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π))
    (inner : Finset (Tor l) → Tor l → ℝ)
    (hinner_bd : ∀ C z1, 0 ≤ inner C z1 ∧ inner C z1 ≤ pB (r := r) z1 C) :
    (pV D) ^ 2 * ∑ C ∈ (univ.image (cycSet π)).erase D, (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, inner C z1 -
    pV D * ∑ C ∈ (univ.image (cycSet π)).erase D, (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * inner C z1 ≤
    (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π) := by
  have hpV_01 := pV_mem_Icc D
  have hstep1 : ∑ C ∈ (univ.image (cycSet π)).erase D,
      ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, inner C z1) * pV D -
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * inner C z1 ≤
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, |pV D - pB (r := r) z1 D| * pB (r := r) z1 C := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun C _ => ?_
    have heqC : ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, inner C z1) * pV D -
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * inner C z1 =
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (pV D - pB (r := r) z1 D) * inner C z1 := by
      have h1 : ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, inner C z1) * pV D =
          (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pV D * inner C z1 := by
        rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heqC]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ =>
      mul_le_mul (le_abs_self _) (hinner_bd C z1).2 (hinner_bd C z1).1 (abs_nonneg _)) (by positivity)
  have hstep2 := arc_diff1_step2 (r := r) hr_le π D hD_mem
  have hnn : 0 ≤ ∑ C ∈ (univ.image (cycSet π)).erase D,
      (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, |pV D - pB (r := r) z1 D| * pB (r := r) z1 C :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pB_mem_Icc hr_le _ _).1)
  have hrew : (pV D) ^ 2 * ∑ C ∈ (univ.image (cycSet π)).erase D, (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, inner C z1 -
      pV D * ∑ C ∈ (univ.image (cycSet π)).erase D, (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * inner C z1 =
      pV D * (∑ C ∈ (univ.image (cycSet π)).erase D, ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, inner C z1) * pV D -
        ∑ C ∈ (univ.image (cycSet π)).erase D, (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * inner C z1) := by
    rw [← Finset.sum_mul]; ring
  calc _ = pV D * (∑ C ∈ (univ.image (cycSet π)).erase D, ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, inner C z1) * pV D -
          ∑ C ∈ (univ.image (cycSet π)).erase D, (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * inner C z1) := hrew
    _ ≤ pV D * ∑ C ∈ (univ.image (cycSet π)).erase D,
          (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, |pV D - pB (r := r) z1 D| * pB (r := r) z1 C :=
        mul_le_mul_of_nonneg_left hstep1 hpV_01.1
    _ ≤ 1 * ∑ C ∈ (univ.image (cycSet π)).erase D,
          (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, |pV D - pB (r := r) z1 D| * pB (r := r) z1 C :=
        mul_le_mul_of_nonneg_right hpV_01.2 hnn
    _ ≤ _ := by rw [one_mul]; exact hstep2

private lemma arc_diff1_le {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π))
    (g : Tor l → Tor l → ℝ) (hg_01 : ∀ x1 x2, 0 ≤ g x1 x2 ∧ g x1 x2 ≤ 1) :
    (pV D) ^ 2 * ∑ C ∈ (univ.image (cycSet π)).erase D,
      ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, ((boxSet l r z1).card : ℝ)⁻¹ * ∑ x1 ∈ C ∩ boxSet l r z1,
        (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) -
    pV D * ∑ C ∈ (univ.image (cycSet π)).erase D,
      ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) ≤
    (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π) := by
  have hres := arc_diff1_core (r := r) hr_le π D hD_mem
    (fun C z1 => ((boxSet l r z1).card : ℝ)⁻¹ * ∑ x1 ∈ C ∩ boxSet l r z1,
      (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2)
    (fun C z1 => arc_diff1_inner_bd hr_le g hg_01 C z1)
  have hrew : ∀ C : Finset (Tor l),
      ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 =
      ∑ z1 : Tor l, pB (r := r) z1 D * (((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) :=
    fun C => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [hrew]; exact hres

private lemma arc_diff2_le {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π))
    (g : Tor l → Tor l → ℝ) (hg_01 : ∀ x1 x2, 0 ≤ g x1 x2 ∧ g x1 x2 ≤ 1) :
    pV D * ∑ C ∈ (univ.image (cycSet π)).erase D,
      ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) -
    ∑ C ∈ (univ.image (cycSet π)).erase D,
      ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) ≤
    (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, Real.sqrt (Z9Of (r := r) z2 π) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hC_step : ∀ C ∈ (univ.image (cycSet π)).erase D,
      pV D * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) -
      (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 ≤
      (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, |pV D - pB (r := r) z2 D| * pB (r := r) z2 C := fun C _ => by
    let R := (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, |pV D - pB (r := r) z2 D| * pB (r := r) z2 C
    have hR_nn : 0 ≤ R := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pB_mem_Icc hr_le _ _).1)
    have hpt_x1 : ∀ x1 : Tor l,
        pV D * ((Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) -
        (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 ≤ R :=
      fun x1 => by
        have heq : pV D * ((Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) -
            (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 =
            (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, (pV D - pB (r := r) z2 D) *
              (((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) := by
          rw [← mul_assoc, mul_comm (pV D) (Vol l : ℝ)⁻¹, mul_assoc, ← mul_sub,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z2 _ => ?_) (by positivity)
        have hgl : ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 ≤ pB (r := r) z2 C := by
          calc _ ≤ ((boxSet l r z2).card : ℝ)⁻¹ * ∑ _x2 ∈ C ∩ boxSet l r z2, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x2 _ => (hg_01 x1 x2).2) (by positivity)
            _ = pB (r := r) z2 C := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, pB, div_eq_inv_mul]
        have hgn : 0 ≤ ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun x2 _ => (hg_01 x1 x2).1)
        exact mul_le_mul (le_abs_self _) hgl hgn (abs_nonneg _)
    have heqC : pV D * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
          ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
            ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) -
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
          ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
            pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 =
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
          ∑ x1 ∈ C ∩ boxSet l r z1,
            (pV D * ((Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) -
             (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) := by
      have h1 : pV D * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
            ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
              ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) =
          (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
            ∑ x1 ∈ C ∩ boxSet l r z1, pV D * ((Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
              ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) := by
        rw [← mul_assoc, mul_comm (pV D) (Vol l : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun z1 _ => ?_
        rw [← mul_assoc, mul_comm (pV D), mul_assoc, Finset.mul_sum]
      rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun z1 _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [heqC]
    calc (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, _
        ≤ (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
            ∑ _x1 ∈ C ∩ boxSet l r z1, R :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x1 _ => hpt_x1 x1)
              (mul_nonneg (pB_mem_Icc hr_le z1 D).1 (by positivity))) (by positivity)
      _ ≤ (Vol l : ℝ)⁻¹ * ∑ _z1 : Tor l, R :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ => by
            rw [Finset.sum_const, nsmul_eq_mul]
            have h1 : pB (r := r) z1 D ≤ 1 := (pB_mem_Icc hr_le z1 D).2
            have h2 : pB (r := r) z1 C ≤ 1 := (pB_mem_Icc hr_le z1 C).2
            calc pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ * (((C ∩ boxSet l r z1).card : ℝ) * R)
                = pB (r := r) z1 D * pB (r := r) z1 C * R := by rw [pB, pB, div_eq_inv_mul, div_eq_inv_mul]; ring
              _ ≤ 1 * 1 * R := mul_le_mul_of_nonneg_right
                  (mul_le_mul h1 h2 (pB_mem_Icc hr_le z1 C).1 zero_le_one) hR_nn
              _ = R := by ring) (by positivity)
      _ = R := by rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, inv_mul_cancel_left₀ hVpos.ne']
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ C ∈ (univ.image (cycSet π)).erase D,
        (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, |pV D - pB (r := r) z2 D| * pB (r := r) z2 C :=
        Finset.sum_le_sum hC_step
    _ = (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, |pV D - pB (r := r) z2 D| *
          ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z2 C := by
        simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, Real.sqrt (Z9Of (r := r) z2 π) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z2 _ => ?_) (by positivity)
        have hsumC : ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z2 C ≤ 1 := by
          rw [← sum_pB_eq_one hr_le π z2]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => (pB_mem_Icc hr_le z2 _).1
        have habs := abs_pV_sub_pB_le_sqrt_Z9Of (r := r) π D hD_mem z2
        exact (mul_le_mul habs hsumC (Finset.sum_nonneg fun _ _ => (pB_mem_Icc hr_le z2 _).1)
          (Real.sqrt_nonneg _)).trans_eq (mul_one _)

private lemma arc_part1_le {l r : ℕ} (hr_le : r ≤ l + 2) (hr2 : 2 ≤ r) (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π)) (z1 z2 z3 : Tor l) :
    ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
    ∑ C ∈ (univ.image (cycSet π)).erase D,
      ∑ x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
        ∑ x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2,
          (if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0) ≤
    ((injTuples 2 (boxSet l r z1)).card : ℝ)⁻¹ *
      ∑ f1 ∈ (injTuples 2 (boxSet l r z1)).attach,
        ((injTuples 2 (boxSet l r z2)).card : ℝ)⁻¹ *
          ∑ f2 ∈ (injTuples 2 (boxSet l r z2)).attach,
            Z9Of (r := r) z3 ((π * Equiv.swap (f1.1 0).1 (f1.1 1).1) * Equiv.swap (f2.1 0).1 (f2.1 1).1) := by
  have hinv_le : ∀ z : Tor l, ((boxSet l r z).card : ℝ)⁻¹ ^ 2 ≤ ((injTuples 2 (boxSet l r z)).card : ℝ)⁻¹ := fun z => by
    have hle : (injTuples 2 (boxSet l r z)).card ≤ (boxSet l r z).card ^ 2 := by
      have := Finset.card_le_univ (injTuples 2 (boxSet l r z))
      simpa [Fintype.card_fun, Fintype.card_fin] using this
    have hpos : 0 < (injTuples 2 (boxSet l r z)).card := by
      rw [card_injTuples, card_boxSet hr_le z]
      exact Nat.descFactorial_pos.mpr (by nlinarith [sq_nonneg (r + 1)])
    rw [inv_pow]; exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hle)
  have hZ9_nn : ∀ ρ, 0 ≤ Z9Of (r := r) z3 ρ := fun ρ => (Z9Of_mem_Icc hr_le z3 ρ).1
  have hsw_f : ∑ f1 ∈ injTuples 2 (boxSet l r z1), ∑ f2 ∈ injTuples 2 (boxSet l r z2),
        Z9Of (r := r) z3 ((π * Equiv.swap (f1 0).1 (f1 1).1) * Equiv.swap (f2 0).1 (f2 1).1) =
      ∑ x1 ∈ boxSet l r z1, ∑ y1 ∈ boxSet l r z1,
        ∑ x2 ∈ boxSet l r z2, ∑ y2 ∈ boxSet l r z2,
          if x1 ≠ y1 ∧ x2 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0 := by
    rw [sum_injTuples_two (boxSet l r z1) (fun x1 y1 => ∑ f2 ∈ injTuples 2 (boxSet l r z2),
      Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap (f2 0).1 (f2 1).1))]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
    by_cases h12 : x1 ≠ y1
    · rw [ite_eq_left h12]
      rw [sum_injTuples_two (boxSet l r z2) (fun x2 y2 =>
        Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2))]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ => by simp [h12]
    · simp [h12]
  have hpair_le : ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
          ∑ x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2,
            (if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0) ≤
      ∑ f1 ∈ injTuples 2 (boxSet l r z1), ∑ f2 ∈ injTuples 2 (boxSet l r z2),
        Z9Of (r := r) z3 ((π * Equiv.swap (f1 0).1 (f1 1).1) * Equiv.swap (f2 0).1 (f2 1).1) := by
    rw [hsw_f]
    have hstep_C : ∀ C ∈ (univ.image (cycSet π)).erase D,
        ∑ x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
          ∑ x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2,
            (if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0) ≤
        ∑ x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ boxSet l r z1,
          ∑ x2 ∈ boxSet l r z2, ∑ y2 ∈ boxSet l r z2,
            if x1 ≠ y1 ∧ x2 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0 :=
      fun C hC => Finset.sum_le_sum fun x1 hx1 => by
        refine (Finset.sum_le_sum fun y1 hy1 => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
              split_ifs
              · exact hZ9_nn _
              · exact le_rfl)
        have hne1 : x1 ≠ y1 := fun he => (mem_erase.mp hC).1 (by
          by_contra hne
          exact (Finset.not_disjoint_iff.mpr ⟨x1, (mem_inter.mp hx1).1, he ▸ (mem_inter.mp hy1).1⟩)
            (cycSet_disj3 π (mem_erase.mp hC).2 hD_mem hne))
        refine (Finset.sum_le_sum fun x2 hx2 => Finset.sum_le_sum fun y2 hy2 => ?_).trans
          ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => by split_ifs; exact hZ9_nn _; exact le_rfl).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hZ9_nn _; exact le_rfl))
        have hne2 : x2 ≠ y2 := fun he => (mem_erase.mp hC).1 (by
          by_contra hne
          exact (Finset.not_disjoint_iff.mpr ⟨x2, (mem_inter.mp hx2).1, he ▸ (mem_inter.mp hy2).1⟩)
            (cycSet_disj3 π (mem_erase.mp hC).2 hD_mem hne))
        by_cases hxy : x1 ≠ x2 ∧ y1 ≠ y2
        · rw [ite_eq_left hxy, ite_eq_left ⟨hne1, hne2⟩]
        · rw [ite_eq_right hxy, ite_eq_left ⟨hne1, hne2⟩]; exact hZ9_nn _
    calc _ ≤ ∑ C ∈ (univ.image (cycSet π)).erase D,
          ∑ x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ boxSet l r z1, ∑ x2 ∈ boxSet l r z2, ∑ y2 ∈ boxSet l r z2, _ :=
          Finset.sum_le_sum hstep_C
      _ = ∑ x1 ∈ ((univ.image (cycSet π)).erase D).biUnion (fun C => C ∩ boxSet l r z1),
          ∑ y1 ∈ boxSet l r z1, ∑ x2 ∈ boxSet l r z2, ∑ y2 ∈ boxSet l r z2, _ := by
          rw [Finset.sum_biUnion]
          intro C1 h1 C2 h2 hne
          exact (cycSet_disj3 π (mem_erase.mp h1).2 (mem_erase.mp h2).2 hne).mono
            Finset.inter_subset_left Finset.inter_subset_left
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs; exact hZ9_nn _; exact le_rfl
  have hrhs_eq : ((injTuples 2 (boxSet l r z1)).card : ℝ)⁻¹ *
      ∑ f1 ∈ (injTuples 2 (boxSet l r z1)).attach,
        ((injTuples 2 (boxSet l r z2)).card : ℝ)⁻¹ *
          ∑ f2 ∈ (injTuples 2 (boxSet l r z2)).attach,
            Z9Of (r := r) z3 ((π * Equiv.swap (f1.1 0).1 (f1.1 1).1) * Equiv.swap (f2.1 0).1 (f2.1 1).1) =
      ((injTuples 2 (boxSet l r z1)).card : ℝ)⁻¹ * ((injTuples 2 (boxSet l r z2)).card : ℝ)⁻¹ *
        ∑ f1 ∈ injTuples 2 (boxSet l r z1), ∑ f2 ∈ injTuples 2 (boxSet l r z2),
          Z9Of (r := r) z3 ((π * Equiv.swap (f1 0).1 (f1 1).1) * Equiv.swap (f2 0).1 (f2 1).1) := by
    rw [Finset.sum_attach (injTuples 2 (boxSet l r z1)) (fun f1 =>
      ((injTuples 2 (boxSet l r z2)).card : ℝ)⁻¹ * ∑ f2 ∈ (injTuples 2 (boxSet l r z2)).attach,
        Z9Of (r := r) z3 ((π * Equiv.swap (f1 0).1 (f1 1).1) * Equiv.swap (f2.1 0).1 (f2.1 1).1)),
      ← Finset.mul_sum, ← mul_assoc]
    exact congrArg (((injTuples 2 (boxSet l r z1)).card : ℝ)⁻¹ * ((injTuples 2 (boxSet l r z2)).card : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun f1 _ => Finset.sum_attach (injTuples 2 (boxSet l r z2)) (fun f2 =>
        Z9Of (r := r) z3 ((π * Equiv.swap (f1 0).1 (f1 1).1) * Equiv.swap (f2 0).1 (f2 1).1)))
  rw [hrhs_eq]
  exact mul_le_mul (mul_le_mul (hinv_le z1) (hinv_le z2) (by positivity) (by positivity)) hpair_le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hZ9_nn _; exact le_rfl)
    (by positivity)

private lemma arc_part2_le {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l)) (D : Finset (Tor l)) :
    (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
      ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ _x1 ∈ C ∩ boxSet l r z1, ∑ _y1 ∈ D ∩ boxSet l r z1,
          ∑ _x2 ∈ C ∩ boxSet l r z2, ∑ _y2 ∈ D ∩ boxSet l r z2, (1 : ℝ) ≤ (pV D) ^ 2 := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hinner : ∀ z1 z2 : Tor l,
      ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ _x1 ∈ C ∩ boxSet l r z1, ∑ _y1 ∈ D ∩ boxSet l r z1,
          ∑ _x2 ∈ C ∩ boxSet l r z2, ∑ _y2 ∈ D ∩ boxSet l r z2, (1 : ℝ) ≤
      pB (r := r) z1 D * pB (r := r) z2 D := fun z1 z2 => by
    have he : ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
        ∑ C ∈ (univ.image (cycSet π)).erase D,
          ∑ _x1 ∈ C ∩ boxSet l r z1, ∑ _y1 ∈ D ∩ boxSet l r z1,
            ∑ _x2 ∈ C ∩ boxSet l r z2, ∑ _y2 ∈ D ∩ boxSet l r z2, (1 : ℝ) =
        pB (r := r) z1 D * pB (r := r) z2 D *
        ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z1 C * pB (r := r) z2 C := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, pB, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    have hs : ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z1 C * pB (r := r) z2 C ≤ 1 := by
      calc _ ≤ ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z1 C * 1 :=
            Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left
              (pB_mem_Icc hr_le z2 C).2 (pB_mem_Icc hr_le z1 C).1
        _ ≤ ∑ C ∈ univ.image (cycSet π), pB (r := r) z1 C := by
            simp_rw [mul_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => (pB_mem_Icc hr_le z1 _).1
        _ = 1 := sum_pB_eq_one hr_le π z1
    exact (mul_le_mul_of_nonneg_left hs (mul_nonneg (pB_mem_Icc hr_le z1 D).1 (pB_mem_Icc hr_le z2 D).1)).trans_eq
      (mul_one _)
  have havg_pB : (Vol l : ℝ)⁻¹ * ∑ z : Tor l, pB (r := r) z D = pV D := by
    have : ∀ z : Tor l, pB (r := r) z D =
        ((r + 1 : ℝ) ^ 3)⁻¹ * ∑ y ∈ D, if y ∈ boxSet l r z then (1 : ℝ) else 0 := fun z => by
      rw [pB, card_boxSet hr_le z, div_eq_inv_mul]; push_cast
      congr 1; rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
    simp_rw [this, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [sum_indicator_boxSet hr_le]
    rw [Finset.sum_const, nsmul_eq_mul]; unfold pV; field_simp
  calc _ ≤ (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
        pB (r := r) z1 D * pB (r := r) z2 D :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z2 _ => hinner z1 z2) (by positivity))
          (by positivity)
    _ = ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D) *
        ((Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, pB (r := r) z2 D) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
    _ = (pV D) ^ 2 := by rw [havg_pB, sq]

private lemma arc_part3_le {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l)) (D : Finset (Tor l)) :
    (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
      ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ _x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
          ∑ _x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2,
            (if y1 = y2 then (1 : ℝ) else 0) ≤
    2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hinner : ∀ z1 z2 : Tor l,
      ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ _x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
          ∑ _x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2,
            (if y1 = y2 then (1 : ℝ) else 0) ≤
      ((r + 1 : ℝ) ^ 3)⁻¹ ^ 2 *
        ∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) := by
    intro z1 z2
    have hy_sum : ∑ y1 ∈ D ∩ boxSet l r z1, ∑ y2 ∈ D ∩ boxSet l r z2, (if y1 = y2 then (1 : ℝ) else 0) =
        ∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) := by
      have h1 : ∀ y1 ∈ D ∩ boxSet l r z1,
          ∑ y2 ∈ D ∩ boxSet l r z2, (if y1 = y2 then (1 : ℝ) else 0) =
          if y1 ∈ boxSet l r z2 then 1 else 0 := fun y1 hy1 => by
        by_cases h2 : y1 ∈ boxSet l r z2
        · rw [ite_eq_left h2, Finset.sum_eq_single y1 (fun y2 _ hne => ite_eq_right hne.symm)
            (fun hn => (hn (mem_inter.mpr ⟨(mem_inter.mp hy1).1, h2⟩)).elim), ite_eq_left rfl]
        · rw [ite_eq_right h2]
          exact Finset.sum_eq_zero fun y2 hy2 => ite_eq_right (fun (he : y1 = y2) => h2 (he ▸ (mem_inter.mp hy2).2))
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
      have h2 : ∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) =
          ∑ y ∈ D, if y ∈ boxSet l r z1 ∧ y ∈ boxSet l r z2 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun y _ => by
          by_cases a : y ∈ boxSet l r z1 <;> by_cases b : y ∈ boxSet l r z2 <;> simp [a, b]
      rw [h2, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext y; simp
    have hfact : ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ _x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
          ∑ _x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2, (if y1 = y2 then (1 : ℝ) else 0) =
        (∑ C ∈ (univ.image (cycSet π)).erase D,
          ((C ∩ boxSet l r z1).card : ℝ) * ((C ∩ boxSet l r z2).card : ℝ)) *
        (∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun C _ => ?_
      simp_rw [Finset.sum_comm (s := D ∩ boxSet l r z1) (t := C ∩ boxSet l r z2)]
      simp only [Finset.sum_const, nsmul_eq_mul]; rw [hy_sum]; ring
    rw [hfact, card_boxSet hr_le z1, card_boxSet hr_le z2]; push_cast
    have hC_le1 : ((r + 1 : ℝ) ^ 3)⁻¹ * ((r + 1 : ℝ) ^ 3)⁻¹ *
        ∑ C ∈ (univ.image (cycSet π)).erase D,
          ((C ∩ boxSet l r z1).card : ℝ) * ((C ∩ boxSet l r z2).card : ℝ) ≤ 1 := by
      rw [Finset.mul_sum]
      calc _ = ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z1 C * pB (r := r) z2 C :=
            Finset.sum_congr rfl fun C _ => by simp [pB, card_boxSet hr_le z1, card_boxSet hr_le z2]; ring
        _ ≤ ∑ C ∈ (univ.image (cycSet π)).erase D, pB (r := r) z1 C * 1 :=
            Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left
              (pB_mem_Icc hr_le z2 C).2 (pB_mem_Icc hr_le z1 C).1
        _ ≤ ∑ C ∈ univ.image (cycSet π), pB (r := r) z1 C := by
            simp_rw [mul_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => (pB_mem_Icc hr_le z1 _).1
        _ = 1 := sum_pB_eq_one hr_le π z1
    have hy_nn : 0 ≤ ∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    have hrew : ((r + 1 : ℝ) ^ 3)⁻¹ ^ 2 * ((r + 1 : ℝ) ^ 3)⁻¹ ^ 2 *
        ((∑ C ∈ (univ.image (cycSet π)).erase D, ((C ∩ boxSet l r z1).card : ℝ) * ((C ∩ boxSet l r z2).card : ℝ)) *
          (∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0))) =
        (((r + 1 : ℝ) ^ 3)⁻¹ * ((r + 1 : ℝ) ^ 3)⁻¹ *
          ∑ C ∈ (univ.image (cycSet π)).erase D, ((C ∩ boxSet l r z1).card : ℝ) * ((C ∩ boxSet l r z2).card : ℝ)) *
        (((r + 1 : ℝ) ^ 3)⁻¹ ^ 2 *
          ∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0)) := by ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hC_le1 (mul_nonneg (by positivity) hy_nn)).trans_eq (one_mul _)
  calc _ ≤ (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
        ((r + 1 : ℝ) ^ 3)⁻¹ ^ 2 *
          ∑ y ∈ D, (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z2 _ => hinner z1 z2) (by positivity))
          (by positivity)
    _ = (Vol l : ℝ)⁻¹ ^ 2 * ((r + 1 : ℝ) ^ 3)⁻¹ ^ 2 *
        ∑ y ∈ D, (∑ z1 : Tor l, if y ∈ boxSet l r z1 then (1 : ℝ) else 0) *
          (∑ z2 : Tor l, if y ∈ boxSet l r z2 then (1 : ℝ) else 0) := by
        have h2 : ∑ z1 : Tor l, ∑ z2 : Tor l, ∑ y ∈ D,
            (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) =
            ∑ y ∈ D, (∑ z1 : Tor l, if y ∈ boxSet l r z1 then (1 : ℝ) else 0) *
              (∑ z2 : Tor l, if y ∈ boxSet l r z2 then (1 : ℝ) else 0) := by
          calc _ = ∑ z1 : Tor l, ∑ y ∈ D, ∑ z2 : Tor l,
                (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y ∈ D, ∑ z1 : Tor l, ∑ z2 : Tor l,
                (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) :=
                Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        calc _ = (Vol l : ℝ)⁻¹ ^ 2 * ((r + 1 : ℝ) ^ 3)⁻¹ ^ 2 *
              ∑ z1 : Tor l, ∑ z2 : Tor l, ∑ y ∈ D,
                (if y ∈ boxSet l r z1 then (1 : ℝ) else 0) * (if y ∈ boxSet l r z2 then (1 : ℝ) else 0) := by
              simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [h2]
    _ = pV D / (Vol l : ℝ) := by
        simp_rw [sum_indicator_boxSet hr_le]; rw [Finset.sum_const, nsmul_eq_mul]; unfold pV; field_simp
    _ ≤ 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) := by
        have hpV1 : pV D ≤ 1 := (pV_mem_Icc D).2
        have hBge1 : (1 : ℝ) ≤ (r + 1 : ℝ) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
        exact div_le_div_of_nonneg_right (by linarith) hVpos.le

private lemma arc_pt_swap_le {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π)) (z3 : Tor l)
    (C : Finset (Tor l)) (hC : C ∈ (univ.image (cycSet π)).erase D)
    {x1 y1 x2 y2 : Tor l} (hx1 : x1 ∈ C) (hy1 : y1 ∈ D) (hx2 : x2 ∈ C) (hy2 : y2 ∈ D) :
    (if x1 ≠ x2 then (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 else 0) ≤
    (2 * (if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0) +
     (4 * Z9Of (r := r) z3 π + 16 * (pV D) ^ 2)) +
    (if y1 = y2 then (1 : ℝ) else 0) := by
  by_cases hyeq : y1 = y2
  · rw [ite_eq_left hyeq]
    have hg1 : (if x1 ≠ x2 then (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 else 0) ≤ 1 := by
      split_ifs
      · have hb := pB_mem_Icc hr_le z3 (arc π x1 x2); have hv := pV_mem_Icc (arc π x1 x2); nlinarith
      · exact zero_le_one
    have hnn : 0 ≤ (if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0) := by
      split_ifs
      · exact (Z9Of_mem_Icc hr_le z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2)).1
      · exact le_rfl
    linarith [(Z9Of_mem_Icc hr_le z3 π).1, sq_nonneg (pV D)]
  · rw [ite_eq_right hyeq, add_zero]
    by_cases hxeq : x1 = x2
    · simp only [hxeq, ne_eq, not_true_eq_false, ite_false, false_and, mul_zero, zero_add]
      linarith [(Z9Of_mem_Icc hr_le z3 π).1, sq_nonneg (pV D)]
    · rw [ite_eq_left hxeq, ite_eq_left ⟨hxeq, hyeq⟩]
      have hC_ne : C ≠ D := (mem_erase.mp hC).1
      obtain ⟨cx, _, hcx⟩ := mem_image.mp (mem_erase.mp hC).2
      obtain ⟨cy, _, hcy⟩ := mem_image.mp hD_mem
      rw [← hcx] at hx1 hx2; rw [← hcy] at hy1 hy2
      have hscC : π.SameCycle x1 x2 := ((mem_cycSet π cx x1).mp hx1).symm.trans ((mem_cycSet π cx x2).mp hx2)
      have hscD : π.SameCycle y2 y1 := ((mem_cycSet π cy y2).mp hy2).symm.trans ((mem_cycSet π cy y1).mp hy1)
      have hdist : ¬π.SameCycle x1 y1 := fun h => hC_ne (by
        have hs1 := (mem_cycSet π cx x1).mp hx1; have hs2 := (mem_cycSet π cy y1).mp hy1
        rw [← hcx, ← hcy]; ext w; simp only [mem_cycSet]
        exact ⟨fun hw => hs2.trans (h.symm.trans (hs1.symm.trans hw)),
          fun hw => hs1.trans (h.trans (hs2.symm.trans hw))⟩)
      set ρ := (π * Equiv.swap x1 y1) * Equiv.swap x2 y2
      have hcyc := cycSet_double_swap_eq π hscC hscD hdist hxeq hyeq
      have hdisj_AB : Disjoint (arc π x1 x2) (arc π y2 y1) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 => hdist
          (((mem_cycSet π x1 w).mp (arc_subset_cycSet π x1 x2 hw1)).trans
           (((mem_cycSet π y2 w).mp (arc_subset_cycSet π y2 y1 hw2)).symm.trans hscD))
      have hmem_ρ : arc π x1 x2 ∪ arc π y2 y1 ∈ univ.image (cycSet ρ) :=
        hcyc ▸ mem_image_of_mem _ (mem_univ (π x1))
      have hz_ρ : (pB (r := r) z3 (arc π x1 x2 ∪ arc π y2 y1) - pV (arc π x1 x2 ∪ arc π y2 y1)) ^ 2 ≤
          Z9Of (r := r) z3 ρ :=
        Finset.single_le_sum (s := univ.image (cycSet ρ))
          (f := fun C => (pB (r := r) z3 C - pV C) ^ 2) (fun _ _ => sq_nonneg _) hmem_ρ
      have hpB_add : pB (r := r) z3 (arc π x1 x2 ∪ arc π y2 y1) =
          pB (r := r) z3 (arc π x1 x2) + pB (r := r) z3 (arc π y2 y1) := by
        unfold pB
        rw [Finset.union_inter_distrib_right,
          Finset.card_union_of_disjoint (hdisj_AB.mono Finset.inter_subset_left Finset.inter_subset_left),
          Nat.cast_add, add_div]
      have hpV_add : pV (arc π x1 x2 ∪ arc π y2 y1) = pV (arc π x1 x2) + pV (arc π y2 y1) := by
        unfold pV; rw [Finset.card_union_of_disjoint hdisj_AB, Nat.cast_add, add_div]
      have hBsub : arc π y2 y1 ⊆ D := fun w hw => by
        rw [← hcy]
        exact (mem_cycSet π cy w).mpr (((mem_cycSet π cy y2).mp hy2).trans
          ((mem_cycSet π y2 w).mp (arc_subset_cycSet π y2 y1 hw)))
      have hpB_B : 0 ≤ pB (r := r) z3 (arc π y2 y1) ∧ pB (r := r) z3 (arc π y2 y1) ≤ pB (r := r) z3 D :=
        ⟨(pB_mem_Icc hr_le z3 _).1, div_le_div_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hBsub)) (by positivity)⟩
      have hpV_B : 0 ≤ pV (arc π y2 y1) ∧ pV (arc π y2 y1) ≤ pV D :=
        ⟨(pV_mem_Icc _).1, div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hBsub) (by positivity)⟩
      have hz_D : (pB (r := r) z3 D - pV D) ^ 2 ≤ Z9Of (r := r) z3 π :=
        Finset.single_le_sum (s := univ.image (cycSet π))
          (f := fun C => (pB (r := r) z3 C - pV C) ^ 2) (fun _ _ => sq_nonneg _) hD_mem
      set u := pB (r := r) z3 (arc π x1 x2 ∪ arc π y2 y1) - pV (arc π x1 x2 ∪ arc π y2 y1)
      set v := pB (r := r) z3 (arc π y2 y1) - pV (arc π y2 y1)
      have hu_eq : pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2) = u - v := by
        dsimp only [u, v]; rw [hpB_add, hpV_add]; ring
      rw [hu_eq]
      have hv_sq : v ^ 2 ≤ 2 * (pB (r := r) z3 D - pV D) ^ 2 + 8 * (pV D) ^ 2 := by
        have h1 : v ^ 2 ≤ (pB (r := r) z3 D + pV D) ^ 2 := by
          dsimp only [v]; nlinarith [hpB_B.1, hpB_B.2, hpV_B.1, hpV_B.2]
        have h2 : (pB (r := r) z3 D + pV D) ^ 2 ≤ 2 * (pB (r := r) z3 D - pV D) ^ 2 + 8 * (pV D) ^ 2 := by
          nlinarith [sq_nonneg ((pB (r := r) z3 D - pV D) - 2 * pV D)]
        exact h1.trans h2
      nlinarith [sq_nonneg (u + v), hz_ρ, hz_D, hv_sq]

private lemma sum7_split {α β : Type*} [Fintype α]
    (s : Finset β) (t1 t2 t3 t4 : α → β → Finset α) (a c : ℝ) (b : α → α → ℝ)
    (f : α → α → α → α → ℝ) (g : α → α → ℝ) :
    a * ∑ z1 : α, a * ∑ z2 : α, b z1 z2 *
      ∑ C ∈ s, ∑ x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C,
        ((2 * f x1 y1 x2 y2 + c) + g y1 y2) =
    2 * (a * ∑ z1 : α, a * ∑ z2 : α, b z1 z2 *
      ∑ C ∈ s, ∑ x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C, f x1 y1 x2 y2) +
    c * (a * ∑ z1 : α, a * ∑ z2 : α, b z1 z2 *
      ∑ C ∈ s, ∑ _x1 ∈ t1 z1 C, ∑ _y1 ∈ t2 z1 C, ∑ _x2 ∈ t3 z2 C, ∑ _y2 ∈ t4 z2 C, (1 : ℝ)) +
    (a * ∑ z1 : α, a * ∑ z2 : α, b z1 z2 *
      ∑ C ∈ s, ∑ _x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ _x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C, g y1 y2) := by
  have hlin : ∀ (t : Finset α) (u v : α → ℝ),
      ∑ x ∈ t, ((2 * u x + c) + v x) = 2 * ∑ x ∈ t, u x + c * ∑ _x ∈ t, (1 : ℝ) + ∑ x ∈ t, v x :=
    fun t u v => by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]; ring
  have h1 : ∀ z1 z2 C, ∑ x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C,
      ((2 * f x1 y1 x2 y2 + c) + g y1 y2) =
      2 * (∑ x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C, f x1 y1 x2 y2) +
      c * (∑ _x1 ∈ t1 z1 C, ∑ _y1 ∈ t2 z1 C, ∑ _x2 ∈ t3 z2 C, ∑ _y2 ∈ t4 z2 C, (1 : ℝ)) +
      (∑ _x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ _x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C, g y1 y2) := by
    intro z1 z2 C
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have h2 : ∀ z1 z2 : α,
      b z1 z2 * (2 * ∑ C ∈ s, ∑ x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C, f x1 y1 x2 y2) =
      2 * (b z1 z2 * ∑ C ∈ s, ∑ x1 ∈ t1 z1 C, ∑ y1 ∈ t2 z1 C, ∑ x2 ∈ t3 z2 C, ∑ y2 ∈ t4 z2 C, f x1 y1 x2 y2) :=
    fun _ _ => by ring
  have h3 : ∀ z1 z2 : α,
      b z1 z2 * (c * ∑ C ∈ s, ∑ _x1 ∈ t1 z1 C, ∑ _y1 ∈ t2 z1 C, ∑ _x2 ∈ t3 z2 C, ∑ _y2 ∈ t4 z2 C, (1 : ℝ)) =
      c * (b z1 z2 * ∑ C ∈ s, ∑ _x1 ∈ t1 z1 C, ∑ _y1 ∈ t2 z1 C, ∑ _x2 ∈ t3 z2 C, ∑ _y2 ∈ t4 z2 C, (1 : ℝ)) :=
    fun _ _ => by ring
  simp_rw [Finset.sum_add_distrib, h2, h3, ← Finset.mul_sum]
  ring

private lemma arc_box_bound {l r : ℕ} (hr_le : r ≤ l + 2) (hr2 : 2 ≤ r) (π : Perm (Tor l))
    (D : Finset (Tor l)) (hD_mem : D ∈ univ.image (cycSet π)) (z3 : Tor l) :
    let g : Tor l → Tor l → ℝ := fun x1 x2 =>
      if x1 ≠ x2 then (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 else 0
    ∑ C ∈ (univ.image (cycSet π)).erase D,
      ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) ≤
    2 * avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π +
    4 * Z9Of (r := r) z3 π + 16 * (pV D) ^ 4 + 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) := by
  intro g
  have hSbox_eq : ∑ C ∈ (univ.image (cycSet π)).erase D,
      ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
        ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
          pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2) =
      (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
        ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
        ∑ C ∈ (univ.image (cycSet π)).erase D,
          ∑ x1 ∈ C ∩ boxSet l r z1, ∑ _y1 ∈ D ∩ boxSet l r z1,
            ∑ x2 ∈ C ∩ boxSet l r z2, ∑ _y2 ∈ D ∩ boxSet l r z2, g x1 x2 := by
    have hC_rew : ∀ C : Finset (Tor l),
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, pB (r := r) z1 D * ((boxSet l r z1).card : ℝ)⁻¹ *
          ∑ x1 ∈ C ∩ boxSet l r z1, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
            pB (r := r) z2 D * ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 =
        ∑ z1 : Tor l, ∑ z2 : Tor l,
          (Vol l : ℝ)⁻¹ * ((Vol l : ℝ)⁻¹ * (((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
            ∑ x1 ∈ C ∩ boxSet l r z1, ∑ _y1 ∈ D ∩ boxSet l r z1,
              ∑ x2 ∈ C ∩ boxSet l r z2, ∑ _y2 ∈ D ∩ boxSet l r z2, g x1 x2)) := fun C => by
      simp_rw [pB, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z2 _ => Finset.sum_congr rfl fun x1 _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x2 _ => by ring
    simp_rw [hC_rew]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine congrArg ((Vol l : ℝ)⁻¹ * ·) (congrArg ((Vol l : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun z1 _ => ?_))
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z2 _ => (Finset.mul_sum _ _ _).symm
  rw [hSbox_eq]
  have hsum_le : (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
      ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ x1 ∈ C ∩ boxSet l r z1, ∑ _y1 ∈ D ∩ boxSet l r z1,
          ∑ x2 ∈ C ∩ boxSet l r z2, ∑ _y2 ∈ D ∩ boxSet l r z2, g x1 x2 ≤
      (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
        ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
        ∑ C ∈ (univ.image (cycSet π)).erase D,
          ∑ x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
            ∑ x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2,
              ((2 * (if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0) +
                (4 * Z9Of (r := r) z3 π + 16 * (pV D) ^ 2)) +
               (if y1 = y2 then (1 : ℝ) else 0)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z2 _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C hC =>
          Finset.sum_le_sum fun x1 hx1 => Finset.sum_le_sum fun y1 hy1 =>
            Finset.sum_le_sum fun x2 hx2 => Finset.sum_le_sum fun y2 hy2 =>
              arc_pt_swap_le hr_le π D hD_mem z3 C hC (mem_inter.mp hx1).1 (mem_inter.mp hy1).1
                (mem_inter.mp hx2).1 (mem_inter.mp hy2).1)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsplit_rhs := sum7_split ((univ.image (cycSet π)).erase D)
    (fun z C => C ∩ boxSet l r z) (fun z _ => D ∩ boxSet l r z)
    (fun z C => C ∩ boxSet l r z) (fun z _ => D ∩ boxSet l r z)
    (Vol l : ℝ)⁻¹ (4 * Z9Of (r := r) z3 π + 16 * (pV D) ^ 2)
    (fun z1 z2 => ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2)
    (fun x1 y1 x2 y2 => if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0)
    (fun y1 y2 => if y1 = y2 then (1 : ℝ) else 0)
  rw [hsplit_rhs] at hsum_le
  have hp1 : (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l,
      ((boxSet l r z1).card : ℝ)⁻¹ ^ 2 * ((boxSet l r z2).card : ℝ)⁻¹ ^ 2 *
      ∑ C ∈ (univ.image (cycSet π)).erase D,
        ∑ x1 ∈ C ∩ boxSet l r z1, ∑ y1 ∈ D ∩ boxSet l r z1,
          ∑ x2 ∈ C ∩ boxSet l r z2, ∑ y2 ∈ D ∩ boxSet l r z2,
            (if x1 ≠ x2 ∧ y1 ≠ y2 then Z9Of (r := r) z3 ((π * Equiv.swap x1 y1) * Equiv.swap x2 y2) else 0) ≤
      avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π := by
    unfold avgTwoSwap
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z1 _ => ?_) (by positivity)
    calc _ ≤ (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((injTuples 2 (boxSet l r z1)).card : ℝ)⁻¹ *
            ∑ f1 ∈ (injTuples 2 (boxSet l r z1)).attach,
              ((injTuples 2 (boxSet l r z2)).card : ℝ)⁻¹ *
                ∑ f2 ∈ (injTuples 2 (boxSet l r z2)).attach,
                  Z9Of (r := r) z3 ((π * Equiv.swap (f1.1 0).1 (f1.1 1).1) * Equiv.swap (f2.1 0).1 (f2.1 1).1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z2 _ => arc_part1_le hr_le hr2 π D hD_mem z1 z2 z3)
            (by positivity)
      _ = _ := by simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring
  have hp2 := arc_part2_le hr_le π D
  have hp3 := arc_part3_le hr_le π D
  have hconst_nn : 0 ≤ 4 * Z9Of (r := r) z3 π + 16 * (pV D) ^ 2 := by
    linarith [(Z9Of_mem_Icc hr_le z3 π).1, sq_nonneg (pV D)]
  have hp2' := mul_le_mul_of_nonneg_left hp2 hconst_nn
  have hpD_le1 : (pV D) ^ 2 ≤ 1 := by
    have h1 := pV_mem_Icc D; nlinarith
  have hz_nn := (Z9Of_mem_Icc hr_le z3 π).1
  nlinarith

private lemma arc_equidist_pt_good {l r : ℕ} (hr_le : r ≤ l + 2) (hr2 : 2 ≤ r)
    {δ₀ ε_arc : ℝ} (hδ₀_pos : 0 < δ₀) (π : Perm (Tor l))
    (hgood : ∃ D ∈ univ.image (cycSet π), δ₀ ≤ pV D ∧ pV D ≤ ε_arc) :
    (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π ≤
    17 * ε_arc ^ 2 +
    (2 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) +
     4 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) +
     2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) +
     2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) / δ₀ ^ 2 := by
  obtain ⟨D, hD_mem, hD_lo, hD_hi⟩ := hgood
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hper_z3 : ∀ z3 : Tor l, arcErr (r := r) z3 π ≤
      17 * ε_arc ^ 2 +
      (2 * avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π +
       4 * Z9Of (r := r) z3 π +
       2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) +
       2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π))) / δ₀ ^ 2 := fun z3 => by
    let g : Tor l → Tor l → ℝ := fun x1 x2 =>
      if x1 ≠ x2 then (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 else 0
    have hg_01 : ∀ x1 x2, 0 ≤ g x1 x2 ∧ g x1 x2 ≤ 1 := fun x1 x2 => by
      dsimp only [g]; split_ifs
      · have hb := pB_mem_Icc hr_le z3 (arc π x1 x2); have hv := pV_mem_Icc (arc π x1 x2)
        exact ⟨sq_nonneg _, by nlinarith⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hD_term : (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ D, ∑ x2 ∈ D,
        (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 ≤ ε_arc ^ 2 := by
      calc _ ≤ (Vol l : ℝ) ^ (-2 : ℤ) * ∑ _x1 ∈ D, ∑ _x2 ∈ D, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun x2 _ => by
              have hb := pB_mem_Icc hr_le z3 (arc π x1 x2); have hv := pV_mem_Icc (arc π x1 x2)
              nlinarith) (by positivity)
        _ = (pV D) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, pV, r_zpow_neg, zpow_two]
            ring
        _ ≤ ε_arc ^ 2 := pow_le_pow_left₀ (pV_mem_Icc D).1 hD_hi 2
    have hsplit : arcErr (r := r) z3 π =
        (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ D, ∑ x2 ∈ D,
          (pB (r := r) z3 (arc π x1 x2) - pV (arc π x1 x2)) ^ 2 +
        ∑ C ∈ (univ.image (cycSet π)).erase D,
          (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ C, ∑ x2 ∈ C, g x1 x2 := by
      unfold arcErr; rw [← Finset.add_sum_erase _ _ hD_mem]
      congr 1; refine Finset.sum_congr rfl fun C _ => congrArg _ ?_
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
      by_cases he : x1 = x2 <;> simp [g, he, arc_self, pB, pV]
    have hbox_id : ∀ C ∈ (univ.image (cycSet π)).erase D,
        (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ C, ∑ x2 ∈ C, g x1 x2 =
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, ((boxSet l r z1).card : ℝ)⁻¹ * ∑ x1 ∈ C ∩ boxSet l r z1,
          (Vol l : ℝ)⁻¹ * ∑ z2 : Tor l, ((boxSet l r z2).card : ℝ)⁻¹ * ∑ x2 ∈ C ∩ boxSet l r z2, g x1 x2 :=
      fun C _ => by
        rw [box_swap_id hr_le C]; simp_rw [box_swap_id hr_le C]; simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, show (Vol l : ℝ) ^ (-2 : ℤ) = (Vol l : ℝ)⁻¹ * (Vol l : ℝ)⁻¹ by
          rw [r_zpow_neg, zpow_two, mul_inv]]
    have hD_avg : (pV D) ^ 2 * ∑ C ∈ (univ.image (cycSet π)).erase D,
        (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ C, ∑ x2 ∈ C, g x1 x2 ≤
        2 * avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π +
        4 * Z9Of (r := r) z3 π + 16 * (pV D) ^ 4 + 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) +
        2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) := by
      rw [Finset.sum_congr rfl hbox_id]
      have hd1 := arc_diff1_le hr_le π D hD_mem g hg_01
      have hd2 := arc_diff2_le hr_le π D hD_mem g hg_01
      have hb := arc_box_bound hr_le hr2 π D hD_mem z3
      linarith
    have hpD_pos : 0 < (pV D) ^ 2 := sq_pos_of_pos (hδ₀_pos.trans_le hD_lo)
    set num := 2 * avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π +
      4 * Z9Of (r := r) z3 π + 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) +
      2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π))
    have hnn_num : 0 ≤ num := by
      have ha := avgTwoSwap_nonneg (r := r) _ (avgTwoSwap_nonneg (r := r) _ fun ρ => (Z9Of_mem_Icc hr_le z3 ρ).1) π
      have hb := (Z9Of_mem_Icc hr_le z3 π).1
      have hc : 0 ≤ (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      positivity
    have hdiv1 : ∑ C ∈ (univ.image (cycSet π)).erase D,
        (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ C, ∑ x2 ∈ C, g x1 x2 ≤
        16 * (pV D) ^ 2 + num / (pV D) ^ 2 := by
      have hle := (le_div_iff₀ hpD_pos).mpr
        (show ((∑ C ∈ (univ.image (cycSet π)).erase D,
          (Vol l : ℝ) ^ (-2 : ℤ) * ∑ x1 ∈ C, ∑ x2 ∈ C, g x1 x2) - 16 * (pV D) ^ 2) * (pV D) ^ 2 ≤ num by
            nlinarith)
      linarith
    have h16 : 16 * (pV D) ^ 2 ≤ 16 * ε_arc ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pV_mem_Icc D).1 hD_hi 2) (by norm_num)
    have hdiv2 := div_le_div_of_nonneg_left hnn_num (sq_pos_of_pos hδ₀_pos)
      (pow_le_pow_left₀ hδ₀_pos.le hD_lo 2)
    linarith
  calc (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π
      ≤ (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l,
          (17 * ε_arc ^ 2 +
            (2 * avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π +
             4 * Z9Of (r := r) z3 π +
             2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) +
             2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π))) / δ₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z3 _ => hper_z3 z3) (by positivity)
    _ = 17 * ε_arc ^ 2 +
        (2 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) +
         4 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) +
         2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) +
         2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) / δ₀ ^ 2 := by
        have hVne : (Vol l : ℝ) ≠ 0 := hVpos.ne'
        have hstep1 : ∑ z3 : Tor l,
            (17 * ε_arc ^ 2 +
              (2 * avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π +
               4 * Z9Of (r := r) z3 π +
               2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) +
               2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π))) / δ₀ ^ 2) =
            (Vol l : ℝ) * (17 * ε_arc ^ 2) +
            (2 * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π +
             4 * ∑ z3 : Tor l, Z9Of (r := r) z3 π +
             (Vol l : ℝ) * (2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) +
             (Vol l : ℝ) * (2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)))) / δ₀ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, ← Finset.sum_div]
          congr 1; congr 1
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul,
            Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul]
        rw [hstep1]; field_simp; ring

private lemma arc_equidist_bad_pt {l r : ℕ} (hr_le : r ≤ l + 2) (π : Perm (Tor l)) :
    (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π ≤ 1 := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hz : ∀ z3 : Tor l, arcErr (r := r) z3 π ≤ 1 := fun z3 => by
    calc arcErr (r := r) z3 π
        ≤ ∑ C ∈ univ.image (cycSet π), (Vol l : ℝ) ^ (-2 : ℤ) * ∑ _x1 ∈ C, ∑ _x2 ∈ C, (1 : ℝ) :=
          Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun x2 _ => by
              have hb := pB_mem_Icc hr_le z3 (arc π x1 x2); have hv := pV_mem_Icc (arc π x1 x2)
              nlinarith) (by positivity)
      _ = ∑ C ∈ univ.image (cycSet π), (pV C) ^ 2 :=
          Finset.sum_congr rfl fun C _ => by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, pV, r_zpow_neg, zpow_two]
            ring
      _ ≤ ∑ C ∈ univ.image (cycSet π), pV C := Finset.sum_le_sum fun C _ => by
          have hv := pV_mem_Icc C; nlinarith
      _ = 1 := sum_pV_eq_one π
  calc _ ≤ (Vol l : ℝ)⁻¹ * ∑ _z3 : Tor l, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z3 _ => hz z3) (by positivity)
    _ = 1 := by rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hVpos.ne']

private lemma arc_equidist_bad_imp {l : ℕ} {δ₀ ε_arc : ℝ} (hεa_pos : 0 < ε_arc)
    (π : Perm (Tor l))
    (hno : ¬∃ D ∈ univ.image (cycSet π), δ₀ ≤ pV D ∧ pV D ≤ ε_arc) :
    ((univ.image (cycSet π)).filter fun C => δ₀ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < Nat.ceil (2 / ε_arc) + 1 := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  by_contra hge; push Not at hge
  set H := (univ.image (cycSet π)).filter fun C => δ₀ * (Vol l : ℝ) ≤ (C.card : ℝ)
  have hsum_le : ∑ C ∈ H, pV C ≤ 1 := by
    rw [← sum_pV_eq_one π]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (pV_mem_Icc _).1
  have hall_gt : ∀ C ∈ H, ε_arc < pV C := fun C hC => by
    by_contra hle; push Not at hle
    exact hno ⟨C, (mem_filter.mp hC).1, (le_div_iff₀ hVpos).mpr (mem_filter.mp hC).2, hle⟩
  have hsum_gt : (H.card : ℝ) * ε_arc ≤ ∑ C ∈ H, pV C := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun C hC => (hall_gt C hC).le
  have hh_ge : 2 / ε_arc ≤ ((Nat.ceil (2 / ε_arc) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (2 / ε_arc); push_cast; linarith
  have hh_mul : 2 ≤ ((Nat.ceil (2 / ε_arc) + 1 : ℕ) : ℝ) * ε_arc := (div_le_iff₀ hεa_pos).mp hh_ge
  have hc_ge : ((Nat.ceil (2 / ε_arc) + 1 : ℕ) : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hge
  nlinarith

lemma arc_equidist {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π) < ε := by
  set ε_arc : ℝ := min (1 / 4) (Real.sqrt (ε / 100))
  have hεa_pos : 0 < ε_arc := lt_min (by norm_num) (by positivity)
  have hεa_sq : 17 * ε_arc ^ 2 ≤ ε / 4 := by
    have h2 : ε_arc ^ 2 ≤ ε / 100 := by
      have := pow_le_pow_left₀ hεa_pos.le (min_le_right (1 / 4) (Real.sqrt (ε / 100))) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith
  set h_arc : ℕ := Nat.ceil (2 / ε_arc) + 1
  obtain ⟨δ₀, hδ₀_pos, hrank⟩ := cycle_rank_pos_lower hβ hm hm_pos hsat h_arc (α := ε / 8) (by linarith)
  set Z9_err : ℝ := min (ε * δ₀ ^ 2 / 64) ((ε * δ₀ ^ 2 / 32) ^ 2)
  have hZ9_pos : 0 < Z9_err := lt_min (by positivity) (by positivity)
  obtain ⟨r1, hr1⟩ := two_swap_Z9 hβ hm hm_pos hsat hZ9_pos
  obtain ⟨r2, hr2⟩ := block_spin_Z9 hβ hm hm_pos hsat Z9_err hZ9_pos
  refine ⟨max (max r1 r2) 2, fun r hr => ?_⟩
  have hr2_le : 2 ≤ r := le_trans (le_max_right _ _) hr
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr)
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
  obtain ⟨j3, hj3⟩ := eventually_atTop.mp hrank
  set jV : ℕ := Nat.ceil (8 * ((r + 1 : ℝ) ^ 3) / (ε * δ₀ ^ 2))
  refine ⟨max (max (max j1 j2) (max j3 jV)) r, fun j hj => ?_⟩
  dsimp only
  set l := 2 * j + 1
  have hr_le : r ≤ l + 2 := by have := le_trans (le_max_right _ _) hj; omega
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hV_big : 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) / δ₀ ^ 2 ≤ ε / 4 := by
    have h1 : jV ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hj)
    have h2 := Nat.le_ceil (8 * ((r + 1 : ℝ) ^ 3) / (ε * δ₀ ^ 2))
    have h3 : (jV : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
    have hVge : (j : ℝ) ≤ (Vol l : ℝ) := by
      have : j ≤ (2 * j + 4) ^ 3 := by nlinarith [sq_nonneg j]
      unfold Vol; exact_mod_cast this
    have h4 : 8 * ((r + 1 : ℝ) ^ 3) / (ε * δ₀ ^ 2) ≤ (Vol l : ℝ) := h2.trans (h3.trans hVge)
    have h5 := (div_le_iff₀ (by positivity : 0 < ε * δ₀ ^ 2)).mp h4
    rw [div_le_iff₀ (sq_pos_of_pos hδ₀_pos), div_le_iff₀ hVpos]; linarith
  have h1 := hj1 j (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hj))
  have h2 := hj2 j (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hj))
  have h3 := hj3 j (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hj))
  have hZ9_avg : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) < Z9_err := by
    have hsw : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) =
        (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, av l β 0 (Z9Of (r := r) z3) := by
      simp_rw [av_eq_sum_prob, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsw]; simp_rw [avg_Z9Of_eq_zero]
    rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, inv_mul_cancel_left₀ hVpos.ne']
    exact h2
  have hsqrt_avg : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) ≤
      Real.sqrt Z9_err := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1' : ∀ π : Perm (Tor l),
        ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) ^ 2 ≤
        (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Z9Of (r := r) z1 π := fun π => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Tor l))
        (fun _ => (1 : ℝ)) (fun z1 => Real.sqrt (Z9Of (r := r) z1 π))
      simp only [one_mul, one_pow, Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, mul_one] at hcs
      have hsq : ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π) ^ 2 = ∑ z1 : Tor l, Z9Of (r := r) z1 π :=
        Finset.sum_congr rfl fun z1 _ => Real.sq_sqrt (Z9Of_mem_Icc hr_le z1 π).1
      rw [hsq] at hcs; rw [mul_pow, show ((Vol l : ℝ)⁻¹) ^ 2 = (Vol l : ℝ)⁻¹ * (Vol l : ℝ)⁻¹ by ring]
      calc _ ≤ (Vol l : ℝ)⁻¹ * (Vol l : ℝ)⁻¹ * ((Vol l : ℝ) * ∑ z1 : Tor l, Z9Of (r := r) z1 π) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by field_simp
    rw [av_eq_sum_prob]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Perm (Tor l)))
      (fun π => Real.sqrt (prob l β π))
      (fun π => Real.sqrt (prob l β π) * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)))
    have hL : ∑ π, Real.sqrt (prob l β π) *
        (Real.sqrt (prob l β π) * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π))) =
        ∑ π, prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) :=
      Finset.sum_congr rfl fun π _ => by rw [← mul_assoc, Real.mul_self_sqrt (prob_nonneg hβ.le π)]
    have hR1 : ∑ π : Perm (Tor l), Real.sqrt (prob l β π) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (prob_nonneg hβ.le _)]; exact prob_sum_one hβ.le
    have hR2 : ∑ π, (Real.sqrt (prob l β π) * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π))) ^ 2 =
        ∑ π, prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) ^ 2 :=
      Finset.sum_congr rfl fun π _ => by rw [mul_pow, Real.sq_sqrt (prob_nonneg hβ.le π)]
    rw [hL, hR1, hR2, one_mul] at hcs2
    exact (hcs2.trans (Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (h1' π) (prob_nonneg hβ.le π))).trans
      (by rw [← av_eq_sum_prob]; exact hZ9_avg.le)
  have hcomb : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π) ≤
      17 * ε_arc ^ 2 +
      (2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) +
       4 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) +
       2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) +
       2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) / δ₀ ^ 2 +
      av l β 0 (fun π =>
        if ((univ.image (cycSet π)).filter fun C => δ₀ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h_arc
        then (1 : ℝ) else 0) := by
    simp_rw [av_eq_sum_prob]
    have hpt : ∀ π : Perm (Tor l),
        (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, arcErr (r := r) z3 π ≤
        17 * ε_arc ^ 2 +
        (2 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) +
         4 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) +
         2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) +
         2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) / δ₀ ^ 2 +
        (if ((univ.image (cycSet π)).filter fun C => δ₀ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h_arc
         then (1 : ℝ) else 0) := fun π => by
      by_cases hg : ∃ D ∈ univ.image (cycSet π), δ₀ ≤ pV D ∧ pV D ≤ ε_arc
      · have h1'' := arc_equidist_pt_good hr_le hr2_le hδ₀_pos π hg
        have hnn : 0 ≤ (if ((univ.image (cycSet π)).filter fun C => δ₀ * (Vol l : ℝ) ≤ (C.card : ℝ)).card < h_arc
          then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · have h1'' := arc_equidist_bad_pt hr_le π
        have h2'' := arc_equidist_bad_imp hεa_pos π hg
        rw [ite_eq_left h2'']
        have hnn1 : 0 ≤ 17 * ε_arc ^ 2 := by positivity
        have hnn2 : 0 ≤ (2 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) +
           4 * ((Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) +
           2 * ((Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) +
           2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) / δ₀ ^ 2 := by
          refine div_nonneg ?_ (sq_nonneg _)
          have ha : 0 ≤ (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun z3 _ =>
              avgTwoSwap_nonneg (r := r) _ (avgTwoSwap_nonneg (r := r) _ fun ρ => (Z9Of_mem_Icc hr_le z3 ρ).1) π)
          have hb : 0 ≤ (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun z3 _ => (Z9Of_mem_Icc hr_le z3 π).1)
          have hc : 0 ≤ (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          positivity
        linarith
    calc _ ≤ ∑ π, prob l β π * _ := Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpt π) (prob_nonneg hβ.le π)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, prob_sum_one hβ.le, one_mul]
          congr 1; congr 1
          have hpull : ∀ f : Perm (Tor l) → ℝ,
              ∑ π : Perm (Tor l), prob l β π * (f π / δ₀ ^ 2) =
              (∑ π : Perm (Tor l), prob l β π * f π) / δ₀ ^ 2 := fun f => by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull]
          congr 1
          have hc : ∑ π : Perm (Tor l), prob l β π * (2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) =
              2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) := by
            rw [← Finset.sum_mul, prob_sum_one hβ.le, one_mul]
          simp_rw [mul_add, Finset.sum_add_distrib, hc]
          have hcm : ∀ (c : ℝ) (f : Perm (Tor l) → ℝ),
              ∑ π : Perm (Tor l), prob l β π * (c * f π) = c * ∑ π : Perm (Tor l), prob l β π * f π :=
            fun c f => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hcm 2, hcm 4, hcm 2]
  have hZ9_1 : 6 * Z9_err / δ₀ ^ 2 ≤ ε / 8 := by
    have h64 : Z9_err ≤ ε * δ₀ ^ 2 / 64 := min_le_left _ _
    rw [div_le_iff₀ (sq_pos_of_pos hδ₀_pos)]; linarith
  have hZ9_2 : 2 * Real.sqrt Z9_err / δ₀ ^ 2 ≤ ε / 8 := by
    have h1' : Real.sqrt Z9_err ≤ ε * δ₀ ^ 2 / 32 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right _ _⟩
    rw [div_le_iff₀ (sq_pos_of_pos hδ₀_pos)]
    have hpos : 0 < ε * δ₀ ^ 2 := mul_pos hε (sq_pos_of_pos hδ₀_pos)
    linarith
  have hdiv_bd : (2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) +
      4 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) +
      2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) +
      2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) / δ₀ ^ 2 ≤ ε / 2 := by
    have hle := div_le_div_of_nonneg_right (show
      2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, avgTwoSwap l r (avgTwoSwap l r (Z9Of (r := r) z3)) π) +
      4 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z3 : Tor l, Z9Of (r := r) z3 π) +
      2 * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z1 : Tor l, Real.sqrt (Z9Of (r := r) z1 π)) +
      2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) ≤
      6 * Z9_err + 2 * Real.sqrt Z9_err + 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) by linarith)
      (sq_nonneg δ₀)
    have hadd : (6 * Z9_err + 2 * Real.sqrt Z9_err + 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ)) / δ₀ ^ 2 =
        6 * Z9_err / δ₀ ^ 2 + 2 * Real.sqrt Z9_err / δ₀ ^ 2 + 2 * ((r + 1 : ℝ) ^ 3) / (Vol l : ℝ) / δ₀ ^ 2 := by
      ring
    linarith
  linarith

end MassAndArcs3

end FerroODCM
end
