import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.HoleDetour
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
  (ZPt linfDist boxZ linfDist_self linfDist_comm linfDist_triangle
   eq_of_linfDist_eq_zero mem_boxZ_iff card_boxZ)

/-!
# Section 3 (9)-(10) and Section 4.2 Setup: Torus Lift, Regular Slices, and Detour Flows

Pure Mathlib finite-sum formalization:
1. Analytic shell-sum and graph helpers.
2. Torus-to-`Z^d` lift around anchor `x : X d l`, distance preservation, and sparsity lift.
3. Cluster radius tail (eq 9), regular slice bound (eq 10), and maximal filled diameter bounds.
4. Detour unit flow `detourUnitFlow`, pointwise near/far bounds, `Z_edge`, and `torusDetourFlow`.
-/

/-! ## Section 1: Elementary Analytic, Shell-Sum, and Graph Helpers -/

lemma neZero_add_three (l : ℕ) : NeZero (l + 3) :=
  ⟨Nat.succ_ne_zero (l + 2)⟩

lemma coord_natAbs_le_linfDist_zero {d : ℕ} (z : ZPt d) (i : Fin d) :
    (z i).natAbs ≤ linfDist 0 z := by
  have h := le_sup (f := fun j : Fin d => ((0 : ZPt d) j - z j).natAbs) (mem_univ i)
  simpa [linfDist] using h

lemma coord_diff_natAbs_le_linfDist {d : ℕ} (u v : ZPt d) (i : Fin d) :
    (u i - v i).natAbs ≤ linfDist u v :=
  le_sup (f := fun j : Fin d => (u j - v j).natAbs) (mem_univ i)

lemma exp_neg_le_div_rpow {c β t : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (ht : 1 ≤ t) (M : ℝ) :
    Real.exp (-c * t ^ β) ≤
      ((Nat.ceil (M / β)).factorial : ℝ) / c ^ (Nat.ceil (M / β)) * t ^ (-M) := by
  set k : ℕ := Nat.ceil (M / β)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hx_pos : 0 < c * t ^ β := mul_pos hc (Real.rpow_pos_of_pos ht_pos β)
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hx_pos) (k + 1)
  have hmem : k ∈ range (k + 1) := mem_range.mpr (Nat.lt_succ_self k)
  have hterm : (c * t ^ β) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * t ^ β) :=
    (single_le_sum (f := fun j => (c * t ^ β) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) hmem).trans hsum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow_pos : (0 : ℝ) < (c * t ^ β) ^ k := pow_pos hx_pos k
  have hexp_inv : Real.exp (-c * t ^ β) ≤ (k.factorial : ℝ) / (c * t ^ β) ^ k := by
    rw [show -c * t ^ β = -(c * t ^ β) by ring, Real.exp_neg, ← one_div]
    rw [div_le_div_iff₀ (Real.exp_pos _) hpow_pos, one_mul]
    linarith [(div_le_iff₀ hfac_pos).mp hterm]
  have hkβ : M ≤ (k : ℝ) * β := (div_le_iff₀ hβ).mp (Nat.le_ceil (M / β))
  have ht_ge : t ^ M ≤ (t ^ β) ^ k := by
    rw [← Real.rpow_natCast (t ^ β) k, ← Real.rpow_mul (le_of_lt ht_pos), mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le ht hkβ
  have htM_pos : 0 < t ^ M := Real.rpow_pos_of_pos ht_pos M
  have hck_pos : 0 < c ^ k := pow_pos hc k
  have hden : c ^ k * t ^ M ≤ (c * t ^ β) ^ k := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left ht_ge (le_of_lt hck_pos)
  have hdiv : (k.factorial : ℝ) / (c * t ^ β) ^ k ≤ (k.factorial : ℝ) / (c ^ k * t ^ M) :=
    div_le_div_of_nonneg_left (le_of_lt hfac_pos) (mul_pos hck_pos htM_pos) hden
  calc Real.exp (-c * t ^ β) ≤ (k.factorial : ℝ) / (c ^ k * t ^ M) := hexp_inv.trans hdiv
    _ = ((k.factorial : ℝ) / c ^ k) * t ^ (-M) := by
        rw [Real.rpow_neg (le_of_lt ht_pos), div_mul_eq_div_div, div_eq_mul_inv]

lemma geom_sum_le_of_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (N : ℕ) :
    ∑ k ∈ range N, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hgeom := geom_sum_mul r N
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀ h1r]
  linarith

lemma geom_sum_half_le (N : ℕ) : ∑ k ∈ range N, ((1 / 2 : ℝ)) ^ k ≤ 2 := by
  have h := geom_sum_le_of_le (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) N
  norm_num at h; exact h

lemma geom_sum_three_quarters_le (N : ℕ) : ∑ k ∈ range N, ((3 / 4 : ℝ)) ^ k ≤ 4 := by
  have h := geom_sum_le_of_le (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) N
  norm_num at h; exact h

lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← sum_union_inter]
  linarith [sum_nonneg (s := s ∩ t) (fun x _ => hf x)]

lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_le_nonneg (s := t a) (t := s.biUnion t) hf]

lemma sum_geom_ge_two {c : ℝ} (hc : 2 ≤ c) (K : ℕ) :
    ∑ k ∈ range (K + 1), c ^ k ≤ 2 * c ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih => rw [sum_range_succ, pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ c) K]

lemma card_boxZ_dyadic_layer {d : ℕ} (z₀ : ZPt d) (F : Finset (ZPt d)) (k : ℕ) :
    (F.filter (fun x => 2 ^ k ≤ 1 + linfDist z₀ x ∧ 1 + linfDist z₀ x < 2 ^ (k + 1))).card ≤
      4 ^ d * (2 ^ k) ^ d := by
  have hsub : F.filter (fun x => 2 ^ k ≤ 1 + linfDist z₀ x ∧ 1 + linfDist z₀ x < 2 ^ (k + 1)) ⊆
      boxZ d z₀ (2 ^ (k + 1) - 1) := by
    intro x hx; rw [mem_boxZ_iff]; have := (mem_filter.mp hx).2.2; omega
  have h2 : 2 * (2 ^ (k + 1) - 1) + 1 ≤ 4 * 2 ^ k := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; rw [pow_succ'] at this ⊢; omega
  calc _ ≤ (boxZ d z₀ (2 ^ (k + 1) - 1)).card := card_le_card hsub
    _ = (2 * (2 ^ (k + 1) - 1) + 1) ^ d := card_boxZ z₀ _
    _ ≤ (4 * 2 ^ k) ^ d := Nat.pow_le_pow_left h2 d
    _ = 4 ^ d * (2 ^ k) ^ d := Nat.mul_pow 4 (2 ^ k) d

lemma sum_boxZ_rpow_neg_le {d : ℕ} (z₀ : ZPt d) (F : Finset (ZPt d)) :
    ∑ x ∈ F, (1 + (linfDist z₀ x : ℝ)) ^ (-((d : ℝ) + 1)) ≤ 2 * (4 : ℝ) ^ d := by
  set K : ℕ := F.sup (fun x => Nat.log 2 (1 + linfDist z₀ x))
  let layer : ℕ → Finset (ZPt d) := fun k =>
    F.filter (fun x => 2 ^ k ≤ 1 + linfDist z₀ x ∧ 1 + linfDist z₀ x < 2 ^ (k + 1))
  have hcover : F ⊆ (range (K + 1)).biUnion layer := by
    intro x hx; set k := Nat.log 2 (1 + linfDist z₀ x)
    refine mem_biUnion.mpr ⟨k, mem_range.mpr ?_, mem_filter.mpr ⟨hx,
      Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
    have hle : k ≤ K := le_sup (f := fun y => Nat.log 2 (1 + linfDist z₀ y)) hx; omega
  have hlayer : ∀ k : ℕ,
      ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (-((d : ℝ) + 1)) ≤ (4 : ℝ) ^ d * ((1 / 2 : ℝ)) ^ k := by
    intro k
    have hterm : ∀ x ∈ layer k,
        (1 + (linfDist z₀ x : ℝ)) ^ (-((d : ℝ) + 1)) ≤ ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1)) := fun x hx =>
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (mem_filter.mp hx).2.1) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    calc ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (-((d : ℝ) + 1))
        ≤ ((layer k).card : ℝ) * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1)) := by simpa using sum_le_sum hterm
      _ ≤ ((4 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_boxZ_dyadic_layer z₀ F k)
            (Real.rpow_nonneg (by positivity) _)
      _ = (4 : ℝ) ^ d * ((1 / 2 : ℝ)) ^ k := by
          rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
            show (d : ℝ) + -((d : ℝ) + 1) = -1 by ring, Real.rpow_neg_one, ← one_div, one_div_pow]
  calc ∑ x ∈ F, (1 + (linfDist z₀ x : ℝ)) ^ (-((d : ℝ) + 1))
      ≤ ∑ x ∈ (range (K + 1)).biUnion layer, (1 + (linfDist z₀ x : ℝ)) ^ (-((d : ℝ) + 1)) :=
        sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑ k ∈ range (K + 1), ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (-((d : ℝ) + 1)) :=
        sum_biUnion_le_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑ k ∈ range (K + 1), (4 : ℝ) ^ d * ((1 / 2 : ℝ)) ^ k := sum_le_sum (fun k _ => hlayer k)
    _ = (4 : ℝ) ^ d * ∑ k ∈ range (K + 1), ((1 / 2 : ℝ)) ^ k := (mul_sum _ _ _).symm
    _ ≤ (4 : ℝ) ^ d * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le _) (by positivity)
    _ = 2 * (4 : ℝ) ^ d := by ring

lemma holeL1Adj_iff_nashL1Adj {d : ℕ} {u v : ZPt d} :
    HoleDetour.l1Adj u v ↔ LatticeNash.l1Adj d u v := by
  rw [LatticeNash.l1Adj_iff_exists_eVec]
  constructor
  · rintro ⟨⟨j, b⟩, rfl⟩
    refine ⟨j, ?_⟩
    cases b
    · right; funext i; by_cases hij : i = j <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, hij]
    · left; funext i; by_cases hij : i = j <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, hij]
  · rintro ⟨j, rfl | rfl⟩
    · refine ⟨(j, true), ?_⟩
      funext i; by_cases hij : i = j <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, hij]
    · refine ⟨(j, false), ?_⟩
      funext i; by_cases hij : i = j <;> simp [HoleDetour.stepDir, HoleDetour.eVec, LatticeNash.eVec, hij]

private lemma isStepPath_append {d R : ℕ} {L₁ L₂ : List (ZPt d)} {x : ZPt d}
    (h1 : TreeSparsity.IsStepPath R (L₁ ++ [x])) (h2 : TreeSparsity.IsStepPath R (x :: L₂)) :
    TreeSparsity.IsStepPath R (L₁ ++ x :: L₂) := by
  induction L₁ with
  | nil => exact h2
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.nil_append, List.cons_append] at h1 ⊢; exact ⟨h1.1, h2⟩
    | cons b rest' => simp only [List.cons_append] at h1 ⊢; exact ⟨h1.1, ih h1.2⟩

private lemma isStepPath_reverse {d R : ℕ} {L : List (ZPt d)}
    (h : TreeSparsity.IsStepPath R L) : TreeSparsity.IsStepPath R L.reverse := by
  induction L with
  | nil => simp [TreeSparsity.IsStepPath] at h
  | cons a rest ih =>
    cases rest with
    | nil => simpa using h
    | cons b rest' =>
      rw [List.reverse_cons]
      have h1 : TreeSparsity.IsStepPath R (b :: rest').reverse := ih h.2
      have hne : (b :: rest').reverse ≠ [] := by simp
      have hgl : (b :: rest').reverse.getLast hne = b := by simp
      have hdl := List.dropLast_append_getLast hne
      rw [hgl] at hdl
      rw [← hdl] at h1 ⊢
      rw [List.append_assoc]
      exact isStepPath_append h1 ⟨by rw [linfDist_comm]; exact h.1, trivial⟩

lemma step8Comp_exists_path {d : ℕ} (B : Finset (ZPt d)) {z w : ZPt d}
    (hz : z ∈ B) (hw : w ∈ HoleDetour.step8Comp B z) :
    ∃ γ : List (ZPt d), TreeSparsity.IsStepPath 8 γ ∧
      γ.head? = some z ∧ γ.getLast? = some w ∧ (∀ u ∈ γ, u ∈ B) := by
  classical
  have hrel : HoleDetour.step8Rel B z w := (mem_filter.mp hw).2
  have haux : ∀ a b : ZPt d, HoleDetour.step8Rel B a b → a ∈ B →
      ∃ γ : List (ZPt d), TreeSparsity.IsStepPath 8 γ ∧
        γ.head? = some a ∧ γ.getLast? = some b ∧ (∀ u ∈ γ, u ∈ B) := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      intro _
      refine ⟨[u, v], ⟨huv.2.2, trivial⟩, rfl, rfl, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact huv.1
      · exact huv.2.1
    | refl u =>
      intro hu; exact ⟨[u], trivial, rfl, rfl, fun x hx => by simp at hx; subst hx; exact hu⟩
    | symm u v huv ih =>
      intro hv
      have hu : u ∈ B := by
        have hmem : ∀ p q : ZPt d, HoleDetour.step8Rel B p q → (p ∈ B ↔ q ∈ B) := by
          intro p q hpq; induction hpq with
          | rel r s hrs => exact ⟨fun _ => hrs.2.1, fun _ => hrs.1⟩
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih' => exact ih'.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (hmem u v huv).mpr hv
      obtain ⟨γ, hpath, hh, hl, hB⟩ := ih hu
      exact ⟨γ.reverse, isStepPath_reverse hpath, by rw [List.head?_reverse, hl],
        by rw [List.getLast?_reverse, hh], fun x hx => hB x (List.mem_reverse.mp hx)⟩
    | trans u v t huv hvt ih1 ih2 =>
      intro hu
      obtain ⟨γ₁, hp₁, hh₁, hl₁, hB₁⟩ := ih1 hu
      have hne1 : γ₁ ≠ [] := by intro h; subst h; simp at hh₁
      have hv : v ∈ B := by
        have hgl : γ₁.getLast hne1 = v := by
          rw [List.getLast?_eq_some_getLast hne1] at hl₁; exact Option.some.inj hl₁
        exact hB₁ v (hgl ▸ List.getLast_mem hne1)
      obtain ⟨γ₂, hp₂, hh₂, hl₂, hB₂⟩ := ih2 hv
      have hne2 : γ₂ ≠ [] := by intro h; subst h; simp at hh₂
      have hγ₁eq : γ₁ = γ₁.dropLast ++ [v] := by
        have hgl : γ₁.getLast hne1 = v := by
          rw [List.getLast?_eq_some_getLast hne1] at hl₁; exact Option.some.inj hl₁
        rw [← hgl]; exact (List.dropLast_append_getLast hne1).symm
      cases γ₂ with
      | nil => exact absurd rfl hne2
      | cons v₀ rest₂ =>
        simp only [List.head?_cons, Option.some.injEq] at hh₂; subst v₀
        rw [hγ₁eq] at hp₁ hh₁
        refine ⟨γ₁.dropLast ++ v :: rest₂, isStepPath_append hp₁ hp₂, ?_,
          by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hl₂,
          fun x hx => (List.mem_append.mp hx).elim (fun h1 => hB₁ x (List.mem_of_mem_dropLast h1)) (hB₂ x)⟩
        cases hdl : γ₁.dropLast with
        | nil => rw [hdl] at hh₁; simpa using hh₁
        | cons a as => rw [hdl] at hh₁; simpa using hh₁
  exact haux z w hrel hz

lemma step8Comp_connected_subset {d : ℕ} (B : Finset (ZPt d)) {c₀ : ZPt d}
    (hc₀ : c₀ ∈ B) (m : ℕ) (hm1 : 1 ≤ m) (hmc : m ≤ (HoleDetour.step8Comp B c₀).card) :
    ∃ K : Finset (ZPt d), K ⊆ HoleDetour.step8Comp B c₀ ∧ c₀ ∈ K ∧ K.card = m ∧
      ∀ v ∈ K, linfDist c₀ v ≤ 8 * (m - 1) := by
  classical
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm0 : m' = 0
    · subst hm0
      refine ⟨{c₀}, fun x hx => by rw [mem_singleton.mp hx]; exact HoleDetour.mem_step8Comp_self hc₀,
        mem_singleton_self c₀, card_singleton c₀, fun v hv => by rw [mem_singleton.mp hv, linfDist_self]⟩
    · obtain ⟨K, hKC, hc₀K, hKcard, hKdist⟩ := ih (by omega) (by omega)
      obtain ⟨w, hwC, hwK⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : K.card < (HoleDetour.step8Comp B c₀).card)
      obtain ⟨γ, hpath, hhead, hlast, hγB⟩ := step8Comp_exists_path B hc₀ hwC
      have hγC : ∀ u ∈ γ, u ∈ HoleDetour.step8Comp B c₀ := by
        have haux : ∀ L : List (ZPt d), TreeSparsity.IsStepPath 8 L → (∀ u ∈ L, u ∈ B) →
            ∀ a, L.head? = some a → a ∈ HoleDetour.step8Comp B c₀ → ∀ u ∈ L, u ∈ HoleDetour.step8Comp B c₀ := by
          intro L; induction L with
          | nil => intro hp; simp [TreeSparsity.IsStepPath] at hp
          | cons a rest ihL =>
            intro hp hLB a' ha' haC u hu
            simp only [List.head?_cons, Option.some.injEq] at ha'; subst ha'
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact haC
            · cases rest with
              | nil => simp at hu'
              | cons b rest' =>
                have hbC : b ∈ HoleDetour.step8Comp B c₀ := by
                  simp only [HoleDetour.step8Comp, mem_filter] at haC ⊢
                  exact ⟨hLB b (by simp), Relation.EqvGen.trans _ _ _ haC.2
                    (Relation.EqvGen.rel a b ⟨hLB a (by simp), hLB b (by simp), hp.1⟩)⟩
                exact ihL hp.2 (fun x hx => hLB x (List.mem_cons_of_mem a hx)) b rfl hbC u hu'
        exact haux γ hpath hγB c₀ hhead (HoleDetour.mem_step8Comp_self hc₀)
      have hcross : ∀ L : List (ZPt d), TreeSparsity.IsStepPath 8 L →
          (∀ u ∈ L, u ∈ HoleDetour.step8Comp B c₀) →
          (∃ a, L.head? = some a ∧ a ∈ K) → (∃ b, L.getLast? = some b ∧ b ∉ K) →
          ∃ u ∈ K, ∃ v ∈ HoleDetour.step8Comp B c₀, v ∉ K ∧ linfDist u v ≤ 8 := by
        intro L; induction L with
        | nil => intro hp; simp [TreeSparsity.IsStepPath] at hp
        | cons a rest ihL =>
          intro hp hLC ⟨a0, ha0, ha0K⟩ ⟨b0, hb0, hb0nK⟩
          simp only [List.head?_cons, Option.some.injEq] at ha0; subst ha0
          cases rest with
          | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hb0; subst hb0; exact absurd ha0K hb0nK
          | cons b rest' =>
            by_cases hbK : b ∈ K
            · rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hb0
              exact ihL hp.2 (fun x hx => hLC x (List.mem_cons_of_mem a hx)) ⟨b, rfl, hbK⟩ ⟨b0, hb0, hb0nK⟩
            · exact ⟨a, ha0K, b, hLC b (by simp), hbK, hp.1⟩
      obtain ⟨u, huK, v, hvC, hvnK, huv⟩ := hcross γ hpath hγC ⟨c₀, hhead, hc₀K⟩ ⟨w, hlast, hwK⟩
      refine ⟨insert v K, insert_subset hvC hKC, mem_insert_of_mem hc₀K,
        by rw [card_insert_of_notMem hvnK, hKcard], fun z hz => ?_⟩
      rcases mem_insert.mp hz with hzv | hzK
      · rw [hzv]; have htri := linfDist_triangle c₀ u v; have hdu := hKdist u huK; omega
      · have := hKdist z hzK; omega

lemma fillHoles_fourNhbd_dist_le {d : ℕ} (C : Finset (ZPt d)) (c₀ : ZPt d)
    (hCne : C.Nonempty) (R : ℕ) (hR : ∀ c ∈ C, linfDist c₀ c ≤ R)
    {u : ZPt d} (hu : u ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C)) :
    linfDist c₀ u ≤ R + 4 := by
  have hDne : (HoleDetour.fourNhbd C).Nonempty := by
    obtain ⟨c, hc⟩ := hCne
    exact ⟨c, (HoleDetour.mem_fourNhbd_iff C c).mpr ⟨c, hc, by change linfDist c c ≤ 4; simp [linfDist_self]⟩⟩
  have hbox := (HoleDetour.mem_rectBox_iff _ _ _).mp
    (HoleDetour.fillHoles_subset_bbox (HoleDetour.fourNhbd C) hDne hu)
  unfold linfDist; rw [Finset.sup_le_iff]; intro i _
  obtain ⟨hlo, hhi⟩ := hbox i
  obtain ⟨d₁, hd₁, hd₁eq⟩ := Finset.exists_mem_eq_inf' hDne (fun y : ZPt d => y i)
  obtain ⟨d₂, hd₂, hd₂eq⟩ := Finset.exists_mem_eq_sup' hDne (fun y : ZPt d => y i)
  obtain ⟨c₁, hc₁, hc₁d⟩ := (HoleDetour.mem_fourNhbd_iff C d₁).mp hd₁
  obtain ⟨c₂, hc₂, hc₂d⟩ := (HoleDetour.mem_fourNhbd_iff C d₂).mp hd₂
  change linfDist c₁ d₁ ≤ 4 at hc₁d; change linfDist c₂ d₂ ≤ 4 at hc₂d
  have h1 : (c₀ i - d₁ i).natAbs ≤ R + 4 :=
    (coord_diff_natAbs_le_linfDist c₀ d₁ i).trans
      ((linfDist_triangle c₀ c₁ d₁).trans (by have := hR c₁ hc₁; omega))
  have h2 : (c₀ i - d₂ i).natAbs ≤ R + 4 :=
    (coord_diff_natAbs_le_linfDist c₀ d₂ i).trans
      ((linfDist_triangle c₀ c₂ d₂).trans (by have := hR c₂ hc₂; omega))
  unfold HoleDetour.bboxMin at hlo; unfold HoleDetour.bboxMax at hhi
  rw [hd₁eq] at hlo; rw [hd₂eq] at hhi
  omega

lemma fillHoles_fourNhbd_diam_le {d : ℕ} (C : Finset (ZPt d)) (hCne : C.Nonempty)
    {u v : ZPt d} (hu : u ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C))
    (hv : v ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C)) :
    ∃ c₁ ∈ C, ∃ c₂ ∈ C, linfDist u v ≤ linfDist c₁ c₂ + 8 := by
  have hDne : (HoleDetour.fourNhbd C).Nonempty := by
    obtain ⟨c, hc⟩ := hCne
    exact ⟨c, (HoleDetour.mem_fourNhbd_iff C c).mpr ⟨c, hc, by change linfDist c c ≤ 4; simp [linfDist_self]⟩⟩
  have hbu := (HoleDetour.mem_rectBox_iff _ _ _).mp
    (HoleDetour.fillHoles_subset_bbox (HoleDetour.fourNhbd C) hDne hu)
  have hbv := (HoleDetour.mem_rectBox_iff _ _ _).mp
    (HoleDetour.fillHoles_subset_bbox (HoleDetour.fourNhbd C) hDne hv)
  by_cases hd0 : d = 0
  · subst hd0; obtain ⟨c, hc⟩ := hCne; exact ⟨c, hc, c, hc, by simp [linfDist]⟩
  · have hne_fin : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨i, _, himax⟩ := Finset.exists_max_image univ (fun j : Fin d => (u j - v j).natAbs) hne_fin
    have hdist_eq : linfDist u v = (u i - v i).natAbs :=
      le_antisymm (Finset.sup_le (fun j hj => himax j hj)) (coord_diff_natAbs_le_linfDist u v i)
    obtain ⟨d₁, hd₁, hd₁eq⟩ := Finset.exists_mem_eq_inf' hDne (fun y : ZPt d => y i)
    obtain ⟨d₂, hd₂, hd₂eq⟩ := Finset.exists_mem_eq_sup' hDne (fun y : ZPt d => y i)
    obtain ⟨c₁, hc₁, hc₁d⟩ := (HoleDetour.mem_fourNhbd_iff C d₁).mp hd₁
    obtain ⟨c₂, hc₂, hc₂d⟩ := (HoleDetour.mem_fourNhbd_iff C d₂).mp hd₂
    change linfDist c₁ d₁ ≤ 4 at hc₁d; change linfDist c₂ d₂ ≤ 4 at hc₂d
    refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
    rw [hdist_eq]
    have h1 := hbu i; have h2 := hbv i
    unfold HoleDetour.bboxMin HoleDetour.bboxMax at h1 h2
    rw [hd₁eq, hd₂eq] at h1 h2
    have ha : (c₁ i - d₁ i).natAbs ≤ 4 := (coord_diff_natAbs_le_linfDist c₁ d₁ i).trans hc₁d
    have hb : (c₂ i - d₂ i).natAbs ≤ 4 := (coord_diff_natAbs_le_linfDist c₂ d₂ i).trans hc₂d
    have hc : (c₁ i - c₂ i).natAbs ≤ linfDist c₁ c₂ := coord_diff_natAbs_le_linfDist c₁ c₂ i
    omega

/-! ## Section 2: Torus-to-`Z^d` Lift Around Anchor `x` -/

def IsSparseTorus (d l : ℕ) (M0 α : ℝ) (S : Finset (X d l)) : Prop :=
  ∀ (z : X d l) (u : ℕ),
    ((S.filter (fun y => torusDist d (l + 3) z y ≤ u)).card : ℝ) ≤ M0 * (1 + (u : ℝ)) ^ α

def liftCoord (m : ℕ) (a : ZMod m) : ℤ :=
  if a.val ≤ (-a).val then (a.val : ℤ) else -((-a).val : ℤ)

private lemma zmod_val_add_neg_val {m : ℕ} [NeZero m] {a : ZMod m} (ha : a ≠ 0) :
    a.val + (-a).val = m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (-a).val < m := ZMod.val_lt (-a)
  have h1pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
  have h2pos : 0 < (-a).val := Nat.pos_of_ne_zero (fun h0 =>
    ha (neg_eq_zero.mp ((ZMod.val_eq_zero (-a)).mp h0)))
  have hmod : (a.val + (-a).val) % m = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
  have hq1 : q = 1 := by nlinarith
  rw [hq, hq1, mul_one]

lemma liftCoord_cast (m : ℕ) [NeZero m] (a : ZMod m) :
    ((liftCoord m a : ℤ) : ZMod m) = a := by
  unfold liftCoord; split_ifs <;> simp

lemma liftCoord_natAbs (m : ℕ) (a : ZMod m) :
    (liftCoord m a).natAbs = zmodDist m a := by
  unfold liftCoord zmodDist
  split_ifs with h
  · rw [Int.natAbs_natCast, min_eq_left h]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge h)]

lemma zmodDist_intCast_eq_of_two_mul_le (m : ℕ) [NeZero m] (k : ℤ)
    (hk : 2 * k.natAbs ≤ m) : zmodDist m (k : ZMod m) = k.natAbs := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hk0 : k = 0
  · subst hk0; simp [zmodDist_zero]
  · have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    have hlt : k.natAbs < m := by omega
    by_cases hkn : 0 ≤ k
    · have hkcast : (k : ZMod m) = (k.natAbs : ZMod m) := by rw [← Int.natAbs_of_nonneg hkn]; simp
      have hne : (k : ZMod m) ≠ 0 := by
        rw [hkcast]; intro h0; have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this; omega
      have hv : (k : ZMod m).val = k.natAbs := by rw [hkcast, ZMod.val_natCast_of_lt hlt]
      have hnv : (-(k : ZMod m)).val = m - k.natAbs := by have := zmod_val_add_neg_val hne; omega
      unfold zmodDist; rw [hv, hnv]; omega
    · have hkcast : (-(k : ZMod m)) = (k.natAbs : ZMod m) := by
        rw [← Int.cast_neg, ← Int.natAbs_of_nonneg (show 0 ≤ -k by omega), Int.natAbs_neg]; simp
      have hne : (k : ZMod m) ≠ 0 := by
        intro h0; have h0' : (-(k : ZMod m)) = 0 := by rw [h0, neg_zero]
        rw [hkcast] at h0'; have := congrArg ZMod.val h0'
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this; omega
      have hnv : (-(k : ZMod m)).val = k.natAbs := by rw [hkcast, ZMod.val_natCast_of_lt hlt]
      have hv : (k : ZMod m).val = m - k.natAbs := by have := zmod_val_add_neg_val hne; omega
      unfold zmodDist; rw [hv, hnv]; omega

lemma liftCoord_intCast_of_two_mul_lt (m : ℕ) [NeZero m] (k : ℤ)
    (hk : 2 * k.natAbs < m) : liftCoord m (k : ZMod m) = k := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hk0 : k = 0
  · subst hk0; simp [liftCoord]
  · have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    have hlt : k.natAbs < m := by omega
    by_cases hkn : 0 ≤ k
    · have hkcast : (k : ZMod m) = (k.natAbs : ZMod m) := by rw [← Int.natAbs_of_nonneg hkn]; simp
      have hne : (k : ZMod m) ≠ 0 := by
        rw [hkcast]; intro h0; have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this; omega
      have hv : (k : ZMod m).val = k.natAbs := by rw [hkcast, ZMod.val_natCast_of_lt hlt]
      have hnv : (-(k : ZMod m)).val = m - k.natAbs := by have := zmod_val_add_neg_val hne; omega
      unfold liftCoord; rw [hv, hnv, ite_eq_left_iff.mpr (fun h => absurd (by omega) h), Int.natAbs_of_nonneg hkn]
    · have hkcast : (-(k : ZMod m)) = (k.natAbs : ZMod m) := by
        rw [← Int.cast_neg, ← Int.natAbs_of_nonneg (show 0 ≤ -k by omega), Int.natAbs_neg]; simp
      have hne : (k : ZMod m) ≠ 0 := by
        intro h0; have h0' : (-(k : ZMod m)) = 0 := by rw [h0, neg_zero]
        rw [hkcast] at h0'; have := congrArg ZMod.val h0'
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this; omega
      have hnv : (-(k : ZMod m)).val = k.natAbs := by rw [hkcast, ZMod.val_natCast_of_lt hlt]
      have hv : (k : ZMod m).val = m - k.natAbs := by have := zmod_val_add_neg_val hne; omega
      unfold liftCoord; rw [hv, hnv, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      have : (k.natAbs : ℤ) = -k := by
        have := Int.natAbs_of_nonneg (show 0 ≤ -k by omega); rwa [Int.natAbs_neg] at this
      omega

def liftPt (d l : ℕ) (x y : X d l) : ZPt d :=
  fun i => liftCoord (l + 3) (y i - x i)

def projPt (d l : ℕ) (x : X d l) (z : ZPt d) : X d l :=
  fun i => x i + (z i : ZMod (l + 3))

theorem linfDist_liftPt_zero (d l : ℕ) (x y : X d l) :
    linfDist (liftPt d l x y) 0 = torusDist d (l + 3) y x := by
  unfold linfDist torusDist liftPt; congr 1; funext i
  simp only [Pi.zero_apply, sub_zero, liftCoord_natAbs]

theorem linfDist_zero_liftPt (d l : ℕ) (x y : X d l) :
    linfDist 0 (liftPt d l x y) = torusDist d (l + 3) x y := by
  rw [linfDist_comm, linfDist_liftPt_zero, torusDist_comm]

theorem projPt_liftPt (d l : ℕ) (x y : X d l) :
    projPt d l x (liftPt d l x y) = y := by
  have : NeZero (l + 3) := neZero_add_three l
  funext i; simp only [projPt, liftPt, liftCoord_cast, add_sub_cancel]

theorem liftPt_projPt_of_le (d l : ℕ) (x : X d l) {z : ZPt d}
    (hz : linfDist 0 z ≤ (l + 3) / 4) :
    liftPt d l x (projPt d l x z) = z := by
  have : NeZero (l + 3) := neZero_add_three l
  funext i; simp only [liftPt, projPt, add_sub_cancel_left]
  have hi : (z i).natAbs ≤ (l + 3) / 4 := (coord_natAbs_le_linfDist_zero z i).trans hz
  exact liftCoord_intCast_of_two_mul_lt (l + 3) (z i) (by omega)

theorem projPt_zero (d l : ℕ) (x : X d l) : projPt d l x 0 = x := by
  funext i; simp [projPt]

theorem projPt_add_eVec (d l : ℕ) (x : X d l) (z : ZPt d) (j : Fin d) :
    projPt d l x (z + LatticeNash.eVec d j) = projPt d l x z + eVecT d (l + 3) j := by
  funext i; by_cases hij : i = j
  · subst hij; simp [projPt, LatticeNash.eVec, eVecT, add_assoc]
  · simp [projPt, LatticeNash.eVec, eVecT, hij]

theorem projPt_sub_eVec (d l : ℕ) (x : X d l) (z : ZPt d) (j : Fin d) :
    projPt d l x (z - LatticeNash.eVec d j) = projPt d l x z - eVecT d (l + 3) j := by
  funext i; by_cases hij : i = j
  · subst hij; simp [projPt, LatticeNash.eVec, eVecT, sub_eq_add_neg, add_assoc]
  · simp [projPt, LatticeNash.eVec, eVecT, hij]

theorem torusDist_projPt_le (d l : ℕ) (x : X d l) (z₁ z₂ : ZPt d) :
    torusDist d (l + 3) (projPt d l x z₁) (projPt d l x z₂) ≤ linfDist z₁ z₂ := by
  have : NeZero (l + 3) := neZero_add_three l
  unfold torusDist linfDist; rw [Finset.sup_le_iff]; intro i _
  have hsub : projPt d l x z₁ i - projPt d l x z₂ i = ((z₁ i - z₂ i : ℤ) : ZMod (l + 3)) := by
    simp only [projPt, Int.cast_sub]; ring
  rw [hsub]
  exact (zmodDist_intCast_le (l + 3) (z₁ i - z₂ i)).trans
    (le_sup (f := fun j : Fin d => (z₁ j - z₂ j).natAbs) (mem_univ i))

theorem torusDist_projPt_eq (d l : ℕ) (x : X d l) {z₁ z₂ : ZPt d}
    (h1 : linfDist 0 z₁ ≤ (l + 3) / 4) (h2 : linfDist 0 z₂ ≤ (l + 3) / 4) :
    torusDist d (l + 3) (projPt d l x z₁) (projPt d l x z₂) = linfDist z₁ z₂ := by
  have : NeZero (l + 3) := neZero_add_three l
  unfold torusDist linfDist; congr 1; funext i
  have hsub : projPt d l x z₁ i - projPt d l x z₂ i = ((z₁ i - z₂ i : ℤ) : ZMod (l + 3)) := by
    simp only [projPt, Int.cast_sub]; ring
  rw [hsub]
  have hi1 : (z₁ i).natAbs ≤ (l + 3) / 4 := (coord_natAbs_le_linfDist_zero z₁ i).trans h1
  have hi2 : (z₂ i).natAbs ≤ (l + 3) / 4 := (coord_natAbs_le_linfDist_zero z₂ i).trans h2
  have hdiff : (z₁ i - z₂ i).natAbs ≤ (z₁ i).natAbs + (z₂ i).natAbs := by
    rw [sub_eq_add_neg]; exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])
  exact zmodDist_intCast_eq_of_two_mul_le (l + 3) (z₁ i - z₂ i) (by omega)

theorem l1Adj_projPt_iff (d l : ℕ) (x : X d l) {z₁ z₂ : ZPt d}
    (h1 : linfDist 0 z₁ ≤ (l + 3) / 4) (h2 : linfDist 0 z₂ ≤ (l + 3) / 4) :
    (∃ j : Fin d, projPt d l x z₂ = projPt d l x z₁ + eVecT d (l + 3) j ∨
      projPt d l x z₁ = projPt d l x z₂ + eVecT d (l + 3) j) ↔
    HoleDetour.l1Adj z₁ z₂ := by
  have : NeZero (l + 3) := neZero_add_three l
  rw [holeL1Adj_iff_nashL1Adj, LatticeNash.l1Adj_iff_exists_eVec]
  have hcoord : ∀ (a b : ZPt d) (j : Fin d),
      linfDist 0 a ≤ (l + 3) / 4 → linfDist 0 b ≤ (l + 3) / 4 →
      (projPt d l x b = projPt d l x a + eVecT d (l + 3) j ↔ b = a + LatticeNash.eVec d j) := by
    intro a b j ha hb
    constructor
    · intro heq; funext i; have hi := congrFun heq i
      have ha_i : (a i).natAbs ≤ (l + 3) / 4 := (coord_natAbs_le_linfDist_zero a i).trans ha
      have hb_i : (b i).natAbs ≤ (l + 3) / 4 := (coord_natAbs_le_linfDist_zero b i).trans hb
      set diff : ℤ := b i - a i - LatticeNash.eVec d j i
      have hcast0 : (diff : ZMod (l + 3)) = 0 := by
        simp only [projPt, Pi.add_apply, eVecT] at hi
        dsimp only [diff, LatticeNash.eVec]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, Int.cast_sub, Int.cast_one] at hi ⊢
          have : (b i : ZMod (l + 3)) = (a i : ZMod (l + 3)) + 1 := by
            exact add_left_cancel (by rw [← add_assoc]; exact hi)
          rw [this]; ring
        · simp only [hij, ↓reduceIte, add_zero, sub_zero, Int.cast_sub] at hi ⊢
          have : (b i : ZMod (l + 3)) = (a i : ZMod (l + 3)) := add_left_cancel hi
          rw [this, sub_self]
      have hev : (LatticeNash.eVec d j i).natAbs ≤ 1 := by
        unfold LatticeNash.eVec; split_ifs <;> decide
      have hsmall : diff.natAbs < l + 3 := by
        have hba : (b i - a i).natAbs ≤ (b i).natAbs + (a i).natAbs := by
          rw [sub_eq_add_neg]; exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])
        have hd1 : diff.natAbs ≤ (b i - a i).natAbs + (LatticeNash.eVec d j i).natAbs := by
          dsimp only [diff]; rw [sub_eq_add_neg]
          exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])
        omega
      have hzero : diff = 0 := by
        have hdvd : ((l + 3 : ℕ) : ℤ) ∣ diff := (ZMod.intCast_zmod_eq_zero_iff_dvd diff (l + 3)).mp hcast0
        have hnat : (l + 3) ∣ diff.natAbs := Int.natCast_dvd.mp hdvd
        exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hnat hsmall)
      simp only [Pi.add_apply]; dsimp only [diff] at hzero; omega
    · intro heq; rw [heq, projPt_add_eVec]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.imp (hcoord z₁ z₂ j h1 h2).mp (hcoord z₂ z₁ j h2 h1).mp⟩,
    fun ⟨j, hj⟩ => ⟨j, hj.imp (hcoord z₁ z₂ j h1 h2).mpr (hcoord z₂ z₁ j h2 h1).mpr⟩⟩

def liftBlocked (d l : ℕ) (x : X d l) (B : Finset (X d l)) : Finset (ZPt d) :=
  (B.filter (fun y => torusDist d (l + 3) x y ≤ (l + 3) / 4)).image (liftPt d l x)

theorem mem_liftBlocked_iff (d l : ℕ) (x : X d l) (B : Finset (X d l)) (z : ZPt d) :
    z ∈ liftBlocked d l x B ↔ linfDist 0 z ≤ (l + 3) / 4 ∧ projPt d l x z ∈ B := by
  simp only [liftBlocked, mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hyB, hyd⟩, rfl⟩
    exact ⟨by rwa [linfDist_zero_liftPt], by rwa [projPt_liftPt]⟩
  · rintro ⟨hz, hyB⟩
    refine ⟨projPt d l x z, ⟨hyB, ?_⟩, liftPt_projPt_of_le d l x hz⟩
    have h0 : torusDist d (l + 3) (projPt d l x 0) (projPt d l x z) = linfDist 0 z :=
      torusDist_projPt_eq d l x (by rw [linfDist_self]; exact Nat.zero_le _) hz
    rw [projPt_zero] at h0; rw [h0]; exact hz

theorem liftBlocked_subset_boxZ (d l : ℕ) (x : X d l) (B : Finset (X d l)) :
    liftBlocked d l x B ⊆ boxZ d 0 ((l + 3) / 4) := fun z hz =>
  (mem_boxZ_iff 0 z _).mpr ((mem_liftBlocked_iff d l x B z).mp hz).1

theorem isSparseTorus_projPt_of_isSparse (d l : ℕ) (x : X d l) {M0 α : ℝ}
    {S : Finset (ZPt d)} (hS_sub : S ⊆ boxZ d 0 ((l + 3) / 4))
    (hS_sp : TreeSparsity.IsSparse M0 α S) :
    IsSparseTorus d l M0 α (S.image (projPt d l x)) ∧
      (S.image (projPt d l x)).card = S.card := by
  have : NeZero (l + 3) := neZero_add_three l
  have hinj : Set.InjOn (projPt d l x) (S : Set (ZPt d)) := fun a ha b hb hab => by
    have h1 := liftPt_projPt_of_le d l x ((mem_boxZ_iff 0 a _).mp (hS_sub ha))
    have h2 := liftPt_projPt_of_le d l x ((mem_boxZ_iff 0 b _).mp (hS_sub hb))
    rw [← h1, ← h2, hab]
  refine ⟨?_, card_image_of_injOn hinj⟩
  intro z u
  let F : Finset (ZPt d) := S.filter (fun s => torusDist d (l + 3) z (projPt d l x s) ≤ u)
  have hfilt_eq : (S.image (projPt d l x)).filter (fun y => torusDist d (l + 3) z y ≤ u) =
      F.image (projPt d l x) := by
    ext y; simp only [F, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hd⟩; exact ⟨s, ⟨hs, hd⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hd⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, hd⟩
  rw [hfilt_eq, card_image_of_injOn (hinj.mono (fun s hs => (mem_filter.mp hs).1))]
  by_cases hF : F.Nonempty
  · let w : ZPt d := fun i => F.inf' hF (fun s => s i) + (u : ℤ)
    have hsub : F ⊆ S.filter (fun s => linfDist w s ≤ u) := by
      intro s hs; rcases mem_filter.mp hs with ⟨hsS, hsdist⟩
      refine mem_filter.mpr ⟨hsS, ?_⟩
      unfold linfDist; rw [Finset.sup_le_iff]; intro i _
      obtain ⟨s₀, hs₀F, hs₀min⟩ := Finset.exists_mem_eq_inf' hF (fun t : ZPt d => t i)
      rcases mem_filter.mp hs₀F with ⟨hs₀S, hs₀dist⟩
      have hge : s₀ i ≤ s i := hs₀min ▸ Finset.inf'_le (f := fun t : ZPt d => t i) hs
      have hdist_s0s : linfDist s₀ s ≤ 2 * u := by
        rw [← torusDist_projPt_eq d l x ((mem_boxZ_iff 0 s₀ _).mp (hS_sub hs₀S))
          ((mem_boxZ_iff 0 s _).mp (hS_sub hsS))]
        have htri := torusDist_triangle d (l + 3) (projPt d l x s₀) z (projPt d l x s)
        rw [torusDist_comm d (l + 3) (projPt d l x s₀) z] at htri; omega
      have hdiff : (s₀ i - s i).natAbs ≤ 2 * u := (coord_diff_natAbs_le_linfDist s₀ s i).trans hdist_s0s
      dsimp only [w]; rw [hs₀min]; omega
    exact (by exact_mod_cast card_le_card hsub : (F.card : ℝ) ≤ _).trans (hS_sp w u)
  · have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hF0, card_empty, Nat.cast_zero]
    have hM0_nn : 0 ≤ M0 := by
      have h0 := hS_sp 0 0; simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one] at h0
      exact le_trans (Nat.cast_nonneg _) h0
    exact mul_nonneg hM0_nn (Real.rpow_nonneg (by positivity) _)

/-! ## Section 3: Cluster Radius Tail (eq 9), Regular Slice Bound (eq 10), and Diameters -/

noncomputable def α_sp : ℝ := 1 / 20
def h0_sp : ℕ := 128
def b_sp : ℕ := 2 ^ 20
noncomputable def M0_sp (d : ℕ) : ℝ := max (2 * (d : ℝ)) 1
noncomputable def p_thresh (d : ℕ) : ℝ :=
  Real.exp (-1) / TreeSparsity.treeCountBase d h0_sp b_sp

lemma p_thresh_pos (d : ℕ) : 0 < p_thresh d := by
  unfold p_thresh TreeSparsity.treeCountBase h0_sp b_sp; positivity

noncomputable def γ9 : ℝ := Real.log 2 / Real.log (b_sp : ℝ)
noncomputable def c9 : ℝ := ((h0_sp * b_sp : ℕ) : ℝ) ^ (-γ9)
noncomputable def C9 : ℝ := Real.exp (c9 * (h0_sp : ℝ) ^ γ9)

lemma γ9_pos : 0 < γ9 := by
  unfold γ9 b_sp; exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma c9_pos : 0 < c9 := by
  unfold c9 h0_sp b_sp; exact Real.rpow_pos_of_pos (by positivity) _

lemma C9_pos : 0 < C9 := Real.exp_pos _

private lemma max_one_h0_le_M0_sp (d : ℕ) :
    max 1 ((16 / (h0_sp : ℝ)) ^ α_sp) ≤ M0_sp d := by
  have h1 : (16 / (h0_sp : ℝ)) ^ α_sp ≤ 1 := by
    unfold h0_sp α_sp; exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  rw [max_eq_left h1]; exact le_max_right _ _

private lemma b_sp_rpow_α_sp : (2 : ℝ) ≤ (b_sp : ℝ) ^ α_sp := by
  unfold b_sp α_sp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 20,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

open Classical in
theorem cluster_tail_torus_eq9 {Ω : Type*} [Fintype Ω] {d l : ℕ} (_hd : 3 ≤ d)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (z : ZPt d) (h : ℕ) :
    ∑ ω ∈ univ.filter (fun ω : Ω =>
        G ω ∧ z ∈ liftBlocked d l x (B ω) ∧
          ∃ w' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z, h ≤ linfDist z w'),
      w ω ≤ C9 * Real.exp (-c9 * (h : ℝ) ^ γ9) := by
  let bad : Ω → ZPt d → Prop := fun ω u => G ω ∧ u ∈ liftBlocked d l x (B ω)
  have htree_p : TreeSparsity.treeCountBase d h0_sp b_sp * p ≤ Real.exp (-1) := by
    have htb : 0 < TreeSparsity.treeCountBase d h0_sp b_sp := by
      unfold TreeSparsity.treeCountBase h0_sp b_sp; positivity
    have h1 := mul_le_mul_of_nonneg_left hp (le_of_lt htb)
    unfold p_thresh at h1; rwa [mul_div_cancel₀ _ (ne_of_gt htb)] at h1
  have hspZ : ∀ S : Finset (ZPt d),
      TreeSparsity.IsSparse (max 1 ((16 / (h0_sp : ℝ)) ^ α_sp)) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => ∀ u ∈ S, bad ω u), w ω ≤ p ^ S.card := by
    intro S hS
    by_cases hSsub : S ⊆ boxZ d 0 ((l + 3) / 4)
    · by_cases hSne : S.Nonempty
      · have hS_M0 : TreeSparsity.IsSparse (M0_sp d) α_sp S := fun z' u =>
          (hS z' u).trans (mul_le_mul_of_nonneg_right (max_one_h0_le_M0_sp d)
            (Real.rpow_nonneg (by positivity) _))
        obtain ⟨hTsp, hTcard⟩ := isSparseTorus_projPt_of_isSparse d l x hSsub hS_M0
        have hfilt : univ.filter (fun ω => ∀ u ∈ S, bad ω u) =
            univ.filter (fun ω => G ω ∧ S.image (projPt d l x) ⊆ B ω) := by
          ext ω; simp only [mem_filter, mem_univ, true_and, bad, Finset.image_subset_iff]
          constructor
          · intro hall; obtain ⟨u₀, hu₀⟩ := hSne
            exact ⟨(hall u₀ hu₀).1, fun u hu => ((mem_liftBlocked_iff d l x (B ω) u).mp (hall u hu).2).2⟩
          · rintro ⟨hG, hsub⟩ u hu
            exact ⟨hG, (mem_liftBlocked_iff d l x (B ω) u).mpr
              ⟨(mem_boxZ_iff 0 u _).mp (hSsub hu), hsub u hu⟩⟩
        rw [hfilt, ← hTcard]; exact hsparse (S.image (projPt d l x)) hTsp
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hS0
        simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true_of_mem,
          mem_univ, card_empty, pow_zero]
        exact le_of_eq hw_sum
    · have hex : ∃ u₀ ∈ S, ¬ linfDist 0 u₀ ≤ (l + 3) / 4 := by
        by_contra hall; push Not at hall
        exact hSsub (fun u hu => (mem_boxZ_iff 0 u _).mpr (hall u hu))
      rcases hex with ⟨u₀, hu₀, hu₀out⟩
      have hemp : univ.filter (fun ω => ∀ u ∈ S, bad ω u) = ∅ := by
        rw [filter_eq_empty_iff]; intro ω _ hall
        exact hu₀out ((mem_liftBlocked_iff d l x (B ω) u₀).mp (hall u₀ hu₀).2).1
      rw [hemp, sum_empty]; exact pow_nonneg hp0 S.card
  have htail := TreeSparsity.cluster_radius_tail (d := d) (R := 8) (h0 := h0_sp) (b := b_sp)
    (α := α_sp) (p := p) (by unfold h0_sp; omega) (by unfold h0_sp; omega)
    (by unfold b_sp; omega) (by unfold α_sp; norm_num) b_sp_rpow_α_sp
    w hw_nn hw_sum bad hp0 htree_p (fun S hS => by convert hspZ S hS) z h
  have hsub : univ.filter (fun ω : Ω =>
        G ω ∧ z ∈ liftBlocked d l x (B ω) ∧
          ∃ w' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z, h ≤ linfDist z w') ⊆
      univ.filter (fun ω : Ω =>
        ∃ γ : List (ZPt d), TreeSparsity.IsStepPath 8 γ ∧ γ.head? = some z ∧
          (∀ u ∈ γ, bad ω u) ∧ (∃ u ∈ γ, h ≤ linfDist z u)) := by
    intro ω hω
    rcases (mem_filter.mp hω).2 with ⟨hG, hzB, w', hw'C, hdist⟩
    obtain ⟨γ, hpath, hhead, hlast, hγB⟩ := step8Comp_exists_path (liftBlocked d l x (B ω)) hzB hw'C
    have hw'mem : w' ∈ γ := by
      have hne : γ ≠ [] := by intro he; subst he; simp at hhead
      have hgl : γ.getLast hne = w' := by
        rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
      exact hgl ▸ List.getLast_mem hne
    exact mem_filter.mpr ⟨mem_univ ω, γ, hpath, hhead, fun u hu => ⟨hG, hγB u hu⟩, w', hw'mem, hdist⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hw_nn ω)).trans htail

def A0 (d : ℕ) : ℕ := 100 * d

def isRegularAt (d l A : ℕ) (x : X d l) (B : Finset (X d l)) : Prop :=
  let BL := liftBlocked d l x B
  (∀ z ∈ boxZ d 0 (11 * A), (boxZ d z (LatticeNash.M_star d) ∩ BL).card < 2 * d) ∧
  (∀ z ∈ BL, 10 * A < linfDist 0 z →
    ∀ w ∈ HoleDetour.step8Comp BL z,
      (linfDist z w : ℝ) ≤ (1 + (linfDist 0 z : ℝ)) ^ (1 / (100 * (d : ℝ))))

noncomputable def ξ10 (d : ℕ) : ℝ := γ9 / (100 * (d : ℝ))
noncomputable def c10 (_d : ℕ) : ℝ := c9 / 2
noncomputable def C10 (d : ℕ) : ℝ :=
  let k := Nat.ceil (((d : ℝ) + 1) / ξ10 d)
  (23 : ℝ) ^ d * (Nat.choose ((2 * LatticeNash.M_star d + 1) ^ d) (2 * d) : ℝ) +
    C9 * (2 * (4 : ℝ) ^ d) * ((k.factorial : ℝ) / (c10 d) ^ k)

lemma ξ10_pos {d : ℕ} (hd : 1 ≤ d) : 0 < ξ10 d := by
  unfold ξ10; have := γ9_pos; positivity

lemma c10_pos (d : ℕ) : 0 < c10 d := by
  unfold c10; linarith [c9_pos]

lemma C10_pos {d : ℕ} (_hd : 1 ≤ d) : 0 < C10 d := by
  unfold C10
  have := C9_pos; have := c10_pos d
  have h3 : (0 : ℝ) < ((Nat.ceil (((d : ℝ) + 1) / ξ10 d)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

open Classical in
theorem prob_not_regular_eq10 {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) :
    ∑ ω ∈ univ.filter (fun ω => G ω ∧ ¬ isRegularAt d l A x (B ω)), w ω ≤
      C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) := by
  classical
  have hA1 : 1 ≤ A := by unfold A0 at hA; omega
  set K1 : ℝ := (23 : ℝ) ^ d * (Nat.choose ((2 * LatticeNash.M_star d + 1) ^ d) (2 * d) : ℝ)
  set m10 : ℕ := Nat.ceil (((d : ℝ) + 1) / ξ10 d)
  set facRatio : ℝ := (m10.factorial : ℝ) / (c10 d) ^ m10
  set K2 : ℝ := C9 * (2 * (4 : ℝ) ^ d) * facRatio
  let E1 : Finset Ω := univ.filter (fun ω =>
    G ω ∧ ∃ z ∈ boxZ d 0 (11 * A), 2 * d ≤ (boxZ d z (LatticeNash.M_star d) ∩ liftBlocked d l x (B ω)).card)
  let E2 : Finset Ω := univ.filter (fun ω =>
    G ω ∧ ∃ z ∈ liftBlocked d l x (B ω), 10 * A < linfDist 0 z ∧
      ∃ w' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z,
        (1 + (linfDist 0 z : ℝ)) ^ (1 / (100 * (d : ℝ))) < (linfDist z w' : ℝ))
  have hsplit : univ.filter (fun ω => G ω ∧ ¬ isRegularAt d l A x (B ω)) ⊆ E1 ∪ E2 := by
    intro ω hω; rcases (mem_filter.mp hω).2 with ⟨hG, hnr⟩
    unfold isRegularAt at hnr; rw [not_and_or] at hnr; rw [mem_union]
    rcases hnr with h1 | h2
    · left; push Not at h1; simpa [E1] using And.intro hG h1
    · right; push Not at h2; simpa [E2] using And.intro hG h2
  have hE1 : ∑ ω ∈ E1, w ω ≤ K1 * ((A : ℝ) ^ d * p ^ (2 * d)) := by
    have hpt1 : ∀ ω ∈ E1, w ω ≤
        ∑ z ∈ boxZ d 0 (11 * A),
          ∑ S ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d),
            if G ω ∧ S ⊆ liftBlocked d l x (B ω) then w ω else 0 := by
      intro ω hω
      have hω' : G ω ∧ ∃ z ∈ boxZ d 0 (11 * A),
          2 * d ≤ (boxZ d z (LatticeNash.M_star d) ∩ liftBlocked d l x (B ω)).card := by
        simpa [E1] using hω
      rcases hω' with ⟨hG, z, hz, hcard⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
      have hSmem : S ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d) :=
        mem_powersetCard.mpr ⟨hSsub.trans inter_subset_left, hScard⟩
      have hSbl : S ⊆ liftBlocked d l x (B ω) := hSsub.trans inter_subset_right
      have hinner : w ω ≤ ∑ S' ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d),
          if G ω ∧ S' ⊆ liftBlocked d l x (B ω) then w ω else 0 := by
        have h1 := single_le_sum
          (f := fun S' => if G ω ∧ S' ⊆ liftBlocked d l x (B ω) then w ω else 0)
          (fun _ _ => by split_ifs; exact hw_nn ω; exact le_rfl) hSmem
        simpa [hG, hSbl] using h1
      have houter := single_le_sum
        (f := fun z' => ∑ S' ∈ (boxZ d z' (LatticeNash.M_star d)).powersetCard (2 * d),
          if G ω ∧ S' ⊆ liftBlocked d l x (B ω) then w ω else 0)
        (fun _ _ => sum_nonneg (fun _ _ => by split_ifs; exact hw_nn ω; exact le_rfl)) hz
      exact hinner.trans houter
    have hsum_bound : ∑ ω ∈ E1, w ω ≤
        ∑ z ∈ boxZ d 0 (11 * A),
          ∑ S ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d), p ^ (2 * d) := by
      calc ∑ ω ∈ E1, w ω
          ≤ ∑ ω ∈ E1, ∑ z ∈ boxZ d 0 (11 * A),
              ∑ S ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d),
                if G ω ∧ S ⊆ liftBlocked d l x (B ω) then w ω else 0 := sum_le_sum hpt1
        _ ≤ ∑ ω : Ω, ∑ z ∈ boxZ d 0 (11 * A),
              ∑ S ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d),
                if G ω ∧ S ⊆ liftBlocked d l x (B ω) then w ω else 0 :=
            sum_le_univ_sum_of_nonneg (fun ω => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by
              split_ifs; exact hw_nn ω; exact le_rfl)))
        _ = ∑ z ∈ boxZ d 0 (11 * A),
              ∑ S ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d),
                ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ liftBlocked d l x (B ω)), w ω := by
            rw [sum_comm]; refine sum_congr rfl (fun z _ => ?_)
            rw [sum_comm]; exact sum_congr rfl (fun S _ => (sum_filter _ _).symm)
        _ ≤ ∑ z ∈ boxZ d 0 (11 * A),
              ∑ S ∈ (boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d), p ^ (2 * d) := by
            refine sum_le_sum (fun z _ => sum_le_sum (fun S hS => ?_))
            have hScard : S.card = 2 * d := (mem_powersetCard.mp hS).2
            by_cases hSsub : S ⊆ boxZ d 0 ((l + 3) / 4)
            · have hSsp : TreeSparsity.IsSparse (M0_sp d) α_sp S := fun z' u => by
                have h1 : (S.filter (fun y => linfDist z' y ≤ u)).card ≤ 2 * d :=
                  (card_filter_le _ _).trans (le_of_eq hScard)
                have h2 : (2 * (d : ℝ)) ≤ M0_sp d := le_max_left _ _
                have h3 : (1 : ℝ) ≤ (1 + (u : ℝ)) ^ α_sp :=
                  Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by unfold α_sp; norm_num)
                calc ((S.filter (fun y => linfDist z' y ≤ u)).card : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast h1
                  _ ≤ M0_sp d * 1 := by linarith
                  _ ≤ M0_sp d * (1 + (u : ℝ)) ^ α_sp :=
                      mul_le_mul_of_nonneg_left h3 (le_trans (by positivity) h2)
              obtain ⟨hTsp, hTcard⟩ := isSparseTorus_projPt_of_isSparse d l x hSsub hSsp
              have hfilt : univ.filter (fun ω => G ω ∧ S ⊆ liftBlocked d l x (B ω)) =
                  univ.filter (fun ω => G ω ∧ S.image (projPt d l x) ⊆ B ω) := by
                ext ω; simp only [mem_filter, mem_univ, true_and, Finset.image_subset_iff]
                exact ⟨fun ⟨hG, hsub⟩ => ⟨hG, fun u hu => ((mem_liftBlocked_iff d l x (B ω) u).mp (hsub hu)).2⟩,
                  fun ⟨hG, hsub⟩ => ⟨hG, fun u hu => (mem_liftBlocked_iff d l x (B ω) u).mpr
                    ⟨(mem_boxZ_iff 0 u _).mp (hSsub hu), hsub u hu⟩⟩⟩
              rw [hfilt, ← hScard, ← hTcard]
              convert hsparse (S.image (projPt d l x)) hTsp
            · have hex : ∃ u₀ ∈ S, ¬ linfDist 0 u₀ ≤ (l + 3) / 4 := by
                by_contra hall; push Not at hall
                exact hSsub (fun u hu => (mem_boxZ_iff 0 u _).mpr (hall u hu))
              rcases hex with ⟨u₀, hu₀, hu₀out⟩
              have hemp : univ.filter (fun ω => G ω ∧ S ⊆ liftBlocked d l x (B ω)) = ∅ := by
                rw [filter_eq_empty_iff]; intro ω _ ⟨_, hsub⟩
                exact hu₀out ((mem_liftBlocked_iff d l x (B ω) u₀).mp (hsub hu₀)).1
              rw [hemp, sum_empty]; exact pow_nonneg hp0 _
    have hbox_le : ((boxZ d 0 (11 * A)).card : ℝ) ≤ (23 : ℝ) ^ d * (A : ℝ) ^ d := by
      rw [card_boxZ, ← mul_pow]
      exact_mod_cast Nat.pow_le_pow_left (show 2 * (11 * A) + 1 ≤ 23 * A by omega) d
    have hcard_p : ∀ z : ZPt d,
        ((boxZ d z (LatticeNash.M_star d)).powersetCard (2 * d)).card =
          Nat.choose ((2 * LatticeNash.M_star d + 1) ^ d) (2 * d) := fun z => by
      rw [card_powersetCard, card_boxZ]
    simp only [sum_const, nsmul_eq_mul, hcard_p] at hsum_bound
    calc ∑ ω ∈ E1, w ω
        ≤ ((boxZ d 0 (11 * A)).card : ℝ) *
            ((Nat.choose ((2 * LatticeNash.M_star d + 1) ^ d) (2 * d) : ℝ) * p ^ (2 * d)) := hsum_bound
      _ ≤ ((23 : ℝ) ^ d * (A : ℝ) ^ d) *
            ((Nat.choose ((2 * LatticeNash.M_star d + 1) ^ d) (2 * d) : ℝ) * p ^ (2 * d)) :=
          mul_le_mul_of_nonneg_right hbox_le (by positivity)
      _ = K1 * ((A : ℝ) ^ d * p ^ (2 * d)) := by dsimp only [K1]; ring
  have hE2 : ∑ ω ∈ E2, w ω ≤ K2 * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)) := by
    let Zshell : Finset (ZPt d) := (boxZ d 0 ((l + 3) / 4)).filter (fun z => 10 * A < linfDist 0 z)
    let hr : ZPt d → ℕ := fun z => Nat.ceil ((1 + (linfDist 0 z : ℝ)) ^ (1 / (100 * (d : ℝ))))
    have hpt2 : ∀ ω ∈ E2, w ω ≤
        ∑ z ∈ Zshell,
          if G ω ∧ z ∈ liftBlocked d l x (B ω) ∧
              ∃ w' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z, hr z ≤ linfDist z w'
          then w ω else 0 := by
      intro ω hω
      rcases (mem_filter.mp hω).2 with ⟨hG, z, hzBL, hfar, w', hw'C, hlt⟩
      have hzS : z ∈ Zshell := mem_filter.mpr ⟨liftBlocked_subset_boxZ d l x (B ω) hzBL, hfar⟩
      have hge : hr z ≤ linfDist z w' := Nat.ceil_le.mpr (le_of_lt hlt)
      have h1 := single_le_sum
        (f := fun z' => if G ω ∧ z' ∈ liftBlocked d l x (B ω) ∧
            ∃ w'' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z', hr z' ≤ linfDist z' w''
          then w ω else 0)
        (fun _ _ => by split_ifs; exact hw_nn ω; exact le_rfl) hzS
      have hcond : G ω ∧ z ∈ liftBlocked d l x (B ω) ∧
          ∃ w'' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z, hr z ≤ linfDist z w'' :=
        ⟨hG, hzBL, w', hw'C, hge⟩
      simpa [hcond] using h1
    have hfac_nn : 0 ≤ facRatio := by dsimp only [facRatio]; have := c10_pos d; positivity
    have hterm : ∀ z ∈ Zshell,
        C9 * Real.exp (-c9 * (hr z : ℝ) ^ γ9) ≤
          (C9 * facRatio * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) *
            (1 + (linfDist 0 z : ℝ)) ^ (-((d : ℝ) + 1)) := by
      intro z hz
      have hfar : 10 * A < linfDist 0 z := (mem_filter.mp hz).2
      have h1z : (1 : ℝ) ≤ 1 + (linfDist 0 z : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (linfDist 0 z)]
      have hpow_ge : (1 + (linfDist 0 z : ℝ)) ^ (ξ10 d) ≤ (hr z : ℝ) ^ γ9 := by
        have hceil : (1 + (linfDist 0 z : ℝ)) ^ (1 / (100 * (d : ℝ))) ≤ (hr z : ℝ) := Nat.le_ceil _
        have h1 := Real.rpow_le_rpow
          (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + (linfDist 0 z : ℝ)) _)
          hceil (le_of_lt γ9_pos)
        rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + (linfDist 0 z : ℝ))] at h1
        rwa [show 1 / (100 * (d : ℝ)) * γ9 = ξ10 d by unfold ξ10; ring] at h1
      have hAz : (A : ℝ) ^ (ξ10 d) ≤ (1 + (linfDist 0 z : ℝ)) ^ (ξ10 d) :=
        Real.rpow_le_rpow (Nat.cast_nonneg A) (by exact_mod_cast (show A ≤ 1 + linfDist 0 z by omega))
          (le_of_lt (ξ10_pos (by omega)))
      have hexp1 : Real.exp (-c9 * (hr z : ℝ) ^ γ9) ≤
          Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)) *
            Real.exp (-c10 d * (1 + (linfDist 0 z : ℝ)) ^ (ξ10 d)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hc9eq : c9 = c10 d + c10 d := by unfold c10; ring
        have h1 : c10 d * (A : ℝ) ^ (ξ10 d) ≤ c10 d * (hr z : ℝ) ^ γ9 :=
          mul_le_mul_of_nonneg_left (hAz.trans hpow_ge) (le_of_lt (c10_pos d))
        have h2 : c10 d * (1 + (linfDist 0 z : ℝ)) ^ (ξ10 d) ≤ c10 d * (hr z : ℝ) ^ γ9 :=
          mul_le_mul_of_nonneg_left hpow_ge (le_of_lt (c10_pos d))
        rw [hc9eq]; linarith
      have hexp2 : Real.exp (-c10 d * (1 + (linfDist 0 z : ℝ)) ^ (ξ10 d)) ≤
          facRatio * (1 + (linfDist 0 z : ℝ)) ^ (-((d : ℝ) + 1)) :=
        exp_neg_le_div_rpow (c10_pos d) (ξ10_pos (by omega)) h1z ((d : ℝ) + 1)
      have htot := hexp1.trans (mul_le_mul_of_nonneg_left hexp2 (Real.exp_nonneg _))
      have htot2 := mul_le_mul_of_nonneg_left htot (le_of_lt C9_pos)
      calc C9 * Real.exp (-c9 * (hr z : ℝ) ^ γ9)
          ≤ C9 * (Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)) *
              (facRatio * (1 + (linfDist 0 z : ℝ)) ^ (-((d : ℝ) + 1)))) := htot2
        _ = (C9 * facRatio * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) *
              (1 + (linfDist 0 z : ℝ)) ^ (-((d : ℝ) + 1)) := by ring
    calc ∑ ω ∈ E2, w ω
        ≤ ∑ ω ∈ E2, ∑ z ∈ Zshell,
            if G ω ∧ z ∈ liftBlocked d l x (B ω) ∧
                ∃ w' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z, hr z ≤ linfDist z w'
            then w ω else 0 := sum_le_sum hpt2
      _ ≤ ∑ ω : Ω, ∑ z ∈ Zshell,
            if G ω ∧ z ∈ liftBlocked d l x (B ω) ∧
                ∃ w' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z, hr z ≤ linfDist z w'
            then w ω else 0 :=
          sum_le_univ_sum_of_nonneg (fun ω => sum_nonneg (fun _ _ => by
            split_ifs; exact hw_nn ω; exact le_rfl))
      _ = ∑ z ∈ Zshell, ∑ ω ∈ univ.filter (fun ω =>
            G ω ∧ z ∈ liftBlocked d l x (B ω) ∧
              ∃ w' ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) z, hr z ≤ linfDist z w'), w ω := by
          rw [sum_comm]; exact sum_congr rfl (fun _ _ => (sum_filter _ _).symm)
      _ ≤ ∑ z ∈ Zshell, C9 * Real.exp (-c9 * (hr z : ℝ) ^ γ9) :=
          sum_le_sum (fun z _ => by
            convert cluster_tail_torus_eq9 hd w hw_nn hw_sum G B hp0 hp hsparse x z (hr z))
      _ ≤ ∑ z ∈ Zshell,
            (C9 * facRatio * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) *
              (1 + (linfDist 0 z : ℝ)) ^ (-((d : ℝ) + 1)) := sum_le_sum hterm
      _ = (C9 * facRatio * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) *
            ∑ z ∈ Zshell, (1 + (linfDist 0 z : ℝ)) ^ (-((d : ℝ) + 1)) := (mul_sum _ _ _).symm
      _ ≤ (C9 * facRatio * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d))) * (2 * (4 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (sum_boxZ_rpow_neg_le 0 Zshell)
            (mul_nonneg (mul_nonneg (le_of_lt C9_pos) hfac_nn) (Real.exp_nonneg _))
      _ = K2 * Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)) := by dsimp only [K2]; ring
  have hcomb : ∑ ω ∈ univ.filter (fun ω => G ω ∧ ¬ isRegularAt d l A x (B ω)), w ω ≤
      (∑ ω ∈ E1, w ω) + ∑ ω ∈ E2, w ω := by
    have h1 : ∑ ω ∈ univ.filter (fun ω => G ω ∧ ¬ isRegularAt d l A x (B ω)), w ω ≤
        ∑ ω ∈ E1 ∪ E2, w ω := by
      convert sum_le_sum_of_subset_of_nonneg hsplit (fun ω _ _ => hw_nn ω)
    exact h1.trans (sum_union_le_nonneg hw_nn)
  have hK1_nn : 0 ≤ K1 := by positivity
  have hK2_nn : 0 ≤ K2 := by dsimp only [K2, facRatio]; have := C9_pos; have := c10_pos d; positivity
  have hT1_nn : 0 ≤ (A : ℝ) ^ d * p ^ (2 * d) := by positivity
  have hT2_nn : 0 ≤ Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)) := Real.exp_nonneg _
  have hC10 : C10 d = K1 + K2 := rfl
  rw [hC10]
  nlinarith

lemma rpow_inv_100d_plus_six_le {d b' : ℕ} (hd : 3 ≤ d) (hb : 1000 < b') :
    (1 + (b' : ℝ)) ^ (1 / (100 * (d : ℝ))) + 6 ≤ (b' : ℝ) / 15 := by
  have hbR : (1000 : ℝ) < (b' : ℝ) := by exact_mod_cast hb
  have h1b : (1 : ℝ) ≤ 1 + (b' : ℝ) := by linarith
  have hexp : 1 / (100 * (d : ℝ)) ≤ 1 / 2 := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hle_sqrt : (1 + (b' : ℝ)) ^ (1 / (100 * (d : ℝ))) ≤ Real.sqrt (1 + (b' : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1b hexp
  have hsqrt_le : Real.sqrt (1 + (b' : ℝ)) ≤ (b' : ℝ) / 30 := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  linarith

theorem regular_filled_diam_le {d l A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A)
    (x : X d l) (B : Finset (X d l)) (hreg : isRegularAt d l A x B) :
    let BL := liftBlocked d l x B
    ∀ H ∈ HoleDetour.maxFilled BL,
      ((∃ u ∈ H, linfDist 0 u ≤ 10 * A) → ∀ u ∈ H, ∀ v ∈ H, linfDist u v ≤ 16 * d) ∧
      (∃ c₀ ∈ H ∩ BL,
        let b' := linfDist 0 c₀
        (b' ≤ 11 * A → ∀ u ∈ H, ∀ v ∈ H, linfDist u v ≤ 16 * d) ∧
        (10 * A < b' →
          (∀ u ∈ H, ∀ v ∈ H, (linfDist u v : ℝ) ≤ 2 * (1 + (b' : ℝ)) ^ (1 / (100 * (d : ℝ))) + 8) ∧
          (∀ w : ZPt d, (∃ u ∈ H, linfDist u w ≤ 2) → (9 / 10 : ℝ) * (b' : ℝ) ≤ (linfDist 0 w : ℝ)))) := by
  classical
  dsimp only; set BL := liftBlocked d l x B; intro H hH
  obtain ⟨z₀, hz₀BL, rfl⟩ := mem_image.mp (mem_filter.mp hH).1
  set C := HoleDetour.step8Comp BL z₀
  have hCne : C.Nonempty := ⟨z₀, HoleDetour.mem_step8Comp_self hz₀BL⟩
  obtain ⟨c₀, hc₀C, _⟩ := Finset.exists_min_image C (fun c => linfDist 0 c) hCne
  have hc₀BL : c₀ ∈ BL := (mem_filter.mp hc₀C).1
  have hCeq : HoleDetour.step8Comp BL c₀ = C := by
    rcases HoleDetour.step8Comp_eq_or_disjoint BL c₀ z₀ with heq | hdisj
    · exact heq
    · exact absurd hc₀C (Finset.disjoint_left.mp hdisj (HoleDetour.mem_step8Comp_self hc₀BL))
  have hc₀H : c₀ ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C) :=
    HoleDetour.subset_fillHoles _ ((HoleDetour.mem_fourNhbd_iff C c₀).mpr
      ⟨c₀, hc₀C, by change linfDist c₀ c₀ ≤ 4; simp [linfDist_self]⟩)
  set b' := linfDist 0 c₀
  have hsmall : b' ≤ 11 * A →
      ∀ u ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C),
      ∀ v ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C), linfDist u v ≤ 16 * d := by
    intro hb' u hu v hv
    have hcard_lt : C.card < 2 * d := by
      by_contra hge
      obtain ⟨K, hKC, _, hKcard, hKdist⟩ := step8Comp_connected_subset BL hc₀BL (2 * d) (by omega)
        (by rw [hCeq]; omega)
      have hKsub : K ⊆ boxZ d c₀ (LatticeNash.M_star d) ∩ BL := fun y hy => by
        have hyBL : y ∈ BL := (mem_filter.mp (hKC hy)).1
        have hyd : linfDist c₀ y ≤ 8 * (2 * d - 1) := hKdist y hy
        exact mem_inter.mpr ⟨(mem_boxZ_iff _ _ _).mpr (by unfold LatticeNash.M_star; omega), hyBL⟩
      have hlt : (boxZ d c₀ (LatticeNash.M_star d) ∩ BL).card < 2 * d :=
        hreg.1 c₀ ((mem_boxZ_iff 0 c₀ (11 * A)).mpr hb')
      have hle := card_le_card hKsub; omega
    obtain ⟨c₁, hc₁C, c₂, hc₂C, hdiam⟩ := fillHoles_fourNhbd_diam_le C hCne hu hv
    have hc₁BL : c₁ ∈ BL := (mem_filter.mp hc₁C).1
    have hCeq1 : HoleDetour.step8Comp BL c₁ = C := by
      rcases HoleDetour.step8Comp_eq_or_disjoint BL c₁ z₀ with heq | hdisj
      · exact heq
      · exact absurd hc₁C (Finset.disjoint_left.mp hdisj (HoleDetour.mem_step8Comp_self hc₁BL))
    obtain ⟨K, hKC, _, hKcard, hKdist⟩ := step8Comp_connected_subset BL hc₁BL
      (HoleDetour.step8Comp BL c₁).card (by rw [hCeq1]; exact hCne.card_pos) le_rfl
    have hKeq : K = HoleDetour.step8Comp BL c₁ := Finset.eq_of_subset_of_card_le hKC (le_of_eq hKcard.symm)
    have hc12 : linfDist c₁ c₂ ≤ 8 * (C.card - 1) := by
      have := hKdist c₂ (by rw [hKeq, hCeq1]; exact hc₂C); rwa [hCeq1] at this
    omega
  have hlarge : 10 * A < b' →
      (∀ u ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C),
        ∀ v ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C),
          (linfDist u v : ℝ) ≤ 2 * (1 + (b' : ℝ)) ^ (1 / (100 * (d : ℝ))) + 8) ∧
      (∀ w : ZPt d, (∃ u ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C), linfDist u w ≤ 2) →
        (14 / 15 : ℝ) * (b' : ℝ) ≤ (linfDist 0 w : ℝ)) := by
    intro hb'
    have hb'1000 : 1000 < b' := by unfold A0 at hA; omega
    set R : ℕ := Nat.floor ((1 + (b' : ℝ)) ^ (1 / (100 * (d : ℝ))))
    have hR_le : (R : ℝ) ≤ (1 + (b' : ℝ)) ^ (1 / (100 * (d : ℝ))) :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hCrad : ∀ c ∈ C, linfDist c₀ c ≤ R := fun c hc =>
      Nat.le_floor (hreg.2 c₀ hc₀BL hb' c (by rw [hCeq]; exact hc))
    have hHrad : ∀ u ∈ HoleDetour.fillHoles (HoleDetour.fourNhbd C), linfDist c₀ u ≤ R + 4 :=
      fun u hu => fillHoles_fourNhbd_dist_le C c₀ hCne R hCrad hu
    constructor
    · intro u hu v hv
      have hu' := hHrad u hu; have hv' := hHrad v hv
      have htri := linfDist_triangle u c₀ v; rw [linfDist_comm u c₀] at htri
      have hR' : (linfDist u v : ℝ) ≤ 2 * (R : ℝ) + 8 := by exact_mod_cast (show linfDist u v ≤ 2 * R + 8 by omega)
      linarith
    · intro w ⟨u, hu, huw⟩
      have hu' := hHrad u hu
      have htri1 := linfDist_triangle c₀ u w
      have htri2 := linfDist_triangle 0 w c₀; rw [linfDist_comm w c₀] at htri2
      have hreal : (b' : ℝ) ≤ (linfDist 0 w : ℝ) + (R : ℝ) + 6 := by
        exact_mod_cast (show b' ≤ linfDist 0 w + (R + 6) by omega)
      linarith [rpow_inv_100d_plus_six_le hd hb'1000]
  refine ⟨?_, c₀, mem_inter.mpr ⟨hc₀H, hc₀BL⟩, hsmall, fun hb' =>
    ⟨(hlarge hb').1, fun w hw => by linarith [(hlarge hb').2 w hw, Nat.cast_nonneg (α := ℝ) b']⟩⟩
  rintro ⟨u, hu, hu10⟩
  by_cases hb' : b' ≤ 11 * A
  · exact hsmall hb'
  · have h14 := (hlarge (by omega)).2 u ⟨u, hu, by simp [linfDist_self]⟩
    have hu10R : (linfDist 0 u : ℝ) ≤ 10 * (A : ℝ) := by exact_mod_cast hu10
    have hb'11R : (11 * (A : ℝ)) < (b' : ℝ) := by exact_mod_cast (show 11 * A < b' by omega)
    have hApos : (0 : ℝ) < (A : ℝ) := by unfold A0 at hA; exact_mod_cast (show 0 < A by omega)
    linarith

/-! ## Section 4: Detour Unit Flow, Pointwise Bounds, and `torusDetourFlow` -/

def fineHoleDirichlet (d l : ℕ) (B : Finset (X d l)) (Y : X d l → ℝ) : ℝ :=
  ∑ x : X d l, ∑ j : Fin d,
    if x ∉ B ∧ x + eVecT d (l + 3) j ∉ B then (Y x - Y (x + eVecT d (l + 3) j)) ^ 2 else 0

lemma fineHoleDirichlet_nonneg (d l : ℕ) (B : Finset (X d l)) (Y : X d l → ℝ) :
    0 ≤ fineHoleDirichlet d l B Y :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))

def stepFlow (d : ℕ) (a b : ZPt d) (e : ZPt d × Fin d) : ℝ :=
  (if e.1 = a ∧ a + LatticeNash.eVec d e.2 = b then 1 else 0) -
  (if e.1 = b ∧ b + LatticeNash.eVec d e.2 = a then 1 else 0)

private lemma stepFlow_abs_le_one (d : ℕ) (a b : ZPt d) (e : ZPt d × Fin d) :
    |stepFlow d a b e| ≤ 1 := by
  unfold stepFlow; split_ifs <;> norm_num

private lemma stepFlow_support {d : ℕ} {a b : ZPt d} {e : ZPt d × Fin d}
    (h : stepFlow d a b e ≠ 0) :
    (e.1 = a ∧ e.1 + LatticeNash.eVec d e.2 = b) ∨
      (e.1 = b ∧ e.1 + LatticeNash.eVec d e.2 = a) := by
  unfold stepFlow at h
  by_cases h1 : e.1 = a ∧ a + LatticeNash.eVec d e.2 = b
  · exact Or.inl ⟨h1.1, by rw [h1.1, h1.2]⟩
  · by_cases h2 : e.1 = b ∧ b + LatticeNash.eVec d e.2 = a
    · exact Or.inr ⟨h2.1, by rw [h2.1, h2.2]⟩
    · simp [h1, h2] at h

private lemma add_eVec_add_eVec_ne {d : ℕ} (a : ZPt d) (i j : Fin d) :
    a + LatticeNash.eVec d i + LatticeNash.eVec d j ≠ a := by
  intro heq; have hi := congrFun heq i
  by_cases hij : i = j
  · subst hij; simp [LatticeNash.eVec] at hi; omega
  · simp [LatticeNash.eVec, hij] at hi

private lemma divZ_stepFlow {d : ℕ} {a b : ZPt d} (hab : HoleDetour.l1Adj a b) (z : ZPt d) :
    divZ d (stepFlow d a b) z = (if z = a then 1 else 0) - (if z = b then 1 else 0) := by
  rcases LatticeNash.l1Adj_iff_exists_eVec.mp (holeL1Adj_iff_nashL1Adj.mp hab) with ⟨j₀, rfl | rfl⟩
  · have hsf : ∀ e : ZPt d × Fin d, stepFlow d a (a + LatticeNash.eVec d j₀) e =
        if e = (a, j₀) then 1 else 0 := by
      intro ⟨u, j⟩; unfold stepFlow
      have hnot2 : ¬ (u = a + LatticeNash.eVec d j₀ ∧ a + LatticeNash.eVec d j₀ + LatticeNash.eVec d j = a) :=
        fun h => add_eVec_add_eVec_ne a j₀ j h.2
      simp only [hnot2, ↓reduceIte, sub_zero]
      by_cases he : (u, j) = (a, j₀)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩; simp
      · simp only [he, ↓reduceIte]; rw [ite_eq_right_iff]; rintro ⟨rfl, hjj⟩
        exfalso; apply he; congr 1; by_contra hne
        have := congrFun hjj j; simp [LatticeNash.eVec, hne] at this
    unfold divZ; simp_rw [hsf]; rw [sum_sub_distrib]
    have h1 : (∑ j : Fin d, if (z, j) = (a, j₀) then (1 : ℝ) else 0) = if z = a then 1 else 0 := by
      rw [sum_eq_single j₀ (fun j _ hne => by simp [hne]) (fun h => absurd (mem_univ j₀) h)]; simp
    have h2 : (∑ j : Fin d, if (z - LatticeNash.eVec d j, j) = (a, j₀) then (1 : ℝ) else 0) =
        if z = a + LatticeNash.eVec d j₀ then 1 else 0 := by
      rw [sum_eq_single j₀ (fun j _ hne => by simp [hne]) (fun h => absurd (mem_univ j₀) h)]
      simp [sub_eq_iff_eq_add]
    rw [h1, h2]
  · have hsf : ∀ e : ZPt d × Fin d, stepFlow d (b + LatticeNash.eVec d j₀) b e =
        if e = (b, j₀) then -1 else 0 := by
      intro ⟨u, j⟩; unfold stepFlow
      have hnot1 : ¬ (u = b + LatticeNash.eVec d j₀ ∧ b + LatticeNash.eVec d j₀ + LatticeNash.eVec d j = b) :=
        fun h => add_eVec_add_eVec_ne b j₀ j h.2
      simp only [hnot1, ↓reduceIte, zero_sub]
      by_cases he : (u, j) = (b, j₀)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩; simp
      · simp only [he, ↓reduceIte]
        have hnot2 : ¬ (u = b ∧ b + LatticeNash.eVec d j = b + LatticeNash.eVec d j₀) := by
          rintro ⟨rfl, hjj⟩; apply he; congr 1; by_contra hne
          have := congrFun hjj j; simp [LatticeNash.eVec, hne] at this
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot2), neg_zero]
    unfold divZ; simp_rw [hsf]; rw [sum_sub_distrib]
    have h1 : (∑ j : Fin d, if (z, j) = (b, j₀) then (-1 : ℝ) else 0) = if z = b then -1 else 0 := by
      rw [sum_eq_single j₀ (fun j _ hne => by simp [hne]) (fun h => absurd (mem_univ j₀) h)]; simp
    have h2 : (∑ j : Fin d, if (z - LatticeNash.eVec d j, j) = (b, j₀) then (-1 : ℝ) else 0) =
        if z = b + LatticeNash.eVec d j₀ then -1 else 0 := by
      rw [sum_eq_single j₀ (fun j _ hne => by simp [hne]) (fun h => absurd (mem_univ j₀) h)]
      simp [sub_eq_iff_eq_add]
    rw [h1, h2]; split_ifs <;> ring

def pathFlow (d : ℕ) : List (ZPt d) → (ZPt d × Fin d) → ℝ
  | [] => fun _ => 0
  | [_] => fun _ => 0
  | a :: b :: rest => fun e => stepFlow d a b e + pathFlow d (b :: rest) e

lemma pathFlow_support {d : ℕ} (γ : List (ZPt d)) (e : ZPt d × Fin d)
    (h : pathFlow d γ e ≠ 0) : e.1 ∈ γ ∧ e.1 + LatticeNash.eVec d e.2 ∈ γ := by
  induction γ with
  | nil => simp [pathFlow] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathFlow] at h
    | cons b rest' =>
      simp only [pathFlow] at h
      by_cases hs : stepFlow d a b e = 0
      · rw [hs, zero_add] at h; obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
      · rcases stepFlow_support hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ List.mem_cons_self, h2 ▸ List.mem_cons_of_mem a List.mem_cons_self⟩
        · exact ⟨h1 ▸ List.mem_cons_of_mem a List.mem_cons_self, h2 ▸ List.mem_cons_self⟩

lemma abs_pathFlow_le_one_of_nodup {d : ℕ} (γ : List (ZPt d)) (hnd : γ.Nodup)
    (e : ZPt d × Fin d) : |pathFlow d γ e| ≤ 1 := by
  induction γ with
  | nil => simp [pathFlow]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathFlow]
    | cons b rest' =>
      rw [List.nodup_cons] at hnd; simp only [pathFlow]
      by_cases hs : stepFlow d a b e = 0
      · rw [hs, zero_add]; exact ih hnd.2
      · have hrest0 : pathFlow d (b :: rest') e = 0 := by
          by_contra hne; obtain ⟨h1, h2⟩ := pathFlow_support (b :: rest') e hne
          rcases stepFlow_support hs with ⟨ha, _⟩ | ⟨_, ha⟩
          · exact hnd.1 (ha ▸ h1)
          · exact hnd.1 (ha ▸ h2)
        rw [hrest0, add_zero]; exact stepFlow_abs_le_one d a b e

lemma abs_pathFlow_le_length {d : ℕ} (γ : List (ZPt d)) (e : ZPt d × Fin d) :
    |pathFlow d γ e| ≤ (γ.length : ℝ) := by
  induction γ with
  | nil => simp [pathFlow]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathFlow]
    | cons b rest' =>
      simp only [pathFlow, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      linarith [abs_add_le (stepFlow d a b e) (pathFlow d (b :: rest') e),
        stepFlow_abs_le_one d a b e]

lemma divZ_add {d : ℕ} (F₁ F₂ : ZPt d × Fin d → ℝ) (z : ZPt d) :
    divZ d (fun e => F₁ e + F₂ e) z = divZ d F₁ z + divZ d F₂ z := by
  unfold divZ; rw [← sum_add_distrib]; exact sum_congr rfl (fun _ _ => by ring)

lemma divZ_smul {d : ℕ} (c : ℝ) (F : ZPt d × Fin d → ℝ) (z : ZPt d) :
    divZ d (fun e => c * F e) z = c * divZ d F z := by
  unfold divZ; rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)

lemma divZ_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι) (F : ι → ZPt d × Fin d → ℝ) (z : ZPt d) :
    divZ d (fun e => ∑ i ∈ s, F i e) z = ∑ i ∈ s, divZ d (F i) z := by
  unfold divZ; simp_rw [← sum_sub_distrib]; rw [sum_comm]

private lemma divZ_pathFlow {d : ℕ} {u v : ZPt d} (γ : List (ZPt d))
    (hhead : γ.head? = some u) (hlast : γ.getLast? = some v)
    (hadj : ∀ (k : ℕ) (hk : k + 1 < γ.length),
      HoleDetour.l1Adj (γ[k]'(by omega)) (γ[k + 1]'hk)) (z : ZPt d) :
    divZ d (pathFlow d γ) z = (if z = u then 1 else 0) - (if z = v then 1 else 0) := by
  induction γ generalizing u with
  | nil => simp at hhead
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases rest with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; simp [pathFlow, divZ]
    | cons b rest' =>
      have hab : HoleDetour.l1Adj a b := hadj 0 (by simp)
      have hlast' : (b :: rest').getLast? = some v := by
        simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil b rest')] using hlast
      have hadj' : ∀ (k : ℕ) (hk : k + 1 < (b :: rest').length),
          HoleDetour.l1Adj ((b :: rest')[k]'(by omega)) ((b :: rest')[k + 1]'hk) := fun k hk =>
        hadj (k + 1) (by simpa using hk)
      change divZ d (fun e => stepFlow d a b e + pathFlow d (b :: rest') e) z = _
      rw [divZ_add, divZ_stepFlow hab z, ih rfl hlast' hadj']; ring

noncomputable def detourPath (d : ℕ) (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    (e : ZPt d × Fin d) : List (ZPt d) :=
  (HoleDetour.exists_simple_detourPath hd B_lift
    (holeL1Adj_iff_nashL1Adj.mpr (LatticeNash.l1Adj_add_eVec e.1 e.2))).choose

lemma detourPath_spec (d : ℕ) (hd : 2 ≤ d) (B_lift : Finset (ZPt d)) (e : ZPt d × Fin d) :
    let γ := detourPath d hd B_lift e
    let ψ := HoleDetour.rerouteMap (by omega) B_lift
    γ.Nodup ∧ γ.head? = some (ψ e.1) ∧ γ.getLast? = some (ψ (e.1 + LatticeNash.eVec d e.2)) ∧
    (∀ z ∈ γ, z ∉ B_lift ∧ (z = e.1 ∨ z = e.1 + LatticeNash.eVec d e.2 ∨
      ∃ H ∈ HoleDetour.maxFilled B_lift,
        (e.1 ∈ H ∨ e.1 + LatticeNash.eVec d e.2 ∈ H) ∧
        ∃ q ∈ HoleDetour.outerBdry H, linfDist q z ≤ 1)) ∧
    (∀ (k : ℕ) (hk : k + 1 < γ.length), HoleDetour.l1Adj (γ[k]'(by omega)) (γ[k + 1]'hk)) :=
  (HoleDetour.exists_simple_detourPath hd B_lift
    (holeL1Adj_iff_nashL1Adj.mpr (LatticeNash.l1Adj_add_eVec e.1 e.2))).choose_spec

noncomputable def contribEdges (d : ℕ) (B_lift : Finset (ZPt d))
    (e : ZPt d × Fin d) : Finset (ZPt d × Fin d) := by
  classical
  exact ((boxZ d e.1 1 ∪
    ((HoleDetour.maxFilled B_lift).filter (fun H => ∃ q ∈ HoleDetour.outerBdry H, linfDist q e.1 ≤ 1)).biUnion
      (fun H => H.biUnion (fun w => boxZ d w 1))) ×ˢ (univ : Finset (Fin d)))

private lemma mem_contribEdges_of_pathFlow_ne_zero {d : ℕ} (hd : 2 ≤ d)
    (B_lift : Finset (ZPt d)) {e' e : ZPt d × Fin d}
    (hne : pathFlow d (detourPath d hd B_lift e') e ≠ 0) :
    e' ∈ contribEdges d B_lift e := by
  classical
  have hmem := (pathFlow_support _ e hne).1
  have hsafe := (detourPath_spec d hd B_lift e').2.2.2.1 e.1 hmem
  rw [contribEdges, mem_product]; refine ⟨?_, mem_univ e'.2⟩; rw [mem_union]
  rcases hsafe.2 with h1 | h2 | ⟨H, hH, hHtouch, q, hq, hqe⟩
  · left; rw [mem_boxZ_iff, h1, linfDist_self]; exact Nat.zero_le 1
  · left; rw [mem_boxZ_iff, h2, linfDist_comm]
    exact LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_add_eVec e'.1 e'.2)
  · right; refine mem_biUnion.mpr ⟨H, mem_filter.mpr ⟨hH, q, hq, hqe⟩, ?_⟩
    rcases hHtouch with h1 | h2
    · exact mem_biUnion.mpr ⟨e'.1, h1, (mem_boxZ_iff _ _ _).mpr (by simp [linfDist_self])⟩
    · refine mem_biUnion.mpr ⟨e'.1 + LatticeNash.eVec d e'.2, h2, (mem_boxZ_iff _ _ _).mpr ?_⟩
      rw [linfDist_comm]; exact LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_add_eVec e'.1 e'.2)

noncomputable def pushDetourFlow (d : ℕ) (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    (F : ZPt d × Fin d → ℝ) (e : ZPt d × Fin d) : ℝ :=
  ∑ e' ∈ contribEdges d B_lift e, F e' * pathFlow d (detourPath d hd B_lift e') e

private lemma pushDetourFlow_eq_sum_superset {d : ℕ} (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    (F : ZPt d × Fin d → ℝ) (e : ZPt d × Fin d) {M : Finset (ZPt d × Fin d)}
    (hM : contribEdges d B_lift e ⊆ M) :
    pushDetourFlow d hd B_lift F e =
      ∑ e' ∈ M, F e' * pathFlow d (detourPath d hd B_lift e') e := by
  unfold pushDetourFlow
  exact sum_subset hM (fun e' _ hnot => by
    have h0 : pathFlow d (detourPath d hd B_lift e') e = 0 := by
      by_contra hne; exact hnot (mem_contribEdges_of_pathFlow_ne_zero hd B_lift hne)
    rw [h0, mul_zero])

private lemma divZ_pushDetourFlow {d : ℕ} (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    (F : ZPt d × Fin d → ℝ) (z : ZPt d) :
    let ψ := HoleDetour.rerouteMap (by omega) B_lift
    let U := (HoleDetour.maxFilled B_lift).biUnion id
    divZ d (pushDetourFlow d hd B_lift F) z =
      ∑ w ∈ (insert z U).filter (fun w => ψ w = z), divZ d F w := by
  classical
  dsimp only; set ψ := HoleDetour.rerouteMap (by omega) B_lift
  set U := (HoleDetour.maxFilled B_lift).biUnion id
  let P : Finset (ZPt d) := (insert z U).filter (fun w => ψ w = z)
  have hψ_mem : ∀ w : ZPt d, ψ w = z → w ∈ P := fun w hw => by
    refine mem_filter.mpr ⟨?_, hw⟩
    by_cases hwU : w ∈ U
    · exact mem_insert_of_mem hwU
    · have hself : ψ w = w := HoleDetour.rerouteMap_eq_self (by omega) B_lift
        (fun H hH hwH => hwU (mem_biUnion.mpr ⟨H, hH, hwH⟩))
      rw [hself] at hw; subst hw; exact mem_insert_self _ _
  let M : Finset (ZPt d × Fin d) :=
    ((univ : Finset (Fin d)).biUnion (fun j => contribEdges d B_lift (z, j) ∪
      contribEdges d B_lift (z - LatticeNash.eVec d j, j))) ∪
    ((P.biUnion (fun w => boxZ d w 1)) ×ˢ (univ : Finset (Fin d)))
  have hM_out : ∀ j : Fin d, contribEdges d B_lift (z, j) ⊆ M := fun j e' he' =>
    mem_union_left _ (mem_biUnion.mpr ⟨j, mem_univ j, mem_union_left _ he'⟩)
  have hM_in : ∀ j : Fin d, contribEdges d B_lift (z - LatticeNash.eVec d j, j) ⊆ M := fun j e' he' =>
    mem_union_left _ (mem_biUnion.mpr ⟨j, mem_univ j, mem_union_right _ he'⟩)
  have hdiv_M : divZ d (pushDetourFlow d hd B_lift F) z =
      ∑ e' ∈ M, F e' * ((if z = ψ e'.1 then 1 else 0) -
        (if z = ψ (e'.1 + LatticeNash.eVec d e'.2) then 1 else 0)) := by
    unfold divZ
    have hrew : ∀ j : Fin d,
        pushDetourFlow d hd B_lift F (z, j) - pushDetourFlow d hd B_lift F (z - LatticeNash.eVec d j, j) =
        ∑ e' ∈ M, F e' * (pathFlow d (detourPath d hd B_lift e') (z, j) -
          pathFlow d (detourPath d hd B_lift e') (z - LatticeNash.eVec d j, j)) := fun j => by
      rw [pushDetourFlow_eq_sum_superset hd B_lift F (z, j) (hM_out j),
        pushDetourFlow_eq_sum_superset hd B_lift F (z - LatticeNash.eVec d j, j) (hM_in j),
        ← sum_sub_distrib]
      exact sum_congr rfl (fun e' _ => by ring)
    simp_rw [hrew]; rw [sum_comm]; refine sum_congr rfl (fun e' _ => ?_)
    rw [← mul_sum]; congr 1
    have hspec := detourPath_spec d hd B_lift e'
    exact divZ_pathFlow _ hspec.2.1 hspec.2.2.1 hspec.2.2.2.2 z
  rw [hdiv_M]
  have hsplit : ∑ e' ∈ M, F e' * ((if z = ψ e'.1 then 1 else 0) -
        (if z = ψ (e'.1 + LatticeNash.eVec d e'.2) then 1 else 0)) =
      (∑ e' ∈ M.filter (fun e' => ψ e'.1 = z), F e') -
      (∑ e' ∈ M.filter (fun e' => ψ (e'.1 + LatticeNash.eVec d e'.2) = z), F e') := by
    have h1 : ∀ e' : ZPt d × Fin d,
        F e' * ((if z = ψ e'.1 then 1 else 0) - (if z = ψ (e'.1 + LatticeNash.eVec d e'.2) then 1 else 0)) =
        (if ψ e'.1 = z then F e' else 0) - (if ψ (e'.1 + LatticeNash.eVec d e'.2) = z then F e' else 0) := by
      intro e'
      by_cases ha : z = ψ e'.1 <;> by_cases hb : z = ψ (e'.1 + LatticeNash.eVec d e'.2)
      · rw [ite_eq_left_iff.mpr (fun h => absurd ha h), ite_eq_left_iff.mpr (fun h => absurd hb h),
          ite_eq_left_iff.mpr (fun h => absurd ha.symm h), ite_eq_left_iff.mpr (fun h => absurd hb.symm h)]; ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd ha h), ite_eq_right_iff.mpr (fun h => absurd h hb),
          ite_eq_left_iff.mpr (fun h => absurd ha.symm h), ite_eq_right_iff.mpr (fun h => absurd h.symm hb)]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h ha), ite_eq_left_iff.mpr (fun h => absurd hb h),
          ite_eq_right_iff.mpr (fun h => absurd h.symm ha), ite_eq_left_iff.mpr (fun h => absurd hb.symm h)]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h ha), ite_eq_right_iff.mpr (fun h => absurd h hb),
          ite_eq_right_iff.mpr (fun h => absurd h.symm ha), ite_eq_right_iff.mpr (fun h => absurd h.symm hb)]; ring
    simp_rw [h1]; rw [sum_sub_distrib, sum_filter, sum_filter]
  rw [hsplit]
  have hS1 : M.filter (fun e' => ψ e'.1 = z) = P ×ˢ (univ : Finset (Fin d)) := by
    ext ⟨u, j⟩; simp only [mem_filter, mem_product, mem_univ, and_true]
    exact ⟨fun ⟨_, hψ⟩ => hψ_mem u hψ, fun huP => ⟨mem_union_right _ (mem_product.mpr ⟨mem_biUnion.mpr ⟨u, huP,
      (mem_boxZ_iff _ _ _).mpr (by simp [linfDist_self])⟩, mem_univ j⟩), (mem_filter.mp huP).2⟩⟩
  have hS2 : ∑ e' ∈ M.filter (fun e' => ψ (e'.1 + LatticeNash.eVec d e'.2) = z), F e' =
      ∑ w ∈ P, ∑ j : Fin d, F (w - LatticeNash.eVec d j, j) := by
    rw [← sum_product']
    refine sum_bij (fun e' _ => (e'.1 + LatticeNash.eVec d e'.2, e'.2))
      (fun e' he' => mem_product.mpr ⟨hψ_mem _ (mem_filter.mp he').2, mem_univ _⟩)
      (fun e₁ _ e₂ _ heq => by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩; apply Prod.ext _ h2; rw [h2] at h1; exact add_right_cancel h1)
      (fun ⟨w, j⟩ hw => ?_) (fun ⟨u, j⟩ _ => by simp [add_sub_cancel_right])
    · have hwP : w ∈ P := (mem_product.mp hw).1
      refine ⟨(w - LatticeNash.eVec d j, j), ?_, by simp [sub_add_cancel]⟩
      refine mem_filter.mpr ⟨mem_union_right _ (mem_product.mpr ⟨mem_biUnion.mpr ⟨w, hwP,
        (mem_boxZ_iff _ _ _).mpr (LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_sub_eVec w j))⟩,
        mem_univ j⟩), by simp [sub_add_cancel, (mem_filter.mp hwP).2]⟩
  rw [hS1, sum_product, hS2, ← sum_sub_distrib]
  refine sum_congr rfl (fun w _ => ?_); rw [← sum_sub_distrib]; rfl

noncomputable def connPath (d : ℕ) (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    (y : ZPt d) : List (ZPt d) := by
  classical
  exact if h : ∃ γ : List (ZPt d), LatticeNash.IsL1Path d y (HoleDetour.rerouteMap (by omega) B_lift y) γ ∧
      (∀ w ∈ γ, w ∉ B_lift) ∧ (∀ w ∈ γ, linfDist y w ≤ LatticeNash.M_star d) ∧
      γ.length ≤ LatticeNash.L_star d
    then h.choose else []

noncomputable def detourUnitFlow (d : ℕ) (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    (y : ZPt d) (e : ZPt d × Fin d) : ℝ :=
  pushDetourFlow d hd B_lift (orthantFlow d y) e + pathFlow d (connPath d hd B_lift y) e

private lemma rerouteMap_not_mem_B {d : ℕ} (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    {y : ZPt d} (hy : y ∉ B_lift) :
    HoleDetour.rerouteMap (by omega) B_lift y ∉ B_lift := by
  classical
  by_cases hex : ∃ H ∈ HoleDetour.maxFilled B_lift, y ∈ H
  · rcases hex with ⟨H, hH, hyH⟩
    rw [HoleDetour.rerouteMap_eq_of_mem hd B_lift hH hyH]
    obtain ⟨x₀, _, rfl⟩ := mem_image.mp (mem_filter.mp hH).1
    exact HoleDetour.outerBdry_filledComp_avoids_B hd B_lift x₀
      (HoleDetour.filledRep_mem_outerBdry (by omega) ⟨y, hyH⟩)
      (by change linfDist _ _ ≤ 1; simp [linfDist_self])
  · rw [HoleDetour.rerouteMap_eq_self (by omega) B_lift (fun H hH hyH => hex ⟨H, hH, hyH⟩)]; exact hy

private lemma connPath_exists_of_local {d : ℕ} (hd : 3 ≤ d) (B_lift : Finset (ZPt d))
    {y : ZPt d} (hy : y ∉ B_lift)
    (hloc : (boxZ d y (LatticeNash.M_star d) ∩ B_lift).card < 2 * d)
    (hdist : linfDist y (HoleDetour.rerouteMap (by omega) B_lift y) ≤ 20 * d + 20) :
    ∃ γ : List (ZPt d), LatticeNash.IsL1Path d y (HoleDetour.rerouteMap (by omega) B_lift y) γ ∧
      (∀ w ∈ γ, w ∉ B_lift) ∧ (∀ w ∈ γ, linfDist y w ≤ LatticeNash.M_star d) ∧
      γ.length ≤ LatticeNash.L_star d := by
  set Sloc := boxZ d y (LatticeNash.M_star d) ∩ B_lift
  have hψnotB := rerouteMap_not_mem_B (by omega) B_lift hy
  obtain ⟨γ, hpath, hγS, hγrad, hγlen⟩ := LatticeNash.local_connectivity hd Sloc hloc y
    (HoleDetour.rerouteMap (by omega) B_lift y)
    (fun h => hy (mem_inter.mp h).2) (fun h => hψnotB (mem_inter.mp h).2) hdist
  exact ⟨γ, hpath, fun w hw hwB => hγS w hw (mem_inter.mpr ⟨(mem_boxZ_iff _ _ _).mpr (hγrad w hw), hwB⟩),
    hγrad, hγlen⟩

theorem divZ_detourUnitFlow {d : ℕ} (hd : 3 ≤ d) (B_lift : Finset (ZPt d))
    {y : ZPt d} (hy : y ∉ B_lift)
    (hloc : (boxZ d y (LatticeNash.M_star d) ∩ B_lift).card < 2 * d)
    (hdist : linfDist y (HoleDetour.rerouteMap (by omega) B_lift y) ≤ 20 * d + 20)
    (z : ZPt d) :
    divZ d (detourUnitFlow d (by omega) B_lift y) z = if z = y then 1 else 0 := by
  classical
  have hex := connPath_exists_of_local hd B_lift hy hloc hdist
  have hconn_eq : connPath d (by omega) B_lift y = hex.choose := by
    simp only [connPath, hex, ↓reduceDIte]
  have hcspec := hex.choose_spec
  set ψ := HoleDetour.rerouteMap (by omega) B_lift
  have hdiv_conn : divZ d (pathFlow d (connPath d (by omega) B_lift y)) z =
      (if z = y then 1 else 0) - (if z = ψ y then 1 else 0) := by
    rw [hconn_eq]
    exact divZ_pathFlow _ hcspec.1.1 hcspec.1.2.1
      (fun k hk => holeL1Adj_iff_nashL1Adj.mpr (hcspec.1.2.2 k hk)) z
  have hdiv_push : divZ d (pushDetourFlow d (by omega) B_lift (orthantFlow d y)) z =
      if z = ψ y then 1 else 0 := by
    rw [divZ_pushDetourFlow (by omega) B_lift (orthantFlow d y) z]
    simp_rw [divZ_orthantFlow (by omega : 1 ≤ d) y]
    set U := (HoleDetour.maxFilled B_lift).biUnion id
    by_cases hzy : z = ψ y
    · subst hzy
      have hy_in : y ∈ (insert (ψ y) U).filter (fun w => ψ w = ψ y) := by
        refine mem_filter.mpr ⟨?_, rfl⟩
        by_cases hyU : y ∈ U
        · exact mem_insert_of_mem hyU
        · have hself : ψ y = y := HoleDetour.rerouteMap_eq_self (by omega) B_lift
            (fun H hH hyH => hyU (mem_biUnion.mpr ⟨H, hH, hyH⟩))
          rw [hself]; exact mem_insert_self _ _
      simp only [↓reduceIte]
      rw [sum_eq_single y (fun w _ hwy => by simp [hwy]) (fun h => absurd hy_in h)]
      simp
    · simp only [hzy, ↓reduceIte]
      exact sum_eq_zero (fun w hw => by
        have hne : w ≠ y := fun hwy => hzy (hwy ▸ (mem_filter.mp hw).2).symm
        simp [hne])
  change divZ d (fun e => pushDetourFlow d (by omega) B_lift (orthantFlow d y) e +
    pathFlow d (connPath d (by omega) B_lift y) e) z = _
  rw [divZ_add, hdiv_push, hdiv_conn]; ring

theorem detourUnitFlow_hole_support {d : ℕ} (hd : 2 ≤ d) (B_lift : Finset (ZPt d))
    (y : ZPt d) {e : ZPt d × Fin d} (hne : detourUnitFlow d hd B_lift y e ≠ 0) :
    e.1 ∉ B_lift ∧ e.1 + LatticeNash.eVec d e.2 ∉ B_lift := by
  classical
  unfold detourUnitFlow at hne
  by_cases h1 : pushDetourFlow d hd B_lift (orthantFlow d y) e ≠ 0
  · unfold pushDetourFlow at h1
    have hex : ∃ e' ∈ contribEdges d B_lift e,
        orthantFlow d y e' * pathFlow d (detourPath d hd B_lift e') e ≠ 0 := by
      by_contra hall; push Not at hall; exact h1 (sum_eq_zero hall)
    rcases hex with ⟨e', _, hterm⟩
    obtain ⟨h1m, h2m⟩ := pathFlow_support _ e (right_ne_zero_of_mul hterm)
    exact ⟨((detourPath_spec d hd B_lift e').2.2.2.1 _ h1m).1,
      ((detourPath_spec d hd B_lift e').2.2.2.1 _ h2m).1⟩
  · push Not at h1; rw [h1, zero_add] at hne
    obtain ⟨h1m, h2m⟩ := pathFlow_support _ e hne
    unfold connPath at h1m h2m
    split_ifs at h1m h2m with hex
    · exact ⟨hex.choose_spec.2.1 _ h1m, hex.choose_spec.2.1 _ h2m⟩
    · simp at h1m

lemma rerouteMap_dist_le_of_regular {d l A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A)
    (x : X d l) (B : Finset (X d l)) (hreg : isRegularAt d l A x B)
    {y : ZPt d} (hyA : y ∈ boxZ d 0 A) :
    linfDist y (HoleDetour.rerouteMap (by omega) (liftBlocked d l x B) y) ≤ 20 * d + 20 := by
  classical
  set BL := liftBlocked d l x B
  by_cases hex : ∃ H ∈ HoleDetour.maxFilled BL, y ∈ H
  · rcases hex with ⟨H, hH, hyH⟩
    rw [HoleDetour.rerouteMap_eq_of_mem (by omega) BL hH hyH]
    obtain ⟨_, u, huH, hadj⟩ := (HoleDetour.mem_outerBdry_iff H _).mp
      (HoleDetour.filledRep_mem_outerBdry (by omega) ⟨y, hyH⟩)
    have hy10 : linfDist 0 y ≤ 10 * A := by have := (mem_boxZ_iff 0 y A).mp hyA; omega
    have hdiam := (regular_filled_diam_le hd hA x B hreg H hH).1 ⟨y, hyH, hy10⟩ y hyH u huH
    have huv : linfDist u (HoleDetour.filledRep (by omega) H) ≤ 1 := HoleDetour.l1Adj_linfDist hadj
    have htri := linfDist_triangle y u (HoleDetour.filledRep (by omega) H)
    omega
  · rw [HoleDetour.rerouteMap_eq_self (by omega) BL (fun H hH hyH => hex ⟨H, hH, hyH⟩), linfDist_self]
    omega

/-! ### Pointwise near and far bounds and `torusDetourFlow` -/

noncomputable def Z_edge (d : ℕ) (B_lift : Finset (ZPt d)) (e : ZPt d × Fin d) : ℝ :=
  1 + ((contribEdges d B_lift e).card : ℝ)

lemma Z_edge_ge_one (d : ℕ) (B_lift : Finset (ZPt d)) (e : ZPt d × Fin d) :
    1 ≤ Z_edge d B_lift e := by
  unfold Z_edge; linarith [Nat.cast_nonneg (α := ℝ) (contribEdges d B_lift e).card]

/-! ### Radial cutoff and projected torus detour flow `torusDetourFlow` -/

noncomputable def radCutoff (d L : ℕ) (z : ZPt d) : ℝ :=
  max 0 (min 1 (((L : ℝ) / 5 - (linfDist 0 z : ℝ)) / ((L : ℝ) / 10)))

lemma radCutoff_nonneg (d L : ℕ) (z : ZPt d) : 0 ≤ radCutoff d L z := le_max_left _ _

lemma radCutoff_le_one (d L : ℕ) (z : ZPt d) : radCutoff d L z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma radCutoff_eq_one_of_le {d L : ℕ} (hL : 0 < L) {z : ZPt d}
    (hz : (linfDist 0 z : ℝ) ≤ (L : ℝ) / 10) : radCutoff d L z = 1 := by
  unfold radCutoff
  have hLpos : (0 : ℝ) < (L : ℝ) / 10 := by have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL; linarith
  have hge1 : 1 ≤ ((L : ℝ) / 5 - (linfDist 0 z : ℝ)) / ((L : ℝ) / 10) := by rw [one_le_div hLpos]; linarith
  rw [min_eq_left hge1, max_eq_right zero_le_one]

lemma radCutoff_eq_zero_of_ge {d L : ℕ} (hL : 0 < L) {z : ZPt d}
    (hz : (L : ℝ) / 5 ≤ (linfDist 0 z : ℝ)) : radCutoff d L z = 0 := by
  unfold radCutoff
  have hLpos : (0 : ℝ) < (L : ℝ) / 10 := by have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL; linarith
  have hle0 : ((L : ℝ) / 5 - (linfDist 0 z : ℝ)) / ((L : ℝ) / 10) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hLpos)
  rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

lemma radCutoff_lipschitz {d L : ℕ} (hL : 0 < L) (z₁ z₂ : ZPt d) :
    |radCutoff d L z₁ - radCutoff d L z₂| ≤ (10 / (L : ℝ)) * (linfDist z₁ z₂ : ℝ) := by
  unfold radCutoff
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set f₁ : ℝ := ((L : ℝ) / 5 - (linfDist 0 z₁ : ℝ)) / ((L : ℝ) / 10)
  set f₂ : ℝ := ((L : ℝ) / 5 - (linfDist 0 z₂ : ℝ)) / ((L : ℝ) / 10)
  have hclamp : |max 0 (min 1 f₁) - max 0 (min 1 f₂)| ≤ |f₁ - f₂| := by
    have haux : ∀ a b : ℝ, a ≤ b → max 0 (min 1 b) - max 0 (min 1 a) ≤ b - a := fun a b hab => by
      by_cases ha0 : a ≤ 0
      · by_cases hb0 : b ≤ 0
        · rw [min_eq_right (by linarith), max_eq_left hb0, min_eq_right (by linarith), max_eq_left ha0]; linarith
        · by_cases hb1 : b ≤ 1
          · rw [min_eq_right hb1, max_eq_right (by linarith), min_eq_right (by linarith), max_eq_left ha0]; linarith
          · rw [min_eq_left (by linarith), max_eq_right zero_le_one, min_eq_right (by linarith), max_eq_left ha0]; linarith
      · by_cases ha1 : a ≤ 1
        · by_cases hb1 : b ≤ 1
          · rw [min_eq_right hb1, max_eq_right (by linarith), min_eq_right ha1, max_eq_right (by linarith)]
          · rw [min_eq_left (by linarith), max_eq_right zero_le_one, min_eq_right ha1, max_eq_right (by linarith)]; linarith
        · rw [min_eq_left (by linarith), max_eq_right zero_le_one, min_eq_left (by linarith), max_eq_right zero_le_one]; linarith
    rcases le_total f₁ f₂ with hle | hle
    · rw [abs_sub_comm, abs_sub_comm f₁ f₂,
        abs_of_nonneg (sub_nonneg.mpr (max_le_max_left 0 (min_le_min_left 1 hle))),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux f₁ f₂ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max_left 0 (min_le_min_left 1 hle))),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux f₂ f₁ hle
  have hdiff : f₁ - f₂ = (10 / (L : ℝ)) * ((linfDist 0 z₂ : ℝ) - (linfDist 0 z₁ : ℝ)) := by
    dsimp only [f₁, f₂]; field_simp [ne_of_gt hLpos]; ring
  have htri : |(linfDist 0 z₂ : ℝ) - (linfDist 0 z₁ : ℝ)| ≤ (linfDist z₁ z₂ : ℝ) := by
    have h1 : (linfDist 0 z₂ : ℝ) ≤ (linfDist 0 z₁ : ℝ) + (linfDist z₁ z₂ : ℝ) := by
      exact_mod_cast linfDist_triangle 0 z₁ z₂
    have h2 : (linfDist 0 z₁ : ℝ) ≤ (linfDist 0 z₂ : ℝ) + (linfDist z₁ z₂ : ℝ) := by
      have := linfDist_triangle 0 z₂ z₁; rw [linfDist_comm z₂ z₁] at this; exact_mod_cast this
    rw [abs_le]; constructor <;> linarith
  calc |max 0 (min 1 f₁) - max 0 (min 1 f₂)| ≤ |f₁ - f₂| := hclamp
    _ = (10 / (L : ℝ)) * |(linfDist 0 z₂ : ℝ) - (linfDist 0 z₁ : ℝ)| := by
        rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (10 / (L : ℝ)) * (linfDist z₁ z₂ : ℝ) := mul_le_mul_of_nonneg_left htri (by positivity)

noncomputable def liftSuperposedFlow (d l A : ℕ) (hd : 3 ≤ d) (x : X d l)
    (B : Finset (X d l)) (lam : X d l → ℝ) (e : ZPt d × Fin d) : ℝ :=
  let BL := liftBlocked d l x B
  ∑ y ∈ boxZ d 0 A \ BL, lam (projPt d l x y) * detourUnitFlow d (by omega) BL y e

noncomputable def torusDetourFlow (d l A : ℕ) (hd : 3 ≤ d) (x : X d l)
    (B : Finset (X d l)) (lam : X d l → ℝ) (e : X d l × Fin d) : ℝ := by
  classical
  exact if isRegularAt d l A x B then
    if linfDist 0 (liftPt d l x e.1) ≤ (l + 3) / 5 then
      radCutoff d (l + 3) (liftPt d l x e.1) *
        liftSuperposedFlow d l A hd x B lam (liftPt d l x e.1, e.2)
    else 0
  else 0

theorem torusDetourFlow_hole_support {d l A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A)
    (hL : 40 * A ≤ l + 3) (x : X d l) (B : Finset (X d l)) (lam : X d l → ℝ)
    {e : X d l × Fin d} (hne : torusDetourFlow d l A hd x B lam e ≠ 0) :
    e.1 ∉ B ∧ e.1 + eVecT d (l + 3) e.2 ∉ B := by
  classical
  unfold torusDetourFlow at hne
  split_ifs at hne with hreg hz
  · set z := liftPt d l x e.1
    set BL := liftBlocked d l x B
    have hsup : liftSuperposedFlow d l A hd x B lam (z, e.2) ≠ 0 := right_ne_zero_of_mul hne
    unfold liftSuperposedFlow at hsup
    have hex : ∃ y ∈ boxZ d 0 A \ BL,
        lam (projPt d l x y) * detourUnitFlow d (by omega) BL y (z, e.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hsup (sum_eq_zero hall)
    rcases hex with ⟨y, _, hterm⟩
    obtain ⟨hznot, hz1not⟩ := detourUnitFlow_hole_support (by omega) BL y (right_ne_zero_of_mul hterm)
    have hA100 : 100 ≤ A := by unfold A0 at hA; omega
    have hz_lift : linfDist 0 z ≤ (l + 3) / 4 := by omega
    have hz1_lift : linfDist 0 (z + LatticeNash.eVec d e.2) ≤ (l + 3) / 4 := by
      have htri := linfDist_triangle 0 z (z + LatticeNash.eVec d e.2)
      have h1 : linfDist z (z + LatticeNash.eVec d e.2) ≤ 1 :=
        LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_add_eVec z e.2)
      omega
    have hpe : projPt d l x z = e.1 := projPt_liftPt d l x e.1
    have hpe1 : projPt d l x (z + LatticeNash.eVec d e.2) = e.1 + eVecT d (l + 3) e.2 := by
      rw [projPt_add_eVec, hpe]
    exact ⟨fun hB => hznot ((mem_liftBlocked_iff d l x B z).mpr ⟨hz_lift, hpe.symm ▸ hB⟩),
      fun hB => hz1not ((mem_liftBlocked_iff d l x B _).mpr ⟨hz1_lift, hpe1.symm ▸ hB⟩)⟩
  · exact absurd rfl hne
  · exact absurd rfl hne

end Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
