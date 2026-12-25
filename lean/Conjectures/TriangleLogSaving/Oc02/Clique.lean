import Mathlib
import Conjectures.TriangleLogSaving.Oc02.Rank

/- SPDX-License-Identifier: Apache-2.0
Adapted from constx1337, OC01 (goldbach-proofs af48703d9b).
A vertex records its point mask and its four coefficients in the left
null vectors. Check independence on every singleton, every edge, and
every triangle without a common point. The search also excludes any
clique of size four.
-/

namespace OC02Cert
open Finset
def adjB (i j : ℕ) : Bool :=
  let mi := rb i
  let mj := rb j
  let m := mi &&& mj
  m != 0 && m != mi && m != mj

structure Node where
  mask : ℕ
  k0 : ℤ
  k1 : ℤ
  k2 : ℤ
  k3 : ℤ

def nodeOf (i : ℕ) : Node :=
  ⟨rb i, adj 171 i, adj 172 i, adj 173 i, adj 174 i⟩

def Node.k (u : Node) (r : ℕ) : ℤ :=
  match r with
  | 0 => u.k0
  | 1 => u.k1
  | 2 => u.k2
  | _ => u.k3

def Kval (l i : ℕ) := (nodeOf i).k l
lemma nodeOf_k (i l : ℕ) : (nodeOf i).k l = Kval l i := rfl

def allNodes := (List.range 175).map nodeOf
lemma allNodes_eq : allNodes = (List.range 175).map nodeOf := rfl

-- Elementary Cramer linear independence
def det2Z (r0 r1 c0 c1 : ℕ) : ℤ :=
  Kval r0 c0 * Kval r1 c1 - Kval r0 c1 * Kval r1 c0

def det3Z (r0 r1 r2 c0 c1 c2 : ℕ) : ℤ :=
  Kval r0 c0 * (Kval r1 c1 * Kval r2 c2 - Kval r1 c2 * Kval r2 c1) -
  Kval r0 c1 * (Kval r1 c0 * Kval r2 c2 - Kval r1 c2 * Kval r2 c0) +
  Kval r0 c2 * (Kval r1 c0 * Kval r2 c1 - Kval r1 c1 * Kval r2 c0)

lemma lin_indep1 {r0 c0 : ℕ} {y0 : ℝ}
    (hdet : Kval r0 c0 ≠ 0) (h0 : (Kval r0 c0 : ℝ) * y0 = 0) : y0 = 0 := by
  have hd : (Kval r0 c0 : ℝ) ≠ 0 := by exact_mod_cast hdet
  exact (mul_eq_zero.mp h0).resolve_left hd

lemma lin_indep2 {r0 r1 c0 c1 : ℕ} {y0 y1 : ℝ}
    (hdet : det2Z r0 r1 c0 c1 ≠ 0)
    (h0 : (Kval r0 c0 : ℝ) * y0 + (Kval r0 c1 : ℝ) * y1 = 0)
    (h1 : (Kval r1 c0 : ℝ) * y0 + (Kval r1 c1 : ℝ) * y1 = 0) : y0 = 0 := by
  have hd : (det2Z r0 r1 c0 c1 : ℝ) ≠ 0 := by exact_mod_cast hdet
  unfold det2Z at hd; push_cast at hd
  have e0 : ((Kval r0 c0 : ℝ) * Kval r1 c1 - Kval r0 c1 * Kval r1 c0) * y0 = 0 := by
    linear_combination (Kval r1 c1 : ℝ) * h0 - (Kval r0 c1 : ℝ) * h1
  exact (mul_eq_zero.mp e0).resolve_left hd

lemma lin_indep3 {r0 r1 r2 c0 c1 c2 : ℕ} {y0 y1 y2 : ℝ}
    (hdet : det3Z r0 r1 r2 c0 c1 c2 ≠ 0)
    (h0 : (Kval r0 c0 : ℝ) * y0 + (Kval r0 c1 : ℝ) * y1 + (Kval r0 c2 : ℝ) * y2 = 0)
    (h1 : (Kval r1 c0 : ℝ) * y0 + (Kval r1 c1 : ℝ) * y1 + (Kval r1 c2 : ℝ) * y2 = 0)
    (h2 : (Kval r2 c0 : ℝ) * y0 + (Kval r2 c1 : ℝ) * y1 + (Kval r2 c2 : ℝ) * y2 = 0) : y0 = 0 := by
  have hd : (det3Z r0 r1 r2 c0 c1 c2 : ℝ) ≠ 0 := by exact_mod_cast hdet
  unfold det3Z at hd; push_cast at hd
  have e0 : ((Kval r0 c0 : ℝ) * (Kval r1 c1 * Kval r2 c2 - Kval r1 c2 * Kval r2 c1) -
      Kval r0 c1 * (Kval r1 c0 * Kval r2 c2 - Kval r1 c2 * Kval r2 c0) +
      Kval r0 c2 * (Kval r1 c0 * Kval r2 c1 - Kval r1 c1 * Kval r2 c0)) * y0 = 0 := by
    linear_combination
      ((Kval r1 c1 : ℝ) * Kval r2 c2 - Kval r1 c2 * Kval r2 c1) * h0 -
      ((Kval r0 c1 : ℝ) * Kval r2 c2 - Kval r0 c2 * Kval r2 c1) * h1 +
      ((Kval r0 c1 : ℝ) * Kval r1 c2 - Kval r0 c2 * Kval r1 c1) * h2
  exact (mul_eq_zero.mp e0).resolve_left hd

def adjN (u v : Node) : Bool :=
  let m := u.mask &&& v.mask
  m != 0 && m != u.mask && m != v.mask

lemma adjN_nodeOf (i j : ℕ) : adjN (nodeOf i) (nodeOf j) = adjB i j := rfl

def pairs2 : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def triples3 : List (ℕ × ℕ × ℕ) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

lemma pairs2_lt : pairs2.all (fun p => decide (p.1 < 4 ∧ p.2 < 4)) = true := by decide
lemma triples3_lt : triples3.all (fun p => decide (p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2 < 4)) = true := by decide

def det2N (r0 r1 : ℕ) (u v : Node) : ℤ := u.k r0 * v.k r1 - v.k r0 * u.k r1
def det3N (r0 r1 r2 : ℕ) (u v w : Node) : ℤ :=
  u.k r0 * (v.k r1 * w.k r2 - w.k r1 * v.k r2) -
  v.k r0 * (u.k r1 * w.k r2 - w.k r1 * u.k r2) +
  w.k r0 * (u.k r1 * v.k r2 - v.k r1 * u.k r2)

lemma det2N_nodeOf (r0 r1 i j : ℕ) : det2N r0 r1 (nodeOf i) (nodeOf j) = det2Z r0 r1 i j := by
  simp only [det2N, det2Z, nodeOf_k]

lemma det3N_nodeOf (r0 r1 r2 i j k : ℕ) :
    det3N r0 r1 r2 (nodeOf i) (nodeOf j) (nodeOf k) = det3Z r0 r1 r2 i j k := by
  simp only [det3N, det3Z, nodeOf_k]

def indep1N (u : Node) : Bool := (List.range 4).any fun r => u.k r != 0
def indep2N (u v : Node) : Bool := pairs2.any fun p => det2N p.1 p.2 u v != 0
def indep3N (u v w : Node) : Bool := triples3.any fun p => det3N p.1 p.2.1 p.2.2 u v w != 0

def go3 (u v : Node) : List Node → Bool
  | [] => true
  | w :: rest =>
    (indep3N u v w || (u.mask &&& v.mask &&& w.mask != 0)) && (rest.filter (adjN w)).isEmpty && go3 u v rest

def go2 (u : Node) : List Node → Bool
  | [] => true
  | v :: rest =>
    indep2N u v && go3 u v (rest.filter (adjN v)) && go2 u rest

def go1 : List Node → Bool
  | [] => true
  | u :: rest =>
    indep1N u && go2 u (rest.filter (adjN u)) && go1 rest

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma go1_ok : go1 allNodes = true := by decide +kernel

lemma sublist_filter_of_all {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) (hp : ∀ x ∈ l₁, p x = true) : List.Sublist l₁ (l₂.filter p) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    simp only [List.filter_cons]
    split_ifs
    · exact List.Sublist.cons _ (ih hp)
    · exact ih hp
  | cons_cons a _ ih =>
    have ha : p a = true := hp a (by simp)
    simp only [List.filter_cons, ha, ↓reduceIte]
    exact List.Sublist.cons_cons _ (ih fun x hx => hp x (by simp [hx]))

lemma sublist_range_of_lt : ∀ (n : ℕ) (l : List ℕ),
    l.Pairwise (· < ·) → (∀ x ∈ l, x < n) → List.Sublist l (List.range n) := by
  intro n
  induction n with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hlt a (by simp)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro l hp hlt
    rw [List.range_succ]
    induction l using List.reverseRecOn with
    | nil => exact List.nil_sublist _
    | append_singleton init a _ =>
      have ha_lt : a < n + 1 := hlt a (by simp)
      have hp_app := List.pairwise_append.mp hp
      have hinit_lt : ∀ x ∈ init, x < a := fun x hx => hp_app.2.2 x hx a (by simp)
      by_cases han : a < n
      · have hall : ∀ x ∈ init ++ [a], x < n := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact lt_trans (hinit_lt x h1) han
          · rw [List.mem_singleton.mp h2]; exact han
        exact (ih (init ++ [a]) hp hall).trans (List.sublist_append_left _ _)
      · have haeq : a = n := by omega
        subst haeq
        exact List.Sublist.append (ih init hp_app.1 hinit_lt) (List.Sublist.refl [a])

lemma go3_check {u v w : Node} : ∀ {L : List Node},
    go3 u v L = true → List.Sublist [w] L → indep3N u v w = true ∨ (u.mask &&& v.mask &&& w.mask != 0) = true
  | [], _, hsub => by cases hsub
  | a :: rest, h, hsub => by
    simp only [go3, Bool.and_eq_true, Bool.or_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go3_check h.2 hsub'
    | cons_cons _ _ => exact h.1.1

lemma go3_no4 {u v w z : Node} : ∀ {L : List Node},
    go3 u v L = true → List.Sublist [w, z] L → adjN w z = true → False
  | [], _, hsub, _ => by cases hsub
  | a :: rest, h, hsub, hadj => by
    simp only [go3, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go3_no4 h.2 hsub' hadj
    | cons_cons _ hsub' =>
      have hz : z ∈ rest := List.Sublist.subset hsub' (by simp)
      have hzf : z ∈ rest.filter (adjN w) := List.mem_filter.mpr ⟨hz, hadj⟩
      have hemp : rest.filter (adjN w) = [] := List.isEmpty_iff.mp h.1.2
      rw [hemp] at hzf
      exact List.not_mem_nil hzf

lemma go2_indep2 {u v : Node} : ∀ {L : List Node},
    go2 u L = true → List.Sublist [v] L → indep2N u v = true
  | [], _, hsub => by cases hsub
  | a :: rest, h, hsub => by
    simp only [go2, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go2_indep2 h.2 hsub'
    | cons_cons _ _ => exact h.1.1

lemma go2_step {u v : Node} {tail : List Node} : ∀ {L : List Node},
    go2 u L = true → List.Sublist (v :: tail) L → (∀ x ∈ tail, adjN v x = true) →
    ∃ L', go3 u v L' = true ∧ List.Sublist tail L'
  | [], _, hsub, _ => by cases hsub
  | a :: rest, h, hsub, hadj => by
    simp only [go2, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go2_step h.2 hsub' hadj
    | cons_cons _ hsub' => exact ⟨rest.filter (adjN v), h.1.2, sublist_filter_of_all hsub' hadj⟩

lemma go1_indep1 {u : Node} : ∀ {L : List Node},
    go1 L = true → List.Sublist [u] L → indep1N u = true
  | [], _, hsub => by cases hsub
  | a :: rest, h, hsub => by
    simp only [go1, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go1_indep1 h.2 hsub'
    | cons_cons _ _ => exact h.1.1

lemma go1_step {u : Node} {tail : List Node} : ∀ {L : List Node},
    go1 L = true → List.Sublist (u :: tail) L → (∀ x ∈ tail, adjN u x = true) →
    ∃ L', go2 u L' = true ∧ List.Sublist tail L'
  | [], _, hsub, _ => by cases hsub
  | a :: rest, h, hsub, hadj => by
    simp only [go1, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' => exact go1_step h.2 hsub' hadj
    | cons_cons _ hsub' => exact ⟨rest.filter (adjN u), h.1.2, sublist_filter_of_all hsub' hadj⟩

lemma clique_indep1 {i : ℕ} (hi : i < 175) : ∃ r < 4, Kval r i ≠ 0 := by
  have hsub : List.Sublist [nodeOf i] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i] (by simp) (by simpa)).map nodeOf
  obtain ⟨r, hr, hne⟩ := List.any_eq_true.mp (go1_indep1 go1_ok hsub)
  rw [nodeOf_k] at hne
  exact ⟨r, List.mem_range.mp hr, bne_iff_ne.mp hne⟩

lemma clique_indep2 {i j : ℕ} (hi : i < 175) (hj : j < 175) (hij : i < j) (ha : adjB i j = true) :
    ∃ r0 r1, r0 < 4 ∧ r1 < 4 ∧ det2Z r0 r1 i j ≠ 0 := by
  have hsub : List.Sublist [nodeOf i, nodeOf j] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i, j] (by simp [hij]) (by simp [hi, hj])).map nodeOf
  obtain ⟨L1, hgo2, hsub1⟩ := go1_step go1_ok hsub (by simp [adjN_nodeOf, ha])
  obtain ⟨⟨r0, r1⟩, hmem, hne⟩ := List.any_eq_true.mp (go2_indep2 hgo2 hsub1)
  rw [det2N_nodeOf] at hne
  have hlt := decide_eq_true_eq.mp (List.all_eq_true.mp pairs2_lt (r0, r1) hmem)
  exact ⟨r0, r1, hlt.1, hlt.2, bne_iff_ne.mp hne⟩

lemma clique_check3 {i j k : ℕ} (hi : i < 175) (hj : j < 175) (hk : k < 175)
    (hij : i < j) (hjk : j < k) (haij : adjB i j = true) (haik : adjB i k = true)
    (hajk : adjB j k = true) :
    (∃ r0 r1 r2, r0 < 4 ∧ r1 < 4 ∧ r2 < 4 ∧ det3Z r0 r1 r2 i j k ≠ 0) ∨
    (rb i &&& rb j &&& rb k) ≠ 0 := by
  have hik : i < k := lt_trans hij hjk
  have hsub : List.Sublist [nodeOf i, nodeOf j, nodeOf k] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i, j, k] (by simp [hij, hik, hjk]) (by simp [hi, hj, hk])).map nodeOf
  obtain ⟨L1, hgo2, hsub1⟩ := go1_step go1_ok hsub (by simp [adjN_nodeOf, haij, haik])
  obtain ⟨L2, hgo3, hsub2⟩ := go2_step hgo2 hsub1 (by simp [adjN_nodeOf, hajk])
  rcases go3_check hgo3 hsub2 with hind | hdep
  · left
    obtain ⟨⟨r0, r1, r2⟩, hmem, hne⟩ := List.any_eq_true.mp hind
    rw [det3N_nodeOf] at hne
    have hlt := decide_eq_true_eq.mp (List.all_eq_true.mp triples3_lt (r0, r1, r2) hmem)
    exact ⟨r0, r1, r2, hlt.1, hlt.2.1, hlt.2.2, bne_iff_ne.mp hne⟩
  · exact Or.inr (bne_iff_ne.mp hdep)

lemma no_clique4 {i j k l : ℕ} (hi : i < 175) (hj : j < 175) (hk : k < 175) (hl : l < 175)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (haij : adjB i j = true) (haik : adjB i k = true) (hail : adjB i l = true)
    (hajk : adjB j k = true) (hajl : adjB j l = true) (hakl : adjB k l = true) : False := by
  have hik : i < k := lt_trans hij hjk
  have hil : i < l := lt_trans hik hkl
  have hjl : j < l := lt_trans hjk hkl
  have hsub : List.Sublist [nodeOf i, nodeOf j, nodeOf k, nodeOf l] allNodes := by
    rw [allNodes_eq]
    exact (sublist_range_of_lt 175 [i, j, k, l]
      (by simp [hij, hik, hil, hjk, hjl, hkl]) (by simp [hi, hj, hk, hl])).map nodeOf
  obtain ⟨L1, hgo2, hsub1⟩ := go1_step go1_ok hsub (by simp [adjN_nodeOf, haij, haik, hail])
  obtain ⟨L2, hgo3, hsub2⟩ := go2_step hgo2 hsub1 (by simp [adjN_nodeOf, hajk, hajl])
  exact go3_no4 hgo3 hsub2 hakl

end OC02Cert
