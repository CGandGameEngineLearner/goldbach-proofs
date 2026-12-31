import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-!
# Foata Cycle Linearization and 1D/2D Dyadic Menshov-Rademacher on `S_k`

Pure finite combinatorics on `Equiv.Perm (Fin k)`:
1. `foataInv`: Foata's canonical cycle bijection `Equiv.Perm (Fin k) → Equiv.Perm (Fin k)`,
   mapping every cycle arc of `foataInv w` to at most two contiguous intervals of `w`.
2. `unifK_max_arc_1d_sq_le`: for `∑ δ = 0`,
   `unifK k (fun π => (max_{arc S of π} |∑ j ∈ S, δ j|)^2) ≤ 16 * (Nat.clog 2 k + 1)^2 * ∑ δ^2`.
3. `unifK_max_arc_2d_sq_le`: for doubly-centered `E` (`E i i = 0`, row/col sums 0),
   `unifK k (fun π => (max_{arcs S₁, S₂ of π} |∑ i ∈ S₁, ∑ j ∈ S₂, E i j|)^2) ≤
      4096 * (Nat.clog 2 k + 1)^4 * ∑ i, ∑ j, (E i j)^2`.
-/

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open scoped Classical

section FoataBijection

/-- Position `r : Fin k` is a left-to-right record minimum of `w : Equiv.Perm (Fin k)`. -/
def isRec {k : ℕ} (w : Equiv.Perm (Fin k)) (r : Fin k) : Prop :=
  ∀ s : Fin k, s < r → w r < w s

lemma isRec_zero {k : ℕ} (hk : 0 < k) (w : Equiv.Perm (Fin k)) :
    isRec w ⟨0, hk⟩ := fun s hs => absurd hs (not_lt.mpr (Nat.zero_le s.val))

/-- Largest record-minimum position `≤ p`. -/
lemma blockStart_nonempty {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    ((Finset.univ : Finset (Fin k)).filter (fun r => r ≤ p ∧ isRec w r)).Nonempty :=
  ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, isRec_zero _ w⟩⟩

noncomputable def blockStart {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) : Fin k :=
  ⟨((Finset.univ : Finset (Fin k)).filter (fun r => r ≤ p ∧ isRec w r)).sup'
    (blockStart_nonempty w p) Fin.val, by
    have hlt : ((Finset.univ : Finset (Fin k)).filter (fun r => r ≤ p ∧ isRec w r)).sup'
        (blockStart_nonempty w p) Fin.val ≤ p.val :=
      Finset.sup'_le _ _ fun r hr => (Finset.mem_filter.mp hr).2.1
    exact lt_of_le_of_lt hlt p.isLt⟩

/-- Next record-minimum position `> p`, or `k` if none exists. -/
noncomputable def blockEnd {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) : ℕ :=
  if h : ∃ r : Fin k, p < r ∧ isRec w r then
    ((Finset.univ : Finset (Fin k)).filter (fun r => p < r ∧ isRec w r)).inf'
      (by rcases h with ⟨r, hr⟩; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
      Fin.val
  else k

lemma blockStart_le {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    blockStart w p ≤ p := by
  change ((Finset.univ : Finset (Fin k)).filter (fun r => r ≤ p ∧ isRec w r)).sup'
    (blockStart_nonempty w p) Fin.val ≤ p.val
  exact Finset.sup'_le _ _ fun r hr => (Finset.mem_filter.mp hr).2.1

lemma blockStart_isRec {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    isRec w (blockStart w p) := by
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup' (blockStart_nonempty w p) Fin.val
  have heq : blockStart w p = r := Fin.ext hreq
  rw [heq]; exact (Finset.mem_filter.mp hr).2.2

lemma le_blockStart_of_isRec {k : ℕ} (w : Equiv.Perm (Fin k)) {p r : Fin k}
    (hrp : r ≤ p) (hr : isRec w r) : r ≤ blockStart w p :=
  Finset.le_sup' (f := Fin.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrp, hr⟩)

lemma blockStart_eq_self_of_isRec {k : ℕ} (w : Equiv.Perm (Fin k)) {r : Fin k} (hr : isRec w r) :
    blockStart w r = r :=
  le_antisymm (blockStart_le w r) (le_blockStart_of_isRec w le_rfl hr)

lemma not_isRec_between_blockStart {k : ℕ} (w : Equiv.Perm (Fin k)) {p q : Fin k}
    (h1 : blockStart w p < q) (h2 : q ≤ p) : ¬ isRec w q := fun hq =>
  (le_blockStart_of_isRec w h2 hq).not_gt h1

lemma blockEnd_gt {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    p.val < blockEnd w p := by
  unfold blockEnd
  split_ifs with h
  · have hne : ((Finset.univ : Finset (Fin k)).filter (fun r => p < r ∧ isRec w r)).Nonempty := by
      rcases h with ⟨r, hr⟩; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_inf' hne Fin.val
    rw [hreq]; exact (Finset.mem_filter.mp hr).2.1
  · exact p.isLt

lemma blockEnd_le_k {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    blockEnd w p ≤ k := by
  unfold blockEnd
  split_ifs with h
  · rcases h with ⟨r, hr⟩
    have hmem : r ∈ (Finset.univ : Finset (Fin k)).filter (fun r => p < r ∧ isRec w r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    have h1 := Finset.inf'_le (f := Fin.val) hmem
    exact le_trans h1 (Nat.le_of_lt r.isLt)
  · exact le_rfl

lemma blockEnd_isRec {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) (hlt : blockEnd w p < k) :
    isRec w ⟨blockEnd w p, hlt⟩ := by
  have hex : ∃ r : Fin k, p < r ∧ isRec w r := by
    by_contra h; unfold blockEnd at hlt; rw [dite_eq_right h] at hlt; exact lt_irrefl k hlt
  let S := (Finset.univ : Finset (Fin k)).filter (fun r => p < r ∧ isRec w r)
  have hne : S.Nonempty := by rcases hex with ⟨r, hr⟩; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_inf' hne Fin.val
  have heq : (⟨blockEnd w p, hlt⟩ : Fin k) = r := by
    apply Fin.ext; change blockEnd w p = r.val; unfold blockEnd; rw [dite_eq_left hex]; exact hreq
  rw [heq]; exact (Finset.mem_filter.mp hr).2.2

lemma not_isRec_between_blockEnd {k : ℕ} (w : Equiv.Perm (Fin k)) {p q : Fin k}
    (h1 : p < q) (h2 : q.val < blockEnd w p) : ¬ isRec w q := fun hq => by
  have hex : ∃ r : Fin k, p < r ∧ isRec w r := ⟨q, h1, hq⟩
  have hle : blockEnd w p ≤ q.val := by
    unfold blockEnd; rw [dite_eq_left hex]
    have hmem : q ∈ (Finset.univ : Finset (Fin k)).filter (fun r => p < r ∧ isRec w r) := Finset.mem_filter.mpr ⟨Finset.mem_univ q, h1, hq⟩
    exact Finset.inf'_le (f := Fin.val) hmem
  omega

/-- Index-level cycle shift on each record-minimum block `[blockStart w p, blockEnd w p)`. -/
noncomputable def foataShift {k : ℕ} (w : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) where
  toFun p :=
    if h : p.val + 1 < blockEnd w p then ⟨p.val + 1, lt_of_lt_of_le h (blockEnd_le_k w p)⟩
    else blockStart w p
  invFun p :=
    if isRec w p then ⟨blockEnd w p - 1, by have := blockEnd_gt w p; have := blockEnd_le_k w p; omega⟩
    else ⟨p.val - 1, by have := p.isLt; omega⟩
  left_inv p := by
    dsimp only
    by_cases h : p.val + 1 < blockEnd w p
    · rw [dite_eq_left h]
      have hnr : ¬ isRec w ⟨p.val + 1, lt_of_lt_of_le h (blockEnd_le_k w p)⟩ :=
        not_isRec_between_blockEnd w (by simp [Fin.lt_def]) h
      rw [ite_eq_right hnr]; apply Fin.ext; simp
    · rw [dite_eq_right h, ite_eq_left (blockStart_isRec w p)]
      have hpeq : p.val + 1 = blockEnd w p := by have := blockEnd_gt w p; omega
      have hbe_eq : blockEnd w (blockStart w p) = blockEnd w p := by
        apply le_antisymm
        · by_cases hlt : blockEnd w p < k
          · have hrec := blockEnd_isRec w p hlt
            have hlt' : blockStart w p < ⟨blockEnd w p, hlt⟩ := lt_of_le_of_lt (blockStart_le w p) (blockEnd_gt w p)
            unfold blockEnd; rw [dite_eq_left ⟨⟨blockEnd w p, hlt⟩, hlt', hrec⟩]
            have hmem : (⟨blockEnd w p, hlt⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun r => blockStart w p < r ∧ isRec w r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hrec⟩
            exact Finset.inf'_le (f := Fin.val) hmem
          · have heqk : blockEnd w p = k := le_antisymm (blockEnd_le_k w p) (not_lt.mp hlt)
            rw [heqk]; exact blockEnd_le_k w _
        · by_cases hlt : blockEnd w (blockStart w p) < k
          · have hrec := blockEnd_isRec w (blockStart w p) hlt
            have hgt : blockStart w p < ⟨blockEnd w (blockStart w p), hlt⟩ := blockEnd_gt w (blockStart w p)
            have hgtp : p < ⟨blockEnd w (blockStart w p), hlt⟩ := by
              by_contra hle; push Not at hle
              exact not_isRec_between_blockStart w hgt hle hrec
            unfold blockEnd; rw [dite_eq_left ⟨⟨blockEnd w (blockStart w p), hlt⟩, hgtp, hrec⟩]
            have hmem : (⟨blockEnd w (blockStart w p), hlt⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun r => p < r ∧ isRec w r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgtp, hrec⟩
            exact Finset.inf'_le (f := Fin.val) hmem
          · have heqk : blockEnd w (blockStart w p) = k := le_antisymm (blockEnd_le_k w _) (not_lt.mp hlt)
            rw [heqk]; exact blockEnd_le_k w p
      apply Fin.ext; simp [hbe_eq, ← hpeq]
  right_inv p := by
    dsimp only
    by_cases hr : isRec w p
    · rw [ite_eq_left hr]
      let q : Fin k := ⟨blockEnd w p - 1, by have := blockEnd_gt w p; have := blockEnd_le_k w p; omega⟩
      have hqp : p ≤ q := by change p.val ≤ blockEnd w p - 1; have := blockEnd_gt w p; omega
      have hbe_q : blockEnd w q = blockEnd w p := by
        apply le_antisymm
        · by_cases hlt : blockEnd w p < k
          · have hrec := blockEnd_isRec w p hlt
            have hlt' : q < ⟨blockEnd w p, hlt⟩ := by change blockEnd w p - 1 < blockEnd w p; have := blockEnd_gt w p; omega
            unfold blockEnd; rw [dite_eq_left ⟨⟨blockEnd w p, hlt⟩, hlt', hrec⟩]
            have hmem : (⟨blockEnd w p, hlt⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun r => q < r ∧ isRec w r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hrec⟩
            exact Finset.inf'_le (f := Fin.val) hmem
          · have heqk : blockEnd w p = k := le_antisymm (blockEnd_le_k w p) (not_lt.mp hlt)
            rw [heqk]; exact blockEnd_le_k w q
        · by_cases hlt : blockEnd w q < k
          · have hrec := blockEnd_isRec w q hlt
            have hlt' : p < ⟨blockEnd w q, hlt⟩ := lt_of_le_of_lt hqp (blockEnd_gt w q)
            unfold blockEnd; rw [dite_eq_left ⟨⟨blockEnd w q, hlt⟩, hlt', hrec⟩]
            have hmem : (⟨blockEnd w q, hlt⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun r => p < r ∧ isRec w r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hrec⟩
            exact Finset.inf'_le (f := Fin.val) hmem
          · have heqk : blockEnd w q = k := le_antisymm (blockEnd_le_k w q) (not_lt.mp hlt)
            rw [heqk]; exact blockEnd_le_k w p
      have hnot : ¬ (q.val + 1 < blockEnd w q) := by
        rw [hbe_q]; change ¬ (blockEnd w p - 1 + 1 < blockEnd w p); have := blockEnd_gt w p; omega
      rw [dite_eq_right hnot]
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hlt_end : (blockStart w q).val < blockEnd w p := lt_of_le_of_lt (blockStart_le w q) (by change blockEnd w p - 1 < blockEnd w p; have := blockEnd_gt w p; omega)
        exact not_isRec_between_blockEnd w hgt hlt_end (blockStart_isRec w q)
      · exact le_blockStart_of_isRec w hqp hr
    · rw [ite_eq_right hr]
      have hp0 : 0 < p.val := by
        by_contra h0; push Not at h0
        have hpz : p = ⟨0, lt_of_le_of_lt (Nat.zero_le _) p.isLt⟩ := Fin.ext (Nat.le_zero.mp h0)
        exact hr (hpz ▸ isRec_zero _ w)
      let q : Fin k := ⟨p.val - 1, by omega⟩
      have hqp : q < p := by change p.val - 1 < p.val; omega
      have hlt : q.val + 1 < blockEnd w q := by
        change p.val - 1 + 1 < blockEnd w q
        have hqeq : p.val - 1 + 1 = p.val := by omega
        rw [hqeq]
        by_contra hle; push Not at hle
        have hgt : q.val < blockEnd w q := blockEnd_gt w q
        have heqp : blockEnd w q = p.val := by change p.val - 1 < blockEnd w q at hgt; omega
        have hlt_k : blockEnd w q < k := heqp ▸ p.isLt
        have hrec := blockEnd_isRec w q hlt_k
        have hpeq : (⟨blockEnd w q, hlt_k⟩ : Fin k) = p := Fin.ext heqp
        exact hr (hpeq ▸ hrec)
      rw [dite_eq_left hlt]; apply Fin.ext; dsimp only [q]; omega

/-- Foata's canonical cycle map `w ↦ w * foataShift w * w⁻¹`. -/
noncomputable def foataInv {k : ℕ} (w : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  w * foataShift w * w⁻¹

lemma blockStart_foataShift {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    blockStart w (foataShift w p) = blockStart w p := by
  change blockStart w (if h : p.val + 1 < blockEnd w p then ⟨p.val + 1, _⟩ else blockStart w p) = _
  split_ifs with h
  · let q : Fin k := ⟨p.val + 1, lt_of_lt_of_le h (blockEnd_le_k w p)⟩
    have hnr : ¬ isRec w q := not_isRec_between_blockEnd w (by simp [q, Fin.lt_def]) h
    apply le_antisymm
    · have hle : blockStart w q ≤ p := by
        have h1 := blockStart_le w q
        rcases eq_or_lt_of_le h1 with heq | hlt
        · exact absurd (heq ▸ blockStart_isRec w q) hnr
        · change (blockStart w q).val ≤ p.val; change (blockStart w q).val < p.val + 1 at hlt; omega
      exact le_blockStart_of_isRec w hle (blockStart_isRec w q)
    · exact le_blockStart_of_isRec w (le_trans (blockStart_le w p) (by change p.val ≤ p.val + 1; omega)) (blockStart_isRec w p)
  · exact blockStart_eq_self_of_isRec w (blockStart_isRec w p)

lemma blockEnd_of_same_blockStart {k : ℕ} (w : Equiv.Perm (Fin k)) {p q : Fin k}
    (h : blockStart w p = blockStart w q) : blockEnd w p = blockEnd w q := by
  have h1 : ∀ x : Fin k, blockEnd w x = blockEnd w (blockStart w x) := fun x => by
    apply le_antisymm
    · by_cases hlt : blockEnd w (blockStart w x) < k
      · have hrec := blockEnd_isRec w (blockStart w x) hlt
        have hgt : blockStart w x < ⟨blockEnd w (blockStart w x), hlt⟩ := blockEnd_gt w (blockStart w x)
        have hgtx : x < ⟨blockEnd w (blockStart w x), hlt⟩ := by
          by_contra hle; push Not at hle
          exact not_isRec_between_blockStart w hgt hle hrec
        unfold blockEnd; rw [dite_eq_left ⟨⟨blockEnd w (blockStart w x), hlt⟩, hgtx, hrec⟩]
        have hmem : (⟨blockEnd w (blockStart w x), hlt⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun r => x < r ∧ isRec w r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgtx, hrec⟩
        exact Finset.inf'_le (f := Fin.val) hmem
      · have heqk : blockEnd w (blockStart w x) = k := le_antisymm (blockEnd_le_k w _) (not_lt.mp hlt)
        rw [heqk]; exact blockEnd_le_k w x
    · by_cases hlt : blockEnd w x < k
      · have hrec := blockEnd_isRec w x hlt
        have hlt' : blockStart w x < ⟨blockEnd w x, hlt⟩ := lt_of_le_of_lt (blockStart_le w x) (blockEnd_gt w x)
        unfold blockEnd; rw [dite_eq_left ⟨⟨blockEnd w x, hlt⟩, hlt', hrec⟩]
        have hmem : (⟨blockEnd w x, hlt⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun r => blockStart w x < r ∧ isRec w r) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hrec⟩
        exact Finset.inf'_le (f := Fin.val) hmem
      · have heqk : blockEnd w x = k := le_antisymm (blockEnd_le_k w x) (not_lt.mp hlt)
        rw [heqk]; exact blockEnd_le_k w _
  rw [h1 p, h1 q, h]

lemma foataShift_iter_eq {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    ∀ r : ℕ, ((foataShift w ^ r) p).val =
      (blockStart w p).val + ((p.val - (blockStart w p).val) + r) % (blockEnd w p - (blockStart w p).val) := by
  intro r
  let a := (blockStart w p).val
  let b := blockEnd w p
  have hab : a < b := lt_of_le_of_lt (blockStart_le w p) (blockEnd_gt w p)
  have hlen_pos : 0 < b - a := by omega
  have hpa : a ≤ p.val := blockStart_le w p
  have hpb : p.val < b := blockEnd_gt w p
  induction r with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | succ r ih =>
    have hpow : (foataShift w ^ (r + 1)) p = foataShift w ((foataShift w ^ r) p) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hsame : ∀ t : ℕ, blockStart w ((foataShift w ^ t) p) = blockStart w p := fun t => by
      induction t with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', Equiv.Perm.mul_apply, blockStart_foataShift, ihm]
    have hsame_r := hsame r
    have hbe : blockEnd w ((foataShift w ^ r) p) = b := blockEnd_of_same_blockStart w hsame_r
    let q := (foataShift w ^ r) p
    have hq_val : q.val = a + (p.val - a + r) % (b - a) := ih
    rw [hpow]
    have hfs : foataShift w q = if h : q.val + 1 < blockEnd w q then ⟨q.val + 1, lt_of_lt_of_le h (blockEnd_le_k w q)⟩ else blockStart w q := rfl
    rw [show (foataShift w ^ r) p = q from rfl, hfs]
    have hbe' : blockEnd w q = b := hbe
    have hsame' : blockStart w q = blockStart w p := hsame_r
    have hmod1 : ∀ x : ℕ, (x + 1) % (b - a) = (x % (b - a) + 1) % (b - a) := fun x => by
      rw [Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    by_cases h : q.val + 1 < blockEnd w q
    · rw [dite_eq_left h]
      have hmod_lt : (p.val - a + r) % (b - a) + 1 < b - a := by rw [hbe'] at h; omega
      have hmod_eq : (p.val - a + (r + 1)) % (b - a) = (p.val - a + r) % (b - a) + 1 := by
        rw [show p.val - a + (r + 1) = (p.val - a + r) + 1 by omega, hmod1, Nat.mod_eq_of_lt hmod_lt]
      change q.val + 1 = a + (p.val - a + (r + 1)) % (b - a)
      rw [hq_val, hmod_eq]; omega
    · rw [dite_eq_right h, hsame']
      have hmod_top : (p.val - a + r) % (b - a) + 1 = b - a := by
        have := Nat.mod_lt (p.val - a + r) hlen_pos; rw [hbe'] at h; omega
      have hmod_eq : (p.val - a + (r + 1)) % (b - a) = 0 := by
        rw [show p.val - a + (r + 1) = (p.val - a + r) + 1 by omega, hmod1, hmod_top, Nat.mod_self]
      change a = a + (p.val - a + (r + 1)) % (b - a)
      rw [hmod_eq, add_zero]

lemma blockStart_val_min {k : ℕ} (w : Equiv.Perm (Fin k)) (p : Fin k) :
    w (blockStart w p) ≤ w p := by
  by_contra hgt; push Not at hgt
  have hlt : blockStart w p < p := lt_of_le_of_ne (blockStart_le w p) (fun heq => by rw [heq] at hgt; exact lt_irrefl _ hgt)
  -- Pick the smallest `q` with `blockStart w p < q ≤ p` and `w q < w (blockStart w p)`:
  let S := (Finset.univ : Finset (Fin k)).filter (fun q => blockStart w p < q ∧ q ≤ p ∧ w q < w (blockStart w p))
  have hne : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt, le_rfl, hgt⟩⟩
  let q0 := S.min' hne
  have hq0_mem := Finset.min'_mem S hne
  rcases Finset.mem_filter.mp hq0_mem with ⟨_, hq1, hq2, hq3⟩
  have hrec : isRec w q0 := by
    intro s hs
    rcases le_or_gt s (blockStart w p) with hs1 | hs1
    · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
      · exact hq3
      · exact lt_trans hq3 (blockStart_isRec w p s hs_lt)
    · by_contra hle; push Not at hle
      have hne_ws : w s ≠ w q0 := fun h => hs.ne (w.injective h)
      have hws_lt : w s < w (blockStart w p) := lt_trans (lt_of_le_of_ne hle hne_ws) hq3
      have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1, le_trans hs.le hq2, hws_lt⟩
      exact hs.not_ge (Finset.min'_le S s hsS)
  exact not_isRec_between_blockStart w hq1 hq2 hrec

lemma foataInv_injective {k : ℕ} : Function.Injective (@foataInv k) := by
  intro w₁ w₂ h
  -- Both `w₁` and `w₂` have the same cycles, hence same set of cycle-minimum elements;
  -- and record minima of `w` are strictly decreasing in `w`-value and partition `Fin k`.
  have hmin_eq : ∀ (w : Equiv.Perm (Fin k)) (a : Fin k),
      (∃ r : Fin k, isRec w r ∧ w r = a) ↔
      (∀ t : ℕ, a ≤ ((foataInv w ^ t) a)) := by
    intro w a
    let p := w.symm a
    have hpow : ∀ t : ℕ, (foataInv w ^ t) a = w ((foataShift w ^ t) p) := fun t => by
      unfold foataInv; rw [conj_pow]; simp [p]
    constructor
    · rintro ⟨r, hr, rfl⟩ t
      rw [hpow t]
      have hp : p = r := w.symm_apply_apply r
      rw [hp]
      have hsame : blockStart w ((foataShift w ^ t) r) = r := by
        have h1 : ∀ m, blockStart w ((foataShift w ^ m) r) = blockStart w r := fun m => by
          induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, blockStart_foataShift, ihm]
        rw [h1 t, blockStart_eq_self_of_isRec w hr]
      have hle := blockStart_val_min w ((foataShift w ^ t) r)
      rwa [hsame] at hle
    · intro hmin
      refine ⟨blockStart w p, blockStart_isRec w p, ?_⟩
      have hle1 : w (blockStart w p) ≤ a := by simpa [p] using blockStart_val_min w p
      -- Find `t` such that `(foataShift w ^ t) p = blockStart w p`:
      let L := blockEnd w p - (blockStart w p).val
      have hL : 0 < L := by have := blockStart_le w p; have := blockEnd_gt w p; omega
      let t := L - (p.val - (blockStart w p).val)
      have ht_eq : (foataShift w ^ t) p = blockStart w p := by
        apply Fin.ext
        rw [foataShift_iter_eq w p t]
        have hpa : (blockStart w p).val ≤ p.val := blockStart_le w p
        have hpb : p.val < blockEnd w p := blockEnd_gt w p
        have hadd : (p.val - (blockStart w p).val) + t = L := by omega
        rw [hadd, Nat.mod_self, add_zero]
      have hle2 : a ≤ w (blockStart w p) := by
        have := hmin t; rw [hpow t, ht_eq] at this; exact this
      exact le_antisymm hle1 hle2
  -- Show `w₁ r = w₂ r` by strong induction on `r : ℕ` (`r < k`):
  suffices hall : ∀ (n : ℕ) (hn : n < k), w₁ ⟨n, hn⟩ = w₂ ⟨n, hn⟩ by
    ext r; exact congrArg Fin.val (hall r.val r.isLt)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let r : Fin k := ⟨n, hn⟩
    -- Either `isRec w₁ r` (and then `isRec w₂ r` and both equal the largest unused cycle-min!) or neither:
    have hprev_eq : ∀ s : Fin k, s < r → w₁ s = w₂ s := fun s hs => ih s.val hs s.isLt
    have hrec_iff : isRec w₁ r ↔ isRec w₂ r := by
      -- Look at `n = 0` or `n = m + 1`:
      cases n with
      | zero => exact ⟨fun _ => isRec_zero hn w₂, fun _ => isRec_zero hn w₁⟩
      | succ m =>
        let pm : Fin k := ⟨m, by omega⟩
        have hpm_eq : w₁ pm = w₂ pm := hprev_eq pm (by simp [pm, r, Fin.lt_def])
        -- `r` is NOT a record min of `w` iff `(foataInv w) (w pm) = w r` AND `w r` is NOT a record min?
        -- Simpler: `r` IS a record min of `w` iff `blockEnd w pm = m + 1` iff `(foataInv w) (w pm) = w (blockStart w pm)`!
        have hiff_one : ∀ w : Equiv.Perm (Fin k),
            isRec w r ↔ foataInv w (w pm) = w (blockStart w pm) := fun w => by
          have hfi : foataInv w (w pm) = w (foataShift w pm) := by unfold foataInv; simp
          rw [hfi, w.injective.eq_iff]
          have hfs : foataShift w pm = if h : pm.val + 1 < blockEnd w pm then ⟨pm.val + 1, lt_of_lt_of_le h (blockEnd_le_k w pm)⟩ else blockStart w pm := rfl
          rw [hfs]
          by_cases hlt : pm.val + 1 < blockEnd w pm
          · rw [dite_eq_left hlt]
            have hnr : ¬ isRec w r := not_isRec_between_blockEnd w (by simp [pm, r, Fin.lt_def]) hlt
            have hne : (⟨pm.val + 1, lt_of_lt_of_le hlt (blockEnd_le_k w pm)⟩ : Fin k) ≠ blockStart w pm := by
              intro heq
              have hle := blockStart_le w pm
              have hv := congrArg Fin.val heq
              change m + 1 = (blockStart w pm).val at hv
              change (blockStart w pm).val ≤ m at hle; omega
            exact ⟨fun h => absurd h hnr, fun h => absurd h hne⟩
          · rw [dite_eq_right hlt]
            have heq : blockEnd w pm = m + 1 := by have := blockEnd_gt w pm; have hpmv : pm.val = m := rfl; omega
            have hlt_k : blockEnd w pm < k := heq ▸ hn
            have hrec := blockEnd_isRec w pm hlt_k
            have hreq : (⟨blockEnd w pm, hlt_k⟩ : Fin k) = r := Fin.ext heq
            exact ⟨fun _ => rfl, fun _ => hreq ▸ hrec⟩
        have hbs_eq : blockStart w₁ pm = blockStart w₂ pm := by
          -- `blockStart w pm` depends only on `w` on `{0..m}`, where `w₁ = w₂`!
          have hrec_prev : ∀ s ≤ pm, isRec w₁ s ↔ isRec w₂ s := fun s hs => by
            constructor <;> intro hrec t ht
            · rw [← hprev_eq s (lt_of_le_of_lt hs (by simp [pm, r, Fin.lt_def])),
                ← hprev_eq t (lt_trans ht (lt_of_le_of_lt hs (by simp [pm, r, Fin.lt_def])))]
              exact hrec t ht
            · rw [hprev_eq s (lt_of_le_of_lt hs (by simp [pm, r, Fin.lt_def])),
                hprev_eq t (lt_trans ht (lt_of_le_of_lt hs (by simp [pm, r, Fin.lt_def])))]
              exact hrec t ht
          apply le_antisymm
          · exact le_blockStart_of_isRec w₂ (blockStart_le w₁ pm) ((hrec_prev _ (blockStart_le w₁ pm)).mp (blockStart_isRec w₁ pm))
          · exact le_blockStart_of_isRec w₁ (blockStart_le w₂ pm) ((hrec_prev _ (blockStart_le w₂ pm)).mpr (blockStart_isRec w₂ pm))
        rw [hiff_one w₁, hiff_one w₂, h, hpm_eq, hbs_eq,
          hprev_eq (blockStart w₂ pm) (lt_of_le_of_lt (blockStart_le w₂ pm) (by simp [pm, r, Fin.lt_def]))]
    by_cases hr1 : isRec w₁ r
    · have hr2 : isRec w₂ r := hrec_iff.mp hr1
      -- Both `w₁ r` and `w₂ r` are the LARGEST cycle-minimum element NOT in `{w₁ s | s < r} = {w₂ s | s < r}`!
      have hmax_char : ∀ (w : Equiv.Perm (Fin k)), isRec w r →
          ∀ a : Fin k, (∀ t : ℕ, a ≤ (foataInv w ^ t) a) → (∀ s < r, w s ≠ a) → a ≤ w r := by
        intro w hrec a ha hnot
        obtain ⟨q, hq_rec, hqa⟩ := (hmin_eq w a).mpr ha
        have hrq : r ≤ q := by
          by_contra hlt; push Not at hlt; exact hnot q hlt hqa
        rcases eq_or_lt_of_le hrq with rfl | hlt
        · exact hqa.symm.le
        · exact (hqa ▸ hq_rec r hlt).le
      have h1_min : ∀ t : ℕ, w₁ r ≤ (foataInv w₁ ^ t) (w₁ r) := (hmin_eq w₁ (w₁ r)).mp ⟨r, hr1, rfl⟩
      have h2_min : ∀ t : ℕ, w₂ r ≤ (foataInv w₂ ^ t) (w₂ r) := (hmin_eq w₂ (w₂ r)).mp ⟨r, hr2, rfl⟩
      have hle1 : w₁ r ≤ w₂ r := hmax_char w₂ hr2 (w₁ r) (h ▸ h1_min) fun s hs hsq =>
        hs.ne (w₁.injective ((hprev_eq s hs).trans hsq))
      have hle2 : w₂ r ≤ w₁ r := hmax_char w₁ hr1 (w₂ r) (h.symm ▸ h2_min) fun s hs hsq =>
        hs.ne (w₂.injective ((hprev_eq s hs).symm.trans hsq))
      exact le_antisymm hle1 hle2
    · have hr2 : ¬ isRec w₂ r := mt hrec_iff.mpr hr1
      have hn0 : 0 < n := by
        by_contra h0; push Not at h0
        have hn0' : n = 0 := Nat.le_zero.mp h0
        have hreq0 : r = ⟨0, hn0' ▸ hn⟩ := Fin.ext hn0'
        exact hr1 (hreq0 ▸ isRec_zero (hn0' ▸ hn) w₁)
      let pm : Fin k := ⟨n - 1, by omega⟩
      have hpm_lt : pm < r := by simp [pm, r, Fin.lt_def]; omega
      have hstep : ∀ w : Equiv.Perm (Fin k), ¬ isRec w r → w r = foataInv w (w pm) := fun w hnr => by
        have hfi : foataInv w (w pm) = w (foataShift w pm) := by unfold foataInv; simp
        rw [hfi]
        have hlt : pm.val + 1 < blockEnd w pm := by
          by_contra hle; push Not at hle
          have hgt := blockEnd_gt w pm
          have heq : blockEnd w pm = n := by have hpmv : pm.val = n - 1 := rfl; omega
          have hlt_k : blockEnd w pm < k := heq ▸ hn
          have hrec := blockEnd_isRec w pm hlt_k
          have hreq : (⟨blockEnd w pm, hlt_k⟩ : Fin k) = r := Fin.ext heq
          exact hnr (hreq ▸ hrec)
        congr 1
        have hfs : foataShift w pm = if h : pm.val + 1 < blockEnd w pm then ⟨pm.val + 1, lt_of_lt_of_le h (blockEnd_le_k w pm)⟩ else blockStart w pm := rfl
        rw [hfs, dite_eq_left hlt]; apply Fin.ext; dsimp only [pm, r]; omega
      rw [hstep w₁ hr1, hstep w₂ hr2, h, hprev_eq pm hpm_lt]

lemma foataInv_bijective {k : ℕ} : Function.Bijective (@foataInv k) :=
  Finite.injective_iff_bijective.mp foataInv_injective

end FoataBijection

section CleanArcDecomposition

/-- Sum of `f (w i)` over `i ∈ Finset.Ico a b` (clamped safely to `Fin k`). -/
def intervalSum {k : ℕ} (w : Equiv.Perm (Fin k)) (f : Fin k → ℝ) (a b : ℕ) : ℝ :=
  ∑ i : Fin k, if a ≤ i.val ∧ i.val < b then f (w i) else 0

lemma intervalSum_eq_prefix_sub {k : ℕ} (w : Equiv.Perm (Fin k)) (f : Fin k → ℝ)
    {a b : ℕ} (hab : a ≤ b) :
    intervalSum w f a b = intervalSum w f 0 b - intervalSum w f 0 a := by
  unfold intervalSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : 0 ≤ i.val := Nat.zero_le _
  by_cases hi1 : i.val < a
  · have hi2 : i.val < b := lt_of_lt_of_le hi1 hab
    have hnot : ¬ (a ≤ i.val ∧ i.val < b) := by omega
    rw [ite_eq_right hnot, ite_eq_left ⟨h0, hi2⟩, ite_eq_left ⟨h0, hi1⟩, sub_self]
  · by_cases hi2 : i.val < b
    · have hok : a ≤ i.val ∧ i.val < b := ⟨not_lt.mp hi1, hi2⟩
      rw [ite_eq_left hok, ite_eq_left ⟨h0, hi2⟩, ite_eq_right (by omega : ¬ (0 ≤ i.val ∧ i.val < a)), sub_zero]
    · have hnot : ¬ (a ≤ i.val ∧ i.val < b) := by omega
      rw [ite_eq_right hnot, ite_eq_right (by omega : ¬ (0 ≤ i.val ∧ i.val < b)), ite_eq_right (by omega : ¬ (0 ≤ i.val ∧ i.val < a)), sub_self]

/-- Every cycle arc `{((foataInv w) ^ r) x | r < m}` (`m ≤ blockEnd - blockStart`) splits into
    at most two contiguous intervals of `w`. -/
lemma foata_arc_sum_eq_two_intervals {k : ℕ} (w : Equiv.Perm (Fin k)) (x : Fin k) (m : ℕ)
    (hm : m ≤ blockEnd w (w.symm x) - (blockStart w (w.symm x)).val) :
    ∃ (a₁ b₁ a₂ b₂ : ℕ), a₁ ≤ b₁ ∧ b₁ ≤ k ∧ a₂ ≤ b₂ ∧ b₂ ≤ k ∧
      ∀ f : Fin k → ℝ,
        ∑ r ∈ Finset.range m, f (((foataInv w) ^ r) x) =
          intervalSum w f a₁ b₁ + intervalSum w f a₂ b₂ := by
  set p := w.symm x
  set a := (blockStart w p).val
  set b := blockEnd w p
  have hm' : m ≤ b - a := hm
  have hpa : a ≤ p.val := blockStart_le w p
  have hpb : p.val < b := blockEnd_gt w p
  have hbk : b ≤ k := blockEnd_le_k w p
  have hpow : ∀ r : ℕ, ((foataInv w ^ r) x) = w ((foataShift w ^ r) p) := fun r => by
    unfold foataInv; rw [conj_pow]; simp [p]
  set m₁ := min m (b - p.val)
  set m₂ := m - m₁
  have hm1_le_m : m₁ ≤ m := min_le_left _ _
  have hm1_le_bp : m₁ ≤ b - p.val := min_le_right _ _
  have hm1_or : m₁ = m ∨ m₁ = b - p.val := min_choice m (b - p.val)
  have hm2_le : m₂ ≤ p.val - a := by
    rcases hm1_or with h | h <;> dsimp only [m₂] <;> omega
  refine ⟨p.val, p.val + m₁, a, a + m₂, by omega, by omega, by omega, by omega, fun f => ?_⟩
  have hsplit_r : ∑ r ∈ Finset.range m, f (((foataInv w) ^ r) x) =
      (∑ r ∈ Finset.range m₁, f (w ((foataShift w ^ r) p))) +
      (∑ r ∈ Finset.range m₂, f (w ((foataShift w ^ (m₁ + r)) p))) := by
    simp_rw [hpow]
    have hm_eq : m = m₁ + m₂ := by dsimp only [m₂]; omega
    conv_lhs => rw [hm_eq, Finset.sum_range_add]
  rw [hsplit_r]
  congr 1
  · -- First part: `r < m₁` maps bijectively onto `i ∈ [p.val, p.val + m₁)`:
    unfold intervalSum
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun r hr => (⟨p.val + r, by have := Finset.mem_range.mp hr; omega⟩ : Fin k))
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hr; omega⟩)
      (fun r₁ _ r₂ _ h => by have := congrArg Fin.val h; simp at this; omega)
      (fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨_, hi1, hi2⟩
        exact ⟨i.val - p.val, Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩)
      (fun r hr => by
        have hr1 := Finset.mem_range.mp hr
        congr 1; congr 1; apply Fin.ext
        rw [foataShift_iter_eq w p r]
        change a + (p.val - a + r) % (b - a) = p.val + r
        rw [Nat.mod_eq_of_lt (by omega)]; omega))
  · -- Second part: `r < m₂` maps bijectively onto `i ∈ [a, a + m₂)`:
    unfold intervalSum
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun r hr => (⟨a + r, by have := Finset.mem_range.mp hr; dsimp only [m₂] at this; omega⟩ : Fin k))
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hr; dsimp only [m₂] at this; omega⟩)
      (fun r₁ _ r₂ _ h => by have := congrArg Fin.val h; simp at this; omega)
      (fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨_, hi1, hi2⟩
        exact ⟨i.val - a, Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩)
      (fun r hr => by
        have hr2 := Finset.mem_range.mp hr
        have hm2_pos : 0 < m₂ := Nat.lt_of_le_of_lt (Nat.zero_le r) hr2
        have hm1_eq : m₁ = b - p.val := by dsimp only [m₁, m₂] at hm2_pos ⊢; omega
        congr 1; congr 1; apply Fin.ext
        rw [foataShift_iter_eq w p (m₁ + r)]
        change a + (p.val - a + (m₁ + r)) % (b - a) = a + r
        have hsum_eq : p.val - a + (m₁ + r) = (b - a) + r := by omega
        rw [hsum_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]))

lemma foata_lenK_eq {k : ℕ} (w : Equiv.Perm (Fin k)) (x : Fin k) :
    lenK k (foataInv w) x = blockEnd w (w.symm x) - (blockStart w (w.symm x)).val := by
  set p := w.symm x
  set a := (blockStart w p).val
  set b := blockEnd w p
  set L := b - a
  have hpa : a ≤ p.val := blockStart_le w p
  have hpb : p.val < b := blockEnd_gt w p
  have hL_pos : 0 < L := by omega
  have hiter : ∀ r : ℕ, Nat.iterate (foataInv w : Fin k → Fin k) r x = w ((foataShift w ^ r) p) := fun r => by
    rw [← Equiv.Perm.coe_pow]; unfold foataInv; rw [conj_pow]; simp [p]
  refine lenK_eq_of_period hL_pos ?_ ?_
  · rw [hiter L]
    have hfp : (foataShift w ^ L) p = p := by
      apply Fin.ext; rw [foataShift_iter_eq w p L]
      change a + (p.val - a + L) % L = p.val
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hfp]; simp [p]
  · intro j hj0 hjL heq
    rw [hiter j] at heq
    have hfp : (foataShift w ^ j) p = p := w.injective (by simpa [p] using heq)
    have hv := congrArg Fin.val hfp
    rw [foataShift_iter_eq w p j] at hv
    change a + (p.val - a + j) % L = p.val at hv
    have hmod : (p.val - a + j) % L = p.val - a := by omega
    have h1 : (p.val - a + j) % L =
        if p.val - a + j < L then p.val - a + j else p.val - a + j - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hmod; split_ifs at hmod <;> omega

end CleanArcDecomposition

section DyadicMenshov1D

/-- Dyadic block `[j * 2^s, (j + 1) * 2^s)` intersected with `Fin k`. -/
def dyadicFinset (k s j : ℕ) : Finset (Fin k) :=
  (Finset.univ : Finset (Fin k)).filter (fun i => j * 2 ^ s ≤ i.val ∧ i.val < (j + 1) * 2 ^ s)

/-- Dyadic decomposition of any initial segment `[0, b)` (`b < 2^m`) into at most `m` disjoint dyadic blocks. -/
lemma prefix_dyadic_decomp (m : ℕ) :
    ∀ (b : ℕ), b < 2 ^ m →
      ∃ (used : Fin m → Bool) (idx : Fin m → ℕ),
        (∀ s : Fin m, idx s < 2 ^ (m - s.val)) ∧
        (∀ i : ℕ, (i < b ↔ ∃ s : Fin m, used s = true ∧
          idx s * 2 ^ s.val ≤ i ∧ i < (idx s + 1) * 2 ^ s.val)) ∧
        (∀ (i : ℕ) (s₁ s₂ : Fin m), used s₁ = true → used s₂ = true →
          idx s₁ * 2 ^ s₁.val ≤ i → i < (idx s₁ + 1) * 2 ^ s₁.val →
          idx s₂ * 2 ^ s₂.val ≤ i → i < (idx s₂ + 1) * 2 ^ s₂.val → s₁ = s₂) := by
  induction m with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    exact ⟨fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun i => by simp, fun _ s => s.elim0⟩
  | succ m ih =>
    intro b hb
    by_cases hlt : b < 2 ^ m
    · obtain ⟨used, idx, hidx, hiff, hdisj⟩ := ih b hlt
      let used' : Fin (m + 1) → Bool := fun s => if h : s.val < m then used ⟨s.val, h⟩ else false
      let idx' : Fin (m + 1) → ℕ := fun s => if h : s.val < m then idx ⟨s.val, h⟩ else 0
      refine ⟨used', idx', fun s => ?_, fun i => ?_, fun i s₁ s₂ hu1 hu2 ha1 hb1 ha2 hb2 => ?_⟩
      · dsimp only [idx']
        split_ifs with hs
        · have h1 := hidx ⟨s.val, hs⟩
          dsimp only at h1
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        · positivity
      · rw [hiff i]
        constructor
        · rintro ⟨s, hs1, hs2, hs3⟩
          refine ⟨⟨s.val, by omega⟩, ?_, ?_, ?_⟩ <;> simp [used', idx', s.isLt, hs1, hs2, hs3]
        · rintro ⟨s, hs1, hs2, hs3⟩
          have hsm : s.val < m := by
            by_contra hge; simp [used', hge] at hs1
          dsimp only [used', idx'] at hs1 hs2 hs3; rw [dite_eq_left hsm] at hs1 hs2 hs3
          exact ⟨⟨s.val, hsm⟩, hs1, hs2, hs3⟩
      · have hs1 : s₁.val < m := by by_contra hge; simp [used', hge] at hu1
        have hs2 : s₂.val < m := by by_contra hge; simp [used', hge] at hu2
        dsimp only [used', idx'] at hu1 ha1 hb1 hu2 ha2 hb2
        rw [dite_eq_left hs1] at hu1 ha1 hb1; rw [dite_eq_left hs2] at hu2 ha2 hb2
        have h := hdisj i ⟨s₁.val, hs1⟩ ⟨s₂.val, hs2⟩ hu1 hu2 ha1 hb1 ha2 hb2
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · have hge : 2 ^ m ≤ b := not_lt.mp hlt
      have hsub : b - 2 ^ m < 2 ^ m := by rw [pow_succ] at hb; omega
      obtain ⟨used, idx, hidx, hiff, hdisj⟩ := ih (b - 2 ^ m) hsub
      let used' : Fin (m + 1) → Bool := fun s => if h : s.val < m then used ⟨s.val, h⟩ else true
      let idx' : Fin (m + 1) → ℕ := fun s => if h : s.val < m then 2 ^ (m - s.val) + idx ⟨s.val, h⟩ else 0
      have hshift : ∀ (s : Fin m), (2 ^ (m - s.val) + idx s) * 2 ^ s.val = 2 ^ m + idx s * 2 ^ s.val := fun s => by
        rw [add_mul, ← pow_add, show m - s.val + s.val = m by omega]
      have hshift1 : ∀ (s : Fin m), (2 ^ (m - s.val) + idx s + 1) * 2 ^ s.val = 2 ^ m + (idx s + 1) * 2 ^ s.val := fun s => by
        rw [add_assoc, add_mul, ← pow_add, show m - s.val + s.val = m by omega]
      refine ⟨used', idx', fun s => ?_, fun i => ?_, fun i s₁ s₂ hu1 hu2 ha1 hb1 ha2 hb2 => ?_⟩
      · dsimp only [idx']
        split_ifs with hs
        · have h1 := hidx ⟨s.val, hs⟩
          dsimp only at h1
          have hpow : 2 ^ (m + 1 - s.val) = 2 ^ (m - s.val) + 2 ^ (m - s.val) := by
            rw [show m + 1 - s.val = (m - s.val) + 1 by omega, pow_succ]; omega
          omega
        · positivity
      · constructor
        · intro hib
          by_cases hi : i < 2 ^ m
          · refine ⟨⟨m, Nat.lt_succ_self m⟩, by simp [used'], by simp [idx'], by simp [idx', hi]⟩
          · have him : 2 ^ m ≤ i := not_lt.mp hi
            obtain ⟨s, hs1, hs2, hs3⟩ := (hiff (i - 2 ^ m)).mp (by omega)
            refine ⟨⟨s.val, by omega⟩, by simp [used', s.isLt, hs1], ?_, ?_⟩
            · have h := hshift s; dsimp only [idx']; rw [dite_eq_left s.isLt]; simp only [Fin.eta]; omega
            · have h := hshift1 s; dsimp only [idx']; rw [dite_eq_left s.isLt]; simp only [Fin.eta]; omega
        · rintro ⟨s, hs1, hs2, hs3⟩
          by_cases hsm : s.val < m
          · dsimp only [used', idx'] at hs1 hs2 hs3; rw [dite_eq_left hsm] at hs1 hs2 hs3
            rw [hshift ⟨s.val, hsm⟩] at hs2
            rw [hshift1 ⟨s.val, hsm⟩] at hs3
            have := (hiff (i - 2 ^ m)).mpr ⟨⟨s.val, hsm⟩, hs1, by omega, by omega⟩
            omega
          · have hseq : s.val = m := by have := s.isLt; omega
            simp only [idx', dite_eq_right hsm, hseq, zero_add, one_mul] at hs3
            omega
      · by_cases hs1 : s₁.val < m <;> by_cases hs2 : s₂.val < m
        · dsimp only [used', idx'] at hu1 ha1 hb1 hu2 ha2 hb2
          rw [dite_eq_left hs1] at hu1 ha1 hb1; rw [dite_eq_left hs2] at hu2 ha2 hb2
          rw [hshift ⟨s₁.val, hs1⟩] at ha1; rw [hshift1 ⟨s₁.val, hs1⟩] at hb1
          rw [hshift ⟨s₂.val, hs2⟩] at ha2; rw [hshift1 ⟨s₂.val, hs2⟩] at hb2
          have h := hdisj (i - 2 ^ m) ⟨s₁.val, hs1⟩ ⟨s₂.val, hs2⟩ hu1 hu2 (by omega) (by omega) (by omega) (by omega)
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
        · dsimp only [idx'] at ha1 hb2; rw [dite_eq_left hs1, hshift ⟨s₁.val, hs1⟩] at ha1
          have hs2eq : s₂.val = m := by have := s₂.isLt; omega
          rw [dite_eq_right hs2, hs2eq, zero_add, one_mul] at hb2; omega
        · dsimp only [idx'] at ha2 hb1; rw [dite_eq_left hs2, hshift ⟨s₂.val, hs2⟩] at ha2
          have hs1eq : s₁.val = m := by have := s₁.isLt; omega
          rw [dite_eq_right hs1, hs1eq, zero_add, one_mul] at hb1; omega
        · have hs1eq : s₁.val = m := by have := s₁.isLt; omega
          have hs2eq : s₂.val = m := by have := s₂.isLt; omega
          exact Fin.ext (by omega)

/-- Pointwise 1D dyadic bound on initial-segment sums of any function `g : Fin k → ℝ`. -/
lemma prefix_sum_sq_le_dyadic {k m : ℕ} (hk : k < 2 ^ m) (g : Fin k → ℝ) (b : ℕ) (hb : b ≤ k) :
    (∑ i : Fin k, if i.val < b then g i else 0) ^ 2 ≤
      (m : ℝ) * ∑ s : Fin m, ∑ j ∈ Finset.range (2 ^ (m - s.val)),
        (∑ i ∈ dyadicFinset k s.val j, g i) ^ 2 := by
  obtain ⟨used, idx, hidx, hiff, hdisj⟩ := prefix_dyadic_decomp m b (lt_of_le_of_lt hb hk)
  have hpart : (∑ i : Fin k, if i.val < b then g i else 0) =
      ∑ s : Fin m, if used s = true then ∑ i ∈ dyadicFinset k s.val (idx s), g i else 0 := by
    have hrhs : ∑ s : Fin m, (if used s = true then ∑ i ∈ dyadicFinset k s.val (idx s), g i else 0) =
        ∑ i : Fin k, ∑ s : Fin m,
          if used s = true ∧ idx s * 2 ^ s.val ≤ i.val ∧ i.val < (idx s + 1) * 2 ^ s.val then g i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hu : used s = true
      · simp only [hu, ↓reduceIte, true_and, dyadicFinset, Finset.sum_filter]
      · simp [hu]
    rw [hrhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hib : i.val < b
    · rw [ite_eq_left hib]
      obtain ⟨s0, hs0, ha0, hb0⟩ := (hiff i.val).mp hib
      rw [Finset.sum_eq_single s0]
      · simp [hs0, ha0, hb0]
      · intro s _ hne
        by_cases hc : used s = true ∧ idx s * 2 ^ s.val ≤ i.val ∧ i.val < (idx s + 1) * 2 ^ s.val
        · exact absurd (hdisj i.val s s0 hc.1 hs0 hc.2.1 hc.2.2 ha0 hb0) hne
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ s0) h
    · rw [ite_eq_right hib]
      symm; refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hc : used s = true ∧ idx s * 2 ^ s.val ≤ i.val ∧ i.val < (idx s + 1) * 2 ^ s.val
      · exact absurd ((hiff i.val).mpr ⟨s, hc.1, hc.2.1, hc.2.2⟩) hib
      · simp [hc]
  rw [hpart]
  have hcs : (∑ s : Fin m, if used s = true then ∑ i ∈ dyadicFinset k s.val (idx s), g i else 0) ^ 2 ≤
      (m : ℝ) * ∑ s : Fin m, (if used s = true then ∑ i ∈ dyadicFinset k s.val (idx s), g i else 0) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun s => if used s = true then ∑ i ∈ dyadicFinset k s.val (idx s), g i else 0)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (Nat.cast_nonneg m))
  by_cases hu : used s = true
  · rw [ite_eq_left hu]
    exact Finset.single_le_sum (f := fun j => (∑ i ∈ dyadicFinset k s.val j, g i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (hidx s))
  · rw [ite_eq_right hu, zero_pow (by norm_num : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Pointwise 2D dyadic bound on rectangular initial-segment sums of `g : Fin k → Fin k → ℝ`. -/
lemma prefix_sum2d_sq_le_dyadic {k m : ℕ} (hk : k < 2 ^ m) (g : Fin k → Fin k → ℝ)
    (b₁ b₂ : ℕ) (hb₁ : b₁ ≤ k) (hb₂ : b₂ ≤ k) :
    (∑ i₁ : Fin k, ∑ i₂ : Fin k, if i₁.val < b₁ ∧ i₂.val < b₂ then g i₁ i₂ else 0) ^ 2 ≤
      (m : ℝ) ^ 2 * ∑ s₁ : Fin m, ∑ s₂ : Fin m,
        ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
          (∑ i₁ ∈ dyadicFinset k s₁.val j₁, ∑ i₂ ∈ dyadicFinset k s₂.val j₂, g i₁ i₂) ^ 2 := by
  obtain ⟨u₁, idx₁, hidx₁, hiff₁, hdisj₁⟩ := prefix_dyadic_decomp m b₁ (lt_of_le_of_lt hb₁ hk)
  obtain ⟨u₂, idx₂, hidx₂, hiff₂, hdisj₂⟩ := prefix_dyadic_decomp m b₂ (lt_of_le_of_lt hb₂ hk)
  have hpart : (∑ i₁ : Fin k, ∑ i₂ : Fin k, if i₁.val < b₁ ∧ i₂.val < b₂ then g i₁ i₂ else 0) =
      ∑ p : Fin m × Fin m,
        if u₁ p.1 = true ∧ u₂ p.2 = true then
          ∑ i₁ ∈ dyadicFinset k p.1.val (idx₁ p.1), ∑ i₂ ∈ dyadicFinset k p.2.val (idx₂ p.2), g i₁ i₂
        else 0 := by
    have h1d : ∀ (h : Fin k → ℝ) (b : ℕ) (u : Fin m → Bool) (idx : Fin m → ℕ),
        (∀ i : ℕ, i < b ↔ ∃ s : Fin m, u s = true ∧ idx s * 2 ^ s.val ≤ i ∧ i < (idx s + 1) * 2 ^ s.val) →
        (∀ (i : ℕ) (s₁ s₂ : Fin m), u s₁ = true → u s₂ = true →
          idx s₁ * 2 ^ s₁.val ≤ i → i < (idx s₁ + 1) * 2 ^ s₁.val →
          idx s₂ * 2 ^ s₂.val ≤ i → i < (idx s₂ + 1) * 2 ^ s₂.val → s₁ = s₂) →
        (∑ i : Fin k, if i.val < b then h i else 0) =
        ∑ s : Fin m, if u s = true then ∑ i ∈ dyadicFinset k s.val (idx s), h i else 0 := by
      intro h b u idx hiff hdisj
      have hrhs : ∑ s : Fin m, (if u s = true then ∑ i ∈ dyadicFinset k s.val (idx s), h i else 0) =
          ∑ i : Fin k, ∑ s : Fin m,
            if u s = true ∧ idx s * 2 ^ s.val ≤ i.val ∧ i.val < (idx s + 1) * 2 ^ s.val then h i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hu : u s = true
        · simp only [hu, ↓reduceIte, true_and, dyadicFinset, Finset.sum_filter]
        · simp [hu]
      rw [hrhs]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hib : i.val < b
      · rw [ite_eq_left hib]
        obtain ⟨s0, hs0, ha0, hb0⟩ := (hiff i.val).mp hib
        rw [Finset.sum_eq_single s0]
        · simp [hs0, ha0, hb0]
        · intro s _ hne
          by_cases hc : u s = true ∧ idx s * 2 ^ s.val ≤ i.val ∧ i.val < (idx s + 1) * 2 ^ s.val
          · exact absurd (hdisj i.val s s0 hc.1 hs0 hc.2.1 hc.2.2 ha0 hb0) hne
          · simp [hc]
        · intro h'; exact absurd (Finset.mem_univ s0) h'
      · rw [ite_eq_right hib]
        symm; refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hc : u s = true ∧ idx s * 2 ^ s.val ≤ i.val ∧ i.val < (idx s + 1) * 2 ^ s.val
        · exact absurd ((hiff i.val).mpr ⟨s, hc.1, hc.2.1, hc.2.2⟩) hib
        · simp [hc]
    have hlhs : (∑ i₁ : Fin k, ∑ i₂ : Fin k, if i₁.val < b₁ ∧ i₂.val < b₂ then g i₁ i₂ else 0) =
        ∑ i₁ : Fin k, if i₁.val < b₁ then (∑ i₂ : Fin k, if i₂.val < b₂ then g i₁ i₂ else 0) else 0 := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      by_cases h1 : i₁.val < b₁
      · simp [h1]
      · simp [h1]
    rw [hlhs, h1d _ b₁ u₁ idx₁ hiff₁ hdisj₁]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    by_cases hu1 : u₁ s₁ = true
    · simp only [hu1, ↓reduceIte, true_and]
      simp_rw [h1d _ b₂ u₂ idx₂ hiff₂ hdisj₂]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      by_cases hu2 : u₂ s₂ = true <;> simp [hu2]
    · simp [hu1]
  rw [hpart]
  let B : Fin m → Fin m → ℝ := fun s₁ s₂ =>
    if u₁ s₁ = true ∧ u₂ s₂ = true then
      ∑ i₁ ∈ dyadicFinset k s₁.val (idx₁ s₁), ∑ i₂ ∈ dyadicFinset k s₂.val (idx₂ s₂), g i₁ i₂ else 0
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m × Fin m))) (f := fun p => B p.1 p.2)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at hcs
  have hcs' : (∑ p : Fin m × Fin m, B p.1 p.2) ^ 2 ≤ (m : ℝ) ^ 2 * ∑ s₁ : Fin m, ∑ s₂ : Fin m, (B s₁ s₂) ^ 2 := by
    simpa only [Fintype.sum_prod_type] using hcs
  refine hcs'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => ?_) (sq_nonneg _))
  dsimp only [B]
  by_cases hu : u₁ s₁ = true ∧ u₂ s₂ = true
  · rw [ite_eq_left hu]
    have h1 : (∑ i₁ ∈ dyadicFinset k s₁.val (idx₁ s₁), ∑ i₂ ∈ dyadicFinset k s₂.val (idx₂ s₂), g i₁ i₂) ^ 2 ≤
        ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
          (∑ i₁ ∈ dyadicFinset k s₁.val (idx₁ s₁), ∑ i₂ ∈ dyadicFinset k s₂.val j₂, g i₁ i₂) ^ 2 :=
      Finset.single_le_sum (f := fun j₂ => (∑ i₁ ∈ dyadicFinset k s₁.val (idx₁ s₁), ∑ i₂ ∈ dyadicFinset k s₂.val j₂, g i₁ i₂) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (hidx₂ s₂))
    have h2 : (∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
          (∑ i₁ ∈ dyadicFinset k s₁.val (idx₁ s₁), ∑ i₂ ∈ dyadicFinset k s₂.val j₂, g i₁ i₂) ^ 2) ≤
        ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
          (∑ i₁ ∈ dyadicFinset k s₁.val j₁, ∑ i₂ ∈ dyadicFinset k s₂.val j₂, g i₁ i₂) ^ 2 :=
      Finset.single_le_sum (f := fun j₁ => ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
          (∑ i₁ ∈ dyadicFinset k s₁.val j₁, ∑ i₂ ∈ dyadicFinset k s₂.val j₂, g i₁ i₂) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (hidx₁ s₁))
    exact h1.trans h2
  · rw [ite_eq_right hu, zero_pow (by norm_num : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_card_dyadicFinset {k m : ℕ} (hk : k < 2 ^ m) (s : Fin m) :
    ∑ j ∈ Finset.range (2 ^ (m - s.val)), (dyadicFinset k s.val j).card = k := by
  have hpart : (Finset.univ : Finset (Fin k)) =
      (Finset.range (2 ^ (m - s.val))).biUnion (fun j => dyadicFinset k s.val j) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, dyadicFinset, Finset.mem_filter,
      true_and, true_iff]
    refine ⟨i.val / 2 ^ s.val, ?_, Nat.div_mul_le_self i.val _, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show m - s.val + s.val = m by omega]
      exact lt_trans i.isLt hk
    · rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ (m - s.val)) : Set ℕ) (fun j => dyadicFinset k s.val j) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [dyadicFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hpos : 0 < 2 ^ s.val := by positivity
    have hd1 : i.val / 2 ^ s.val = j₁ := by
      have : j₁ ≤ i.val / 2 ^ s.val := (Nat.le_div_iff_mul_le hpos).mpr h1.1
      have : i.val / 2 ^ s.val < j₁ + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr h1.2
      omega
    have hd2 : i.val / 2 ^ s.val = j₂ := by
      have : j₂ ≤ i.val / 2 ^ s.val := (Nat.le_div_iff_mul_le hpos).mpr h2.1
      have : i.val / 2 ^ s.val < j₂ + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr h2.2
      omega
    exact hne (hd1.symm.trans hd2)
  have hc := congrArg Finset.card hpart
  have hbi : ((Finset.range (2 ^ (m - s.val))).biUnion fun j => dyadicFinset k s.val j).card = ∑ j ∈ Finset.range (2 ^ (m - s.val)), (dyadicFinset k s.val j).card := Finset.card_biUnion hdisj
  rw [Finset.card_univ, Fintype.card_fin, hbi] at hc
  exact hc.symm

end DyadicMenshov1D

section HypergeometricMoments

/-- Exact `unifK k` expectation for an injective tuple of coordinates `p : Fin m → Fin k`. -/
lemma unifK_inj_tuple {k m : ℕ} (p : Fin m → Fin k) (hp : Function.Injective p)
    (G : (Fin m → Fin k) → ℝ) :
    unifK k (fun w => G (fun j => w (p j))) =
      ((k.descFactorial m : ℝ))⁻¹ *
        ∑ q ∈ (Finset.univ : Finset (Fin m → Fin k)).filter Function.Injective, G q := by
  have hfiber : ∀ q : Fin m → Fin k, Function.Injective q →
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun w => (fun j => w (p j)) = q)).card =
        (k - m).factorial := by
    intro q hq
    -- First pick ONE permutation `w0` mapping `p j ↦ q j` (exists by finite-set complement bijection):
    have hex : ∃ w0 : Equiv.Perm (Fin k), ∀ j, w0 (p j) = q j := by
      let Sp := Finset.univ.image p
      let Sq := Finset.univ.image q
      have hcard : Sp.card = Sq.card := by
        rw [Finset.card_image_of_injective _ hp, Finset.card_image_of_injective _ hq]
      have hcompl : (Spᶜ : Finset (Fin k)).card = (Sqᶜ : Finset (Fin k)).card := by
        rw [Finset.card_compl, Finset.card_compl, hcard]
      obtain ⟨e_c⟩ := Fintype.card_eq.mp (show Fintype.card {x : Fin k // x ∈ Spᶜ} = Fintype.card {x : Fin k // x ∈ Sqᶜ} by rw [Fintype.card_coe, Fintype.card_coe]; exact hcompl)
      let e_in : {x : Fin k // x ∈ Sp} ≃ {y : Fin k // y ∈ Sq} :=
        { toFun := fun x => (⟨q (Classical.choose (Finset.mem_image.mp x.2)), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩ : {y : Fin k // y ∈ Sq})
          invFun := fun y => (⟨p (Classical.choose (Finset.mem_image.mp y.2)), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩ : {x : Fin k // x ∈ Sp})
          left_inv := fun x => by
            apply Subtype.ext
            set j := Classical.choose (Finset.mem_image.mp x.2)
            have hj : p j = x.1 := (Classical.choose_spec (Finset.mem_image.mp x.2)).2
            have hq_mem : q j ∈ Sq := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
            have hj2 : Classical.choose (Finset.mem_image.mp hq_mem) = j := hq (Classical.choose_spec (Finset.mem_image.mp hq_mem)).2
            change p _ = x.1; rw [hj2, hj]
          right_inv := fun y => by
            apply Subtype.ext
            set j := Classical.choose (Finset.mem_image.mp y.2)
            have hj : q j = y.1 := (Classical.choose_spec (Finset.mem_image.mp y.2)).2
            have hp_mem : p j ∈ Sp := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
            have hj2 : Classical.choose (Finset.mem_image.mp hp_mem) = j := hp (Classical.choose_spec (Finset.mem_image.mp hp_mem)).2
            change q _ = y.1; rw [hj2, hj] }
      let w0 : Equiv.Perm (Fin k) :=
        { toFun := fun x => if hx : x ∈ Sp then (e_in ⟨x, hx⟩).1 else (e_c ⟨x, Finset.mem_compl.mpr hx⟩).1
          invFun := fun y => if hy : y ∈ Sq then (e_in.symm ⟨y, hy⟩).1 else (e_c.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
          left_inv := fun x => by
            dsimp only
            by_cases hx : x ∈ Sp
            · rw [dite_eq_left hx, dite_eq_left (e_in ⟨x, hx⟩).2]
              exact congrArg Subtype.val (e_in.symm_apply_apply ⟨x, hx⟩)
            · rw [dite_eq_right hx]
              have hnot : (e_c ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ Sq :=
                Finset.mem_compl.mp (e_c ⟨x, Finset.mem_compl.mpr hx⟩).2
              rw [dite_eq_right hnot]
              exact congrArg Subtype.val (e_c.symm_apply_apply ⟨x, Finset.mem_compl.mpr hx⟩)
          right_inv := fun y => by
            dsimp only
            by_cases hy : y ∈ Sq
            · rw [dite_eq_left hy, dite_eq_left (e_in.symm ⟨y, hy⟩).2]
              exact congrArg Subtype.val (e_in.apply_symm_apply ⟨y, hy⟩)
            · rw [dite_eq_right hy]
              have hnot : (e_c.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ Sp :=
                Finset.mem_compl.mp (e_c.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
              rw [dite_eq_right hnot]
              exact congrArg Subtype.val (e_c.apply_symm_apply ⟨y, Finset.mem_compl.mpr hy⟩) }
      refine ⟨w0, fun j => ?_⟩
      have hmem : p j ∈ Sp := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      change (if hx : p j ∈ Sp then (e_in ⟨p j, hx⟩).1 else _) = q j
      rw [dite_eq_left hmem]
      change q (Classical.choose (Finset.mem_image.mp hmem)) = q j
      congr 1; exact hp (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    obtain ⟨w0, hw0⟩ := hex
    -- Biject the fiber with `Equiv.Perm {x : Fin k // x ∉ Sp}`:
    let Sp := Finset.univ.image p
    have hSp_card : Sp.card = m := by
      rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    have hcompl_card : Fintype.card {x : Fin k // x ∉ Sp} = k - m := by
      have : Fintype.card {x : Fin k // x ∉ Sp} = (Spᶜ : Finset (Fin k)).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
          fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [this, Finset.card_compl, Fintype.card_fin, hSp_card]
    let emb : Equiv.Perm {x : Fin k // x ∉ Sp} → Equiv.Perm (Fin k) := fun σ =>
      w0 * Equiv.Perm.ofSubtype σ
    have hemb_mem : ∀ σ, emb σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun w => (fun j => w (p j)) = q) := fun σ => by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, funext fun j => ?_⟩
      simp only [emb, Equiv.Perm.mul_apply]
      have hnot : ¬ (p j ∉ Sp) := not_not.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ hnot, hw0 j]
    have hemb_inj : Function.Injective emb := fun σ₁ σ₂ h => by
      have h1 := mul_left_cancel h
      ext ⟨x, hx⟩
      have h2 := congrArg (fun τ : Equiv.Perm (Fin k) => τ x) h1
      rw [Equiv.Perm.ofSubtype_apply_of_mem σ₁ hx, Equiv.Perm.ofSubtype_apply_of_mem σ₂ hx] at h2
      exact congrArg Fin.val h2
    have hemb_surj : ∀ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun w => (fun j => w (p j)) = q),
        ∃ σ, emb σ = w := by
      intro w hw
      have hwq : ∀ j, w (p j) = q j := congrFun (Finset.mem_filter.mp hw).2
      let τ : Equiv.Perm (Fin k) := w0⁻¹ * w
      have hfix : ∀ x ∈ Sp, τ x = x := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        simp [τ, hwq j, ← hw0 j]
      have hpres : ∀ x : Fin k, x ∉ Sp → τ x ∉ Sp := fun x hx hmem => by
        have h1 : τ (τ⁻¹ (τ x)) = τ x := by simp
        have h2 := hfix (τ x) hmem
        exact hx (τ.injective h2 ▸ hmem)
      have hpres_inv : ∀ x : Fin k, x ∉ Sp → τ⁻¹ x ∉ Sp := fun x hx hmem => by
        have h2 := hfix (τ⁻¹ x) hmem
        have h3 : τ (τ⁻¹ x) = x := τ.apply_symm_apply x
        rw [h3] at h2
        exact hx (h2.symm ▸ hmem)
      let σ : Equiv.Perm {x : Fin k // x ∉ Sp} :=
        { toFun := fun x => ⟨τ x.1, hpres x.1 x.2⟩
          invFun := fun x => ⟨τ⁻¹ x.1, hpres_inv x.1 x.2⟩
          left_inv := fun x => Subtype.ext (τ.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (τ.apply_symm_apply x.1) }
      refine ⟨σ, ?_⟩
      ext x
      simp only [emb, Equiv.Perm.mul_apply]
      by_cases hx : x ∈ Sp
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ (not_not.mpr hx)]
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [hw0 j, hwq j]
      · rw [Equiv.Perm.ofSubtype_apply_of_mem σ hx]
        simp [σ, τ]
    have hbij : ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun w => (fun j => w (p j)) = q)).card =
        Fintype.card (Equiv.Perm {x : Fin k // x ∉ Sp}) := by
      symm
      exact Finset.card_bij (fun σ _ => emb σ) (fun σ _ => hemb_mem σ)
        (fun _ _ _ _ h => hemb_inj h) (fun w hw => by obtain ⟨σ, rfl⟩ := hemb_surj w hw; exact ⟨σ, Finset.mem_univ σ, rfl⟩)
    rw [hbij, Fintype.card_perm, hcompl_card]
  have hmk : m ≤ k := by
    have := Fintype.card_le_of_injective p hp; simpa using this
  have hfac : k.descFactorial m * (k - m).factorial = k.factorial := by
    clear hfiber p hp G
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, mul_comm (k - m), mul_assoc,
        show k - (m + 1) = k - m - 1 by omega, Nat.mul_factorial_pred (by omega)]
      exact ih (by omega)
  have hsum : ∑ w : Equiv.Perm (Fin k), G (fun j => w (p j)) =
      ((k - m).factorial : ℝ) * ∑ q ∈ (Finset.univ : Finset (Fin m → Fin k)).filter Function.Injective, G q := by
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
      (t := (Finset.univ : Finset (Fin m → Fin k)).filter Function.Injective)
      (g := fun w => fun j => w (p j))
      (f := fun w => G (fun j => w (p j)))
      (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.injective.comp hp⟩)
    rw [← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hconst : ∀ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun w => (fun j => w (p j)) = q),
        G (fun j => w (p j)) = G q := fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber q (Finset.mem_filter.mp hq).2, nsmul_eq_mul]
  unfold unifK
  rw [hsum]
  have hne1 : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (k.descFactorial m : ℝ) ≠ 0 := by
    have : k.descFactorial m ≠ 0 := fun h => by rw [h, zero_mul] at hfac; exact Nat.factorial_ne_zero k hfac.symm
    exact Nat.cast_ne_zero.mpr this
  have hfacR : (k.factorial : ℝ) = (k.descFactorial m : ℝ) * ((k - m).factorial : ℝ) := by exact_mod_cast hfac.symm
  rw [hfacR]; field_simp [hne1, hne2]

lemma unifK_subset_sum_sq_le {k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin k))
    (δ : Fin k → ℝ) (hzero : ∑ x : Fin k, δ x = 0) :
    unifK k (fun w => (∑ r ∈ A, δ (w r)) ^ 2) ≤ ((A.card : ℝ) / (k : ℝ)) * ∑ x : Fin k, (δ x) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : ∀ w : Equiv.Perm (Fin k),
      (∑ r ∈ A, δ (w r)) ^ 2 =
      (∑ r ∈ A, (δ (w r)) ^ 2) + ∑ r ∈ A, ∑ s ∈ A.erase r, δ (w r) * δ (w s) := fun w => by
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ r ∈ A, δ (w r) * ∑ s ∈ A, δ (w s) =
        (δ (w r)) ^ 2 + ∑ s ∈ A.erase r, δ (w r) * δ (w s) := fun r hr => by
      rw [← Finset.add_sum_erase _ _ hr, mul_add, sq, Finset.mul_sum]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp_rw [hexp]
  rw [unifK_add, unifK_sum, unifK_sum]
  have hdiag : ∀ r ∈ A, unifK k (fun w => (δ (w r)) ^ 2) = (1 / (k : ℝ)) * ∑ x : Fin k, (δ x) ^ 2 := fun r _ => by
    have h1 := unifK_inj_tuple (m := 1) (fun _ => r) (fun a b _ => Subsingleton.elim a b) (fun q => (δ (q 0)) ^ 2)
    simp only [Nat.descFactorial_one] at h1
    have hfilt : (Finset.univ : Finset (Fin 1 → Fin k)).filter Function.Injective = Finset.univ := by
      ext q; simp [Function.Injective]
    rw [hfilt] at h1
    have hbij : ∑ q : Fin 1 → Fin k, (δ (q 0)) ^ 2 = ∑ x : Fin k, (δ x) ^ 2 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin k)) _ _ (fun _ => rfl)
    rw [h1, hbij, one_div]
  have hoff : ∀ r ∈ A, ∀ s ∈ A.erase r, unifK k (fun w => δ (w r) * δ (w s)) ≤ 0 := fun r _ s hs => by
    have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
    let p : Fin 2 → Fin k := fun j => if j = 0 then r else s
    have hp : Function.Injective p := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢
      · exact absurd hab hrs
      · exact absurd hab.symm hrs
    have h1 := unifK_inj_tuple p hp (fun q => δ (q 0) * δ (q 1))
    have hfn : (fun w : Equiv.Perm (Fin k) => δ (w r) * δ (w s)) = fun w => δ (w (p 0)) * δ (w (p 1)) := by
      funext w; simp [p]
    rw [hfn, h1]
    have hsum_pair : ∑ q ∈ (Finset.univ : Finset (Fin 2 → Fin k)).filter Function.Injective, δ (q 0) * δ (q 1) =
        -(∑ x : Fin k, (δ x) ^ 2) := by
      have hbij : ∑ q ∈ (Finset.univ : Finset (Fin 2 → Fin k)).filter Function.Injective, δ (q 0) * δ (q 1) =
          ∑ x : Fin k, ∑ y ∈ Finset.univ.erase x, δ x * δ y := by
        rw [← Finset.sum_sigma (Finset.univ : Finset (Fin k)) (fun x => Finset.univ.erase x) (fun xy => δ xy.1 * δ xy.2)]
        refine Finset.sum_bij (fun q _ => (⟨q 0, q 1⟩ : Σ x : Fin k, Fin k))
          (fun q hq => by
            have hinj := (Finset.mem_filter.mp hq).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => by
              have := hinj h; simp at this, Finset.mem_univ _⟩⟩)
          (fun q₁ _ q₂ _ h => by
            funext j; fin_cases j
            · exact congrArg Sigma.fst h
            · have := eq_of_heq (Sigma.mk.inj h).2; exact this)
          (fun xy hxy => by
            have hne : xy.2 ≠ xy.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hxy).2).1
            refine ⟨fun j => if j = 0 then xy.1 else xy.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
              · exact absurd hab.symm hne
              · exact absurd hab hne
            · ext <;> simp)
          (fun _ _ => rfl)
      rw [hbij]
      have hrow : ∀ x : Fin k, ∑ y ∈ Finset.univ.erase x, δ x * δ y = -(δ x) ^ 2 := fun x => by
        have h := Finset.add_sum_erase (s := Finset.univ) (f := fun y => δ x * δ y) (Finset.mem_univ x)
        have htot : ∑ y : Fin k, δ x * δ y = 0 := by rw [← Finset.mul_sum, hzero, mul_zero]
        rw [htot] at h; linarith [sq (δ x)]
      simp_rw [hrow, Finset.sum_neg_distrib]
    rw [hsum_pair]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hoff_sum : ∑ r ∈ A, unifK k (fun w => ∑ s ∈ A.erase r, δ (w r) * δ (w s)) ≤ 0 := by
    refine Finset.sum_nonpos fun r hr => ?_
    rw [unifK_sum]
    exact Finset.sum_nonpos fun s hs => hoff r hr s hs
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  have heq : (A.card : ℝ) * ((1 / (k : ℝ)) * ∑ x : Fin k, (δ x) ^ 2) =
      ((A.card : ℝ) / (k : ℝ)) * ∑ x : Fin k, (δ x) ^ 2 := by ring
  linarith

/-- Auxiliary sum identities for a doubly-centered hollow matrix `E`. -/
private lemma hollow_sum_identities {k : ℕ} (E : Fin k → Fin k → ℝ)
    (hdiag : ∀ i, E i i = 0) (hrow : ∀ i, ∑ j : Fin k, E i j = 0) (hcol : ∀ j, ∑ i : Fin k, E i j = 0) :
    let S := ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2
    (|∑ i : Fin k, ∑ j : Fin k, E i j * E j i| ≤ S) ∧
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (E i j) ^ 2 = S) ∧
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E i l = -S) ∧
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E j i * E l i = -S) ∧
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l i =
      -(∑ i : Fin k, ∑ j : Fin k, E i j * E j i)) := by
  intro S
  have hS_sym : |∑ i : Fin k, ∑ j : Fin k, E i j * E j i| ≤ S := by
    calc |∑ i : Fin k, ∑ j : Fin k, E i j * E j i|
        ≤ ∑ i : Fin k, ∑ j : Fin k, |E i j * E j i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, ((E i j) ^ 2 + (E j i) ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; nlinarith [sq_nonneg (|E i j| - |E j i|), sq_abs (E i j), sq_abs (E j i)]
      _ = S := by
          simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
          have htr : ∑ i : Fin k, ∑ j : Fin k, (E j i) ^ 2 = S := by rw [Finset.sum_comm]
          rw [htr]; ring
  have h2_same : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (E i j) ^ 2 = S := by
    dsimp only [S]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := Finset.add_sum_erase (s := Finset.univ) (f := fun j => (E i j) ^ 2) (Finset.mem_univ i)
    rw [hdiag i, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h; exact h
  have h3_rr : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E i l = -S := by
    have hinner : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E i l = -(E i j) ^ 2 := fun i j hj => by
      have h1 := Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun l => E i j * E i l) hj
      have h2 := Finset.add_sum_erase (s := Finset.univ) (f := fun l => E i j * E i l) (Finset.mem_univ i)
      have htot : ∑ l : Fin k, E i j * E i l = 0 := by rw [← Finset.mul_sum, hrow i, mul_zero]
      rw [htot, hdiag i, mul_zero, zero_add] at h2
      rw [h2] at h1; linarith [sq (E i j)]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hinner i)]
    simp_rw [Finset.sum_neg_distrib, h2_same]
  have h3_cc : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E j i * E l i = -S := by
    have hinner : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase j, E j i * E l i = -(E j i) ^ 2 := fun i j hj => by
      have h1 := Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun l => E j i * E l i) hj
      have h2 := Finset.add_sum_erase (s := Finset.univ) (f := fun l => E j i * E l i) (Finset.mem_univ i)
      have htot : ∑ l : Fin k, E j i * E l i = 0 := by rw [← Finset.mul_sum, hcol i, mul_zero]
      rw [htot, hdiag i, mul_zero, zero_add] at h2
      rw [h2] at h1; linarith [sq (E j i)]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hinner i)]
    simp_rw [Finset.sum_neg_distrib]
    have htr : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (E j i) ^ 2 = S := by
      have hfull : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, (E j i) ^ 2 = ∑ j : Fin k, (E j i) ^ 2 := fun i => by
        have h := Finset.add_sum_erase (s := Finset.univ) (f := fun j => (E j i) ^ 2) (Finset.mem_univ i)
        rw [hdiag i, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h; exact h
      simp_rw [hfull]; rw [Finset.sum_comm]
    rw [htr]
  have h3_rc : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l i =
      -(∑ i : Fin k, ∑ j : Fin k, E i j * E j i) := by
    have hinner : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l i = -(E i j * E j i) := fun i j hj => by
      have h1 := Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun l => E i j * E l i) hj
      have h2 := Finset.add_sum_erase (s := Finset.univ) (f := fun l => E i j * E l i) (Finset.mem_univ i)
      have htot : ∑ l : Fin k, E i j * E l i = 0 := by rw [← Finset.mul_sum, hcol i, mul_zero]
      rw [htot, hdiag i, mul_zero, zero_add] at h2
      rw [h2] at h1; linarith
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hinner i)]
    simp_rw [Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have h := Finset.add_sum_erase (s := Finset.univ) (f := fun j => E i j * E j i) (Finset.mem_univ i)
    rw [hdiag i, mul_zero, zero_add] at h; exact h
  exact ⟨hS_sym, h2_same, h3_rr, h3_cc, h3_rc⟩

private lemma sum_4dist_hollow_le {k : ℕ} (E : Fin k → Fin k → ℝ)
    (hdiag : ∀ i, E i i = 0) (hrow : ∀ i, ∑ j : Fin k, E i j = 0) (hcol : ∀ j, ∑ i : Fin k, E i j = 0) :
    |∑ q ∈ (Finset.univ : Finset (Fin 4 → Fin k)).filter Function.Injective,
      E (q 0) (q 1) * E (q 2) (q 3)| ≤ 4 * ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 := by
  let S : ℝ := ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hS_sym, _, _, h3_cc, h3_rc⟩ := hollow_sum_identities E hdiag hrow hcol
  have hbij : ∑ q ∈ (Finset.univ : Finset (Fin 4 → Fin k)).filter Function.Injective, E (q 0) (q 1) * E (q 2) (q 3) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase j,
          ∑ m ∈ ((Finset.univ.erase i).erase j).erase l, E i j * E l m := by
    let T := (Finset.univ : Finset (Fin k)).sigma fun i =>
      (Finset.univ.erase i).sigma fun j =>
        ((Finset.univ.erase i).erase j).sigma fun l =>
          ((Finset.univ.erase i).erase j).erase l
    have hT : ∑ x ∈ T, E x.1 x.2.1 * E x.2.2.1 x.2.2.2 =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ∑ l ∈ (Finset.univ.erase i).erase j,
            ∑ m ∈ ((Finset.univ.erase i).erase j).erase l, E i j * E l m := by
      simp only [T, Finset.sum_sigma]
    rw [← hT]
    refine Finset.sum_bij (fun q _ => ⟨q 0, q 1, q 2, q 3⟩)
      (fun q hq => by
        have hinj := (Finset.mem_filter.mp hq).2
        simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
        refine ⟨fun h : q 1 = q 0 => absurd (hinj h) (by decide),
          ⟨fun h : q 2 = q 1 => absurd (hinj h) (by decide), fun h : q 2 = q 0 => absurd (hinj h) (by decide)⟩,
          ⟨fun h : q 3 = q 2 => absurd (hinj h) (by decide),
           fun h : q 3 = q 1 => absurd (hinj h) (by decide),
           fun h : q 3 = q 0 => absurd (hinj h) (by decide)⟩⟩)
      (fun q₁ _ q₂ _ h => by
        funext a; fin_cases a
        · exact congrArg Sigma.fst h
        · exact congrArg (fun x => x.2.1) h
        · exact congrArg (fun x => x.2.2.1) h
        · exact congrArg (fun x => x.2.2.2) h)
      (fun x hx => by
        simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hx
        rcases hx with ⟨h10, ⟨h21, h20⟩, ⟨h32, h31, h30⟩⟩
        refine ⟨![x.1, x.2.1, x.2.2.1, x.2.2.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩, rfl⟩
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab h10 | exact absurd hab.symm h10
                | exact absurd hab h20 | exact absurd hab.symm h20
                | exact absurd hab h30 | exact absurd hab.symm h30
                | exact absurd hab h21 | exact absurd hab.symm h21
                | exact absurd hab h31 | exact absurd hab.symm h31
                | exact absurd hab h32 | exact absurd hab.symm h32)
      (fun _ _ => rfl)
  rw [hbij]
  have hinner : ∀ (i j : Fin k), j ∈ Finset.univ.erase i → ∀ (l : Fin k), l ∈ (Finset.univ.erase i).erase j →
      ∑ m ∈ ((Finset.univ.erase i).erase j).erase l, E i j * E l m =
        -(E i j * E l i) - (E i j * E l j) := fun i j hj l hl => by
    have ha := Finset.add_sum_erase (s := (Finset.univ.erase i).erase j) (f := fun m => E i j * E l m) hl
    have hb := Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun m => E i j * E l m) hj
    have hc := Finset.add_sum_erase (s := Finset.univ) (f := fun m => E i j * E l m) (Finset.mem_univ i)
    have htot : ∑ m : Fin k, E i j * E l m = 0 := by rw [← Finset.mul_sum, hrow l, mul_zero]
    rw [htot] at hc
    rw [hdiag l, mul_zero, zero_add] at ha
    linarith
  have heq1 : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ∑ l ∈ (Finset.univ.erase i).erase j,
        ∑ m ∈ ((Finset.univ.erase i).erase j).erase l, E i j * E l m =
      -(∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l i) -
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l j) := by
    simp_rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl (hinner i j hj)]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h3_cc' : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l j = -S := by
    have hswap : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l j =
        ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase i, E i j * E l j := by
      have h1 : ∀ f : Fin k → Fin k → ℝ, ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, f i j := fun f => by
        have hl : ∀ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ j : Fin k, if j ≠ i then f i j else 0 := fun i => by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
        have hr : ∀ j, ∑ i ∈ Finset.univ.erase j, f i j = ∑ i : Fin k, if i ≠ j then f i j else 0 := fun j => by
          rw [← Finset.sum_filter]; congr 1; ext i; simp
        simp_rw [hl, hr]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have he : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i := Finset.erase_right_comm
      rw [he]
    rw [hswap]; exact h3_cc
  rw [heq1, h3_rc, h3_cc']
  have hbound : |-( -(∑ i : Fin k, ∑ j : Fin k, E i j * E j i)) - (-S)| ≤ 2 * S := by
    rw [neg_neg, sub_neg_eq_add]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hS_nn]; linarith [hS_sym])
  linarith

private lemma unifK_quad_hollow_le {k : ℕ} (hk : 4 ≤ k) (E : Fin k → Fin k → ℝ)
    (hdiag : ∀ i, E i i = 0) (hrow : ∀ i, ∑ j : Fin k, E i j = 0) (hcol : ∀ j, ∑ i : Fin k, E i j = 0)
    (r₁ r₂ s₁ s₂ : Fin k) :
    let S := ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2
    |unifK k (fun w => E (w r₁) (w r₂) * E (w s₁) (w s₂))| ≤
      if r₁ = r₂ ∨ s₁ = s₂ then 0
      else if (r₁ = s₁ ∧ r₂ = s₂) ∨ (r₁ = s₂ ∧ r₂ = s₁) then 2 * S / (k : ℝ) ^ 2
      else if r₁ = s₁ ∨ r₂ = s₂ ∨ r₁ = s₂ ∨ r₂ = s₁ then 4 * S / (k : ℝ) ^ 3
      else 64 * S / (k : ℝ) ^ 4 := by
  intro S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hS_sym, h2_same, h3_rr, h3_cc, h3_rc⟩ := hollow_sum_identities E hdiag hrow hcol
  have h4_dist := sum_4dist_hollow_le E hdiag hrow hcol
  have hdesc2 : (k : ℝ) ^ 2 / 2 ≤ (k.descFactorial 2 : ℝ) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hdesc3 : (k : ℝ) ^ 3 / 4 ≤ (k.descFactorial 3 : ℝ) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; nlinarith
  have hdesc4 : (k : ℝ) ^ 4 / 16 ≤ (k.descFactorial 4 : ℝ) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ k),
      Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    have h12 : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith
    have h34 : (k : ℝ) ^ 2 / 4 ≤ (k : ℝ) * ((k : ℝ) - 3) := by nlinarith
    have hprod := mul_le_mul h12 h34 (by positivity) (by nlinarith)
    linarith
  by_cases hdeg : r₁ = r₂ ∨ s₁ = s₂
  · rw [ite_eq_left hdeg]
    have hz : (fun w : Equiv.Perm (Fin k) => E (w r₁) (w r₂) * E (w s₁) (w s₂)) = fun _ => 0 := by
      funext w; rcases hdeg with rfl | rfl <;> simp [hdiag]
    rw [hz, unifK_const, abs_zero]
  · rw [ite_eq_right hdeg]
    push Not at hdeg; obtain ⟨h12, h34⟩ := hdeg
    by_cases h2 : (r₁ = s₁ ∧ r₂ = s₂) ∨ (r₁ = s₂ ∧ r₂ = s₁)
    · rw [ite_eq_left h2]
      let p : Fin 2 → Fin k := ![r₁, r₂]
      have hp : Function.Injective p := fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢ <;> [exact absurd hab h12; exact absurd hab.symm h12]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := unifK_inj_tuple p hp (fun q => E (q 0) (q 1) * E (q 0) (q 1))
        have hfn : (fun w : Equiv.Perm (Fin k) => E (w r₁) (w r₂) * E (w r₁) (w r₂)) = fun w => E (w (p 0)) (w (p 1)) * E (w (p 0)) (w (p 1)) := by
          funext w; simp [p]
        rw [hfn, h1, abs_mul, abs_of_nonneg (by positivity)]
        have hsum : ∑ q ∈ (Finset.univ : Finset (Fin 2 → Fin k)).filter Function.Injective, E (q 0) (q 1) * E (q 0) (q 1) = S := by
          dsimp only [S]; rw [← h2_same, ← Finset.sum_sigma (Finset.univ : Finset (Fin k)) (fun x => Finset.univ.erase x) (fun xy => (E xy.1 xy.2) ^ 2)]
          refine Finset.sum_bij (fun q _ => (⟨q 0, q 1⟩ : Σ x : Fin k, Fin k))
            (fun q hq => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
              ⟨fun h => absurd ((Finset.mem_filter.mp hq).2 h) (by decide), Finset.mem_univ _⟩⟩)
            (fun q₁ _ q₂ _ h => by funext a; fin_cases a <;> [exact congrArg Sigma.fst h; exact eq_of_heq (Sigma.mk.inj h).2])
            (fun xy hxy => by
              have hne : xy.2 ≠ xy.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hxy).2).1
              refine ⟨![xy.1, xy.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩, rfl⟩
              fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> [exact absurd hab.symm hne; exact absurd hab hne])
            (fun _ _ => by simp [sq])
        rw [hsum, abs_of_nonneg hS_nn]
        calc ((k.descFactorial 2 : ℝ))⁻¹ * S ≤ ((k : ℝ) ^ 2 / 2)⁻¹ * S :=
              mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hdesc2) hS_nn
          _ = 2 * S / (k : ℝ) ^ 2 := by field_simp [hk_pos.ne']
      · have h1 := unifK_inj_tuple p hp (fun q => E (q 0) (q 1) * E (q 1) (q 0))
        have hfn : (fun w : Equiv.Perm (Fin k) => E (w r₁) (w r₂) * E (w r₂) (w r₁)) = fun w => E (w (p 0)) (w (p 1)) * E (w (p 1)) (w (p 0)) := by
          funext w; simp [p]
        rw [hfn, h1, abs_mul, abs_of_nonneg (by positivity)]
        have hsum : |∑ q ∈ (Finset.univ : Finset (Fin 2 → Fin k)).filter Function.Injective, E (q 0) (q 1) * E (q 1) (q 0)| ≤ S := by
          have heq : ∑ q ∈ (Finset.univ : Finset (Fin 2 → Fin k)).filter Function.Injective, E (q 0) (q 1) * E (q 1) (q 0) =
              ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, E i j * E j i := by
            rw [← Finset.sum_sigma (Finset.univ : Finset (Fin k)) (fun x => Finset.univ.erase x) (fun xy => E xy.1 xy.2 * E xy.2 xy.1)]
            refine Finset.sum_bij (fun q _ => (⟨q 0, q 1⟩ : Σ x : Fin k, Fin k))
              (fun q hq => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
                ⟨fun h => absurd ((Finset.mem_filter.mp hq).2 h) (by decide), Finset.mem_univ _⟩⟩)
              (fun q₁ _ q₂ _ h => by funext a; fin_cases a <;> [exact congrArg Sigma.fst h; exact eq_of_heq (Sigma.mk.inj h).2])
              (fun xy hxy => by
                have hne : xy.2 ≠ xy.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hxy).2).1
                refine ⟨![xy.1, xy.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩, rfl⟩
                fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> [exact absurd hab.symm hne; exact absurd hab hne])
              (fun _ _ => rfl)
          have h2_swap : |∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, E i j * E j i| ≤ S := by
            have hfull : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, E i j * E j i = ∑ i : Fin k, ∑ j : Fin k, E i j * E j i :=
              Finset.sum_congr rfl fun i _ => by
                have h := Finset.add_sum_erase (s := Finset.univ) (f := fun j => E i j * E j i) (Finset.mem_univ i)
                rw [hdiag i, mul_zero, zero_add] at h; exact h
            rw [hfull]; exact hS_sym
          rw [heq]; exact h2_swap
        calc ((k.descFactorial 2 : ℝ))⁻¹ * |∑ q ∈ _, _| ≤ ((k : ℝ) ^ 2 / 2)⁻¹ * S :=
              mul_le_mul (inv_anti₀ (by positivity) hdesc2) hsum (abs_nonneg _) (by positivity)
          _ = 2 * S / (k : ℝ) ^ 2 := by field_simp [hk_pos.ne']
    · rw [ite_eq_right h2]
      by_cases h3 : r₁ = s₁ ∨ r₂ = s₂ ∨ r₁ = s₂ ∨ r₂ = s₁
      · rw [ite_eq_left h3]
        have h3_any : ∀ (p : Fin 3 → Fin k), Function.Injective p →
            ∀ (G : (Fin 3 → Fin k) → ℝ),
              (|∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, G ![i, j, l]| ≤ S) →
              |unifK k (fun w => G (fun a => w (p a)))| ≤ 4 * S / (k : ℝ) ^ 3 := by
          intro p hp G hG
          rw [unifK_inj_tuple p hp G, abs_mul, abs_of_nonneg (by positivity)]
          have hbij3 : ∑ q ∈ (Finset.univ : Finset (Fin 3 → Fin k)).filter Function.Injective, G q =
              ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, G ![i, j, l] := by
            let T3 := (Finset.univ : Finset (Fin k)).sigma fun i =>
              (Finset.univ.erase i).sigma fun j => (Finset.univ.erase i).erase j
            have hT3 : ∑ x ∈ T3, G ![x.1, x.2.1, x.2.2] =
                ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, G ![i, j, l] := by
              simp only [T3, Finset.sum_sigma]
            rw [← hT3]
            refine Finset.sum_bij (fun q _ => ⟨q 0, q 1, q 2⟩)
              (fun q hq => by
                have hinj := (Finset.mem_filter.mp hq).2
                simp only [T3, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
                exact ⟨fun h : q 1 = q 0 => absurd (hinj h) (by decide),
                  fun h : q 2 = q 1 => absurd (hinj h) (by decide), fun h : q 2 = q 0 => absurd (hinj h) (by decide)⟩)
              (fun q₁ _ q₂ _ h => by
                funext a; fin_cases a
                · exact congrArg Sigma.fst h
                · exact congrArg (fun x => x.2.1) h
                · exact congrArg (fun x => x.2.2) h)
              (fun x hx => by
                simp only [T3, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hx
                rcases hx with ⟨h10, h21, h20⟩
                refine ⟨![x.1, x.2.1, x.2.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩, rfl⟩
                fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
                  first | exact absurd hab h10 | exact absurd hab.symm h10
                        | exact absurd hab h20 | exact absurd hab.symm h20
                        | exact absurd hab h21 | exact absurd hab.symm h21)
              (fun q _ => by congr 1; funext a; fin_cases a <;> rfl)
          rw [hbij3]
          calc ((k.descFactorial 3 : ℝ))⁻¹ * |∑ i, _| ≤ ((k : ℝ) ^ 3 / 4)⁻¹ * S :=
                mul_le_mul (inv_anti₀ (by positivity) hdesc3) hG (abs_nonneg _) (by positivity)
            _ = 4 * S / (k : ℝ) ^ 3 := by field_simp [hk_pos.ne']
        rcases h3 with rfl | rfl | rfl | rfl
        · have h24 : r₂ ≠ s₂ := fun he => h2 (Or.inl ⟨rfl, he⟩)
          have hp : Function.Injective ![r₁, r₂, s₂] := fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
              first | exact absurd hab h12 | exact absurd hab.symm h12
                    | exact absurd hab h34 | exact absurd hab.symm h34
                    | exact absurd hab h24 | exact absurd hab.symm h24
          have hG : |∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E i l| ≤ S := by
            rw [h3_rr, abs_neg, abs_of_nonneg hS_nn]
          simpa using h3_any ![r₁, r₂, s₂] hp (fun q => E (q 0) (q 1) * E (q 0) (q 2)) hG
        · have h13 : r₁ ≠ s₁ := fun he => h2 (Or.inl ⟨he, rfl⟩)
          have hp : Function.Injective ![r₂, r₁, s₁] := fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
              first | exact absurd hab h12 | exact absurd hab.symm h12
                    | exact absurd hab h34 | exact absurd hab.symm h34
                    | exact absurd hab h13 | exact absurd hab.symm h13
          have hG : |∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E j i * E l i| ≤ S := by
            rw [h3_cc, abs_neg, abs_of_nonneg hS_nn]
          simpa using h3_any ![r₂, r₁, s₁] hp (fun q => E (q 1) (q 0) * E (q 2) (q 0)) hG
        · have h23 : r₂ ≠ s₁ := fun he => h2 (Or.inr ⟨rfl, he⟩)
          have hp : Function.Injective ![r₁, r₂, s₁] := fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
              first | exact absurd hab h12 | exact absurd hab.symm h12
                    | exact absurd hab h34 | exact absurd hab.symm h34
                    | exact absurd hab h23 | exact absurd hab.symm h23
          have hG : |∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E i j * E l i| ≤ S := by
            rw [h3_rc, abs_neg]; exact hS_sym
          simpa using h3_any ![r₁, r₂, s₁] hp (fun q => E (q 0) (q 1) * E (q 2) (q 0)) hG
        · have h14 : r₁ ≠ s₂ := fun he => h2 (Or.inr ⟨he, rfl⟩)
          have hp : Function.Injective ![r₂, s₂, r₁] := fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
              first | exact absurd hab h12 | exact absurd hab.symm h12
                    | exact absurd hab h34 | exact absurd hab.symm h34
                    | exact absurd hab h14 | exact absurd hab.symm h14
          have hG : |∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, E l i * E i j| ≤ S := by
            have hcomm : ∀ i j l, E l i * E i j = E i j * E l i := fun _ _ _ => mul_comm _ _
            simp_rw [hcomm]; rw [h3_rc, abs_neg]; exact hS_sym
          simpa using h3_any ![r₂, s₂, r₁] hp (fun q => E (q 2) (q 0) * E (q 0) (q 1)) hG
      · rw [ite_eq_right h3]
        push Not at h3; obtain ⟨h13, h24, h14, h23⟩ := h3
        let p : Fin 4 → Fin k := ![r₁, r₂, s₁, s₂]
        have hp : Function.Injective p := fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢ <;>
            first | exact absurd hab h12 | exact absurd hab.symm h12
                  | exact absurd hab h13 | exact absurd hab.symm h13
                  | exact absurd hab h14 | exact absurd hab.symm h14
                  | exact absurd hab h23 | exact absurd hab.symm h23
                  | exact absurd hab h24 | exact absurd hab.symm h24
                  | exact absurd hab h34 | exact absurd hab.symm h34
        have h1 := unifK_inj_tuple p hp (fun q => E (q 0) (q 1) * E (q 2) (q 3))
        have hfn : (fun w : Equiv.Perm (Fin k) => E (w r₁) (w r₂) * E (w s₁) (w s₂)) =
            fun w => E (w (p 0)) (w (p 1)) * E (w (p 2)) (w (p 3)) := by funext w; simp [p]
        rw [hfn, h1, abs_mul, abs_of_nonneg (by positivity)]
        calc ((k.descFactorial 4 : ℝ))⁻¹ * |∑ q ∈ _, _| ≤ ((k : ℝ) ^ 4 / 16)⁻¹ * (4 * S) :=
              mul_le_mul (inv_anti₀ (by positivity) hdesc4) h4_dist (abs_nonneg _) (by positivity)
          _ = 64 * S / (k : ℝ) ^ 4 := by field_simp [hk_pos.ne']; ring

private lemma sum4_add_distrib {α : Type*} (A B : Finset α) (f g : α → α → α → α → ℝ) :
    ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, (f r₁ r₂ s₁ s₂ + g r₁ r₂ s₁ s₂) =
    (∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, f r₁ r₂ s₁ s₂) +
    (∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, g r₁ r₂ s₁ s₂) := by
  simp_rw [Finset.sum_add_distrib]

private lemma sum4_mul_const {α : Type*} (A B : Finset α) (f : α → α → α → α → ℝ) (c : ℝ) :
    ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, f r₁ r₂ s₁ s₂ * c =
    (∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, f r₁ r₂ s₁ s₂) * c := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.sum_mul]

private lemma ite_or_le_add (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∨ Q then (1 : ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma card_quad_pair_le {k : ℕ} (A B : Finset (Fin k)) :
    ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B,
      (if (r₁ = s₁ ∧ r₂ = s₂) ∨ (r₁ = s₂ ∧ r₂ = s₁) then (1 : ℝ) else 0) ≤
    2 * (A.card : ℝ) * (B.card : ℝ) := by
  have hpt : ∀ r₁ r₂ s₁ s₂ : Fin k,
      (if (r₁ = s₁ ∧ r₂ = s₂) ∨ (r₁ = s₂ ∧ r₂ = s₁) then (1 : ℝ) else 0) ≤
      (if r₁ = s₁ ∧ r₂ = s₂ then 1 else 0) + (if r₁ = s₂ ∧ r₂ = s₁ then 1 else 0) :=
    fun _ _ _ _ => ite_or_le_add _ _
  refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ =>
    Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => hpt r₁ r₂ s₁ s₂).trans ?_
  rw [sum4_add_distrib]
  have h1 : ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₁ = s₁ ∧ r₂ = s₂ then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) := by
    calc _ ≤ ∑ _r₁ ∈ A, ∑ _r₂ ∈ B, (1 : ℝ) := Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => by
          have : ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₁ = s₁ ∧ r₂ = s₂ then (1 : ℝ) else 0) ≤
              ∑ s₁ ∈ A, if r₁ = s₁ then (1 : ℝ) else 0 := Finset.sum_le_sum fun s₁ _ => by
            by_cases h : r₁ = s₁
            · simp only [h, true_and, ↓reduceIte, Finset.sum_ite_eq]; by_cases hb : r₂ ∈ B <;> simp [hb]
            · simp [h]
          exact this.trans (by rw [Finset.sum_ite_eq]; by_cases ha : r₁ ∈ A <;> simp [ha])
      _ = (A.card : ℝ) * (B.card : ℝ) := by simp
  have h2 : ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₁ = s₂ ∧ r₂ = s₁ then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) := by
    calc _ ≤ ∑ _r₁ ∈ A, ∑ _r₂ ∈ B, (1 : ℝ) := Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => by
          have : ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₁ = s₂ ∧ r₂ = s₁ then (1 : ℝ) else 0) ≤
              ∑ s₁ ∈ A, if r₂ = s₁ then (1 : ℝ) else 0 := Finset.sum_le_sum fun s₁ _ => by
            by_cases h : r₂ = s₁
            · simp only [h, and_true, ↓reduceIte, Finset.sum_ite_eq]; by_cases hb : r₁ ∈ B <;> simp [hb]
            · simp [h]
          exact this.trans (by rw [Finset.sum_ite_eq]; by_cases ha : r₂ ∈ A <;> simp [ha])
      _ = (A.card : ℝ) * (B.card : ℝ) := by simp
  linarith only [h1, h2]

private lemma card_quad_touch_le {k : ℕ} (A B : Finset (Fin k)) :
    ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B,
      (if r₁ = s₁ ∨ r₂ = s₂ ∨ r₁ = s₂ ∨ r₂ = s₁ then (1 : ℝ) else 0) ≤
    2 * (A.card : ℝ) * (B.card : ℝ) * ((A.card : ℝ) + (B.card : ℝ)) := by
  have hpt : ∀ r₁ r₂ s₁ s₂ : Fin k,
      (if r₁ = s₁ ∨ r₂ = s₂ ∨ r₁ = s₂ ∨ r₂ = s₁ then (1 : ℝ) else 0) ≤
      (if r₁ = s₁ then 1 else 0) + (if r₂ = s₂ then 1 else 0) +
      (if r₁ = s₂ then 1 else 0) + (if r₂ = s₁ then 1 else 0) := fun r₁ r₂ s₁ s₂ => by
    have h1 := ite_or_le_add (r₁ = s₁) (r₂ = s₂ ∨ r₁ = s₂ ∨ r₂ = s₁)
    have h2 := ite_or_le_add (r₂ = s₂) (r₁ = s₂ ∨ r₂ = s₁)
    have h3 := ite_or_le_add (r₁ = s₂) (r₂ = s₁)
    linarith only [h1, h2, h3]
  refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ =>
    Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => hpt r₁ r₂ s₁ s₂).trans ?_
  rw [sum4_add_distrib, sum4_add_distrib, sum4_add_distrib]
  have h1 : ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₁ = s₁ then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) * (B.card : ℝ) := by
    calc _ ≤ ∑ _r₁ ∈ A, ∑ _r₂ ∈ B, (B.card : ℝ) := Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq]
          by_cases ha : r₁ ∈ A <;> simp [ha]
      _ = (A.card : ℝ) * (B.card : ℝ) * (B.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₂ = s₂ then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by
    calc _ ≤ ∑ _r₁ ∈ A, ∑ _r₂ ∈ B, (A.card : ℝ) := Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => by
          simp_rw [Finset.sum_ite_eq]
          exact (Finset.sum_le_sum fun _ _ => (by by_cases hb : r₂ ∈ B <;> simp [hb] : (if r₂ ∈ B then (1 : ℝ) else 0) ≤ 1)).trans
            (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact le_rfl)
      _ = (A.card : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have h3 : ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₁ = s₂ then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by
    calc _ ≤ ∑ _r₁ ∈ A, ∑ _r₂ ∈ B, (A.card : ℝ) := Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => by
          simp_rw [Finset.sum_ite_eq]
          exact (Finset.sum_le_sum fun _ _ => (by by_cases hb : r₁ ∈ B <;> simp [hb] : (if r₁ ∈ B then (1 : ℝ) else 0) ≤ 1)).trans
            (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact le_rfl)
      _ = (A.card : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have h4 : ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, (if r₂ = s₁ then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) * (B.card : ℝ) := by
    calc _ ≤ ∑ _r₁ ∈ A, ∑ _r₂ ∈ B, (B.card : ℝ) := Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq]
          by_cases ha : r₂ ∈ A <;> simp [ha]
      _ = (A.card : ℝ) * (B.card : ℝ) * (B.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  linarith only [h1, h2, h3, h4]

/-- Exact bound on the 2D subset bilinear second moment for a doubly-centered hollow matrix `E`. -/
lemma unifK_subset_sum2d_sq_le {k : ℕ} (hk : 4 ≤ k) (A B : Finset (Fin k))
    (E : Fin k → Fin k → ℝ) (hdiag : ∀ i, E i i = 0)
    (hrow : ∀ i, ∑ j : Fin k, E i j = 0) (hcol : ∀ j, ∑ i : Fin k, E i j = 0) :
    unifK k (fun w => (∑ r₁ ∈ A, ∑ r₂ ∈ B, E (w r₁) (w r₂)) ^ 2) ≤
      128 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 := by
  let S : ℝ := ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_le : (A.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)
  have hB_le : (B.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin k)
  have hexp : ∀ w : Equiv.Perm (Fin k),
      (∑ r₁ ∈ A, ∑ r₂ ∈ B, E (w r₁) (w r₂)) ^ 2 =
      ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, E (w r₁) (w r₂) * E (w s₁) (w s₂) := fun w => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ => Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [unifK_sum]; simp_rw [unifK_sum]
  have hle_abs : ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B, unifK k (fun w => E (w r₁) (w r₂) * E (w s₁) (w s₂)) ≤
      ∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B,
        ((if (r₁ = s₁ ∧ r₂ = s₂) ∨ (r₁ = s₂ ∧ r₂ = s₁) then (1 : ℝ) else 0) * (2 * S / (k : ℝ) ^ 2) +
         (if r₁ = s₁ ∨ r₂ = s₂ ∨ r₁ = s₂ ∨ r₂ = s₁ then (1 : ℝ) else 0) * (4 * S / (k : ℝ) ^ 3) +
         64 * S / (k : ℝ) ^ 4) := by
    have hnn2 : 0 ≤ 2 * S / (k : ℝ) ^ 2 := by positivity
    have hnn3 : 0 ≤ 4 * S / (k : ℝ) ^ 3 := by positivity
    have hnn4 : 0 ≤ 64 * S / (k : ℝ) ^ 4 := by positivity
    refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ =>
      Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => ?_
    refine (le_abs_self _).trans ((unifK_quad_hollow_le hk E hdiag hrow hcol r₁ r₂ s₁ s₂).trans ?_)
    split_ifs <;> linarith only [hnn2, hnn3, hnn4]
  refine hle_abs.trans ?_
  rw [sum4_add_distrib, sum4_add_distrib, sum4_mul_const, sum4_mul_const]
  have hp1 : (∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B,
        if (r₁ = s₁ ∧ r₂ = s₂) ∨ (r₁ = s₂ ∧ r₂ = s₁) then (1 : ℝ) else 0) * (2 * S / (k : ℝ) ^ 2) ≤
      4 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by
    calc _ ≤ (2 * (A.card : ℝ) * (B.card : ℝ)) * (2 * S / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (card_quad_pair_le A B) (by positivity)
      _ = 4 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by ring
  have hp2 : (∑ r₁ ∈ A, ∑ r₂ ∈ B, ∑ s₁ ∈ A, ∑ s₂ ∈ B,
        if r₁ = s₁ ∨ r₂ = s₂ ∨ r₁ = s₂ ∨ r₂ = s₁ then (1 : ℝ) else 0) * (4 * S / (k : ℝ) ^ 3) ≤
      16 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by
    have hABk : ((A.card : ℝ) + (B.card : ℝ)) / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith
    calc _ ≤ (2 * (A.card : ℝ) * (B.card : ℝ) * ((A.card : ℝ) + (B.card : ℝ))) * (4 * S / (k : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (card_quad_touch_le A B) (by positivity)
      _ = 8 * (((A.card : ℝ) + (B.card : ℝ)) / (k : ℝ)) * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by
          have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp [hk0]; ring
      _ ≤ 8 * 2 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hABk (by norm_num)) (by positivity)) hS_nn
      _ = 16 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by ring
  have hp3 : ∑ _r₁ ∈ A, ∑ _r₂ ∈ B, ∑ _s₁ ∈ A, ∑ _s₂ ∈ B, (64 * S / (k : ℝ) ^ 4) ≤
      64 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hABk : (A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hk_pos)]; nlinarith
    calc (A.card : ℝ) * ((B.card : ℝ) * ((A.card : ℝ) * ((B.card : ℝ) * (64 * S / (k : ℝ) ^ 4))))
        = 64 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by
          have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp [hk0]
      _ ≤ 64 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * 1 * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hABk (by positivity)) hS_nn
      _ = 64 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S := by ring
  have hnn : 0 ≤ ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hS_nn
  change _ ≤ 128 * ((A.card : ℝ) * (B.card : ℝ) / (k : ℝ) ^ 2) * S
  linarith only [hp1, hp2, hp3, hnn]

end HypergeometricMoments

section MaximalArcTheorems

/-- 1D cycle-arc maximal `L²` inequality on `unifK k` (for `∑ δ = 0`, `k ≥ 2`). -/
theorem unifK_max_arc_1d_sq_le {k : ℕ} (hk : 2 ≤ k) (δ : Fin k → ℝ) (hzero : ∑ x : Fin k, δ x = 0) :
    let M1 (π : Equiv.Perm (Fin k)) : ℝ :=
      sSup {v : ℝ | ∃ (x : Fin k) (m : ℕ), m ≤ lenK k π x ∧ v = |∑ r ∈ Finset.range m, δ ((π ^ r) x)|}
    unifK k (fun π => (M1 π) ^ 2) ≤
      16 * ((Nat.clog 2 (k + 1) : ℝ) ^ 2) * ∑ x : Fin k, (δ x) ^ 2 := by
  intro M1
  let m := Nat.clog 2 (k + 1)
  have hkm : k < 2 ^ m := Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) (k + 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Change variable `π = foataInv w` using bijectivity of `foataInv`:
  have hbij : unifK k (fun π => (M1 π) ^ 2) = unifK k (fun w => (M1 (foataInv w)) ^ 2) := by
    unfold unifK; congr 1
    exact (Fintype.sum_bijective foataInv foataInv_bijective _ _ fun _ => rfl).symm
  rw [hbij]
  -- Pointwise bound: `(M1 (foataInv w))^2 ≤ 16 * m * ∑ s, ∑ j, (∑ i ∈ dyadicFinset, δ (w i))^2`:
  have hpt : ∀ w : Equiv.Perm (Fin k),
      (M1 (foataInv w)) ^ 2 ≤
        16 * (m : ℝ) * ∑ s : Fin m, ∑ j ∈ Finset.range (2 ^ (m - s.val)),
          (∑ i ∈ dyadicFinset k s.val j, δ (w i)) ^ 2 := by
    intro w
    let R : ℝ := Real.sqrt ((m : ℝ) * ∑ s : Fin m, ∑ j ∈ Finset.range (2 ^ (m - s.val)),
      (∑ i ∈ dyadicFinset k s.val j, δ (w i)) ^ 2)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hpref : ∀ b ≤ k, |intervalSum w δ 0 b| ≤ R := fun b hb => by
      have h1 : (intervalSum w δ 0 b) ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have heq : intervalSum w δ 0 b = ∑ i : Fin k, if i.val < b then δ (w i) else 0 := by
          unfold intervalSum; simp
        rw [heq]; exact prefix_sum_sq_le_dyadic hkm (fun i => δ (w i)) b hb
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hR_nn)
    have hM1_le : M1 (foataInv w) ≤ 4 * R := by
      refine Real.sSup_le ?_ (by positivity)
      rintro v ⟨x, r, hr, rfl⟩
      rw [foata_lenK_eq] at hr
      obtain ⟨a₁, b₁, a₂, b₂, hab₁, hb₁, hab₂, hb₂, hsum⟩ := foata_arc_sum_eq_two_intervals w x r hr
      rw [hsum δ, intervalSum_eq_prefix_sub w δ hab₁, intervalSum_eq_prefix_sub w δ hab₂]
      have h1 := hpref b₁ hb₁
      have h2 := hpref a₁ (le_trans hab₁ hb₁)
      have h3 := hpref b₂ hb₂
      have h4 := hpref a₂ (le_trans hab₂ hb₂)
      have htri1 := abs_add_le (intervalSum w δ 0 b₁ - intervalSum w δ 0 a₁) (intervalSum w δ 0 b₂ - intervalSum w δ 0 a₂)
      have htri2 := abs_sub (intervalSum w δ 0 b₁) (intervalSum w δ 0 a₁)
      have htri3 := abs_sub (intervalSum w δ 0 b₂) (intervalSum w δ 0 a₂)
      linarith
    have hM1_nn : 0 ≤ M1 (foataInv w) := Real.sSup_nonneg fun _ ⟨_, _, _, hv⟩ => hv ▸ abs_nonneg _
    have hsq := pow_le_pow_left₀ hM1_nn hM1_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  refine (unifK_mono hpt).trans ?_
  rw [unifK_smul, unifK_sum]; simp_rw [unifK_sum]
  calc 16 * (m : ℝ) * ∑ s : Fin m, ∑ j ∈ Finset.range (2 ^ (m - s.val)),
          unifK k (fun w => (∑ i ∈ dyadicFinset k s.val j, δ (w i)) ^ 2)
      ≤ 16 * (m : ℝ) * ∑ s : Fin m, ∑ j ∈ Finset.range (2 ^ (m - s.val)),
          (((dyadicFinset k s.val j).card : ℝ) / (k : ℝ)) * ∑ x : Fin k, (δ x) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ =>
          unifK_subset_sum_sq_le hk (dyadicFinset k s.val j) δ hzero) (by positivity)
    _ = 16 * (m : ℝ) * ∑ s : Fin m,
          ((∑ j ∈ Finset.range (2 ^ (m - s.val)), ((dyadicFinset k s.val j).card : ℝ)) / (k : ℝ)) *
          ∑ x : Fin k, (δ x) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = 16 * (m : ℝ) * ∑ _s : Fin m, ∑ x : Fin k, (δ x) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun s _ => ?_
        have hcast : ∑ j ∈ Finset.range (2 ^ (m - s.val)), ((dyadicFinset k s.val j).card : ℝ) = (k : ℝ) := by
          exact_mod_cast sum_card_dyadicFinset hkm s
        rw [hcast, div_self hk_pos.ne', one_mul]
    _ = 16 * ((m : ℝ) ^ 2) * ∑ x : Fin k, (δ x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- 2D cycle-arc bilinear maximal `L²` inequality on `unifK k` for doubly-centered hollow `E` (`k ≥ 4`). -/
theorem unifK_max_arc_2d_sq_le {k : ℕ} (hk : 4 ≤ k) (E : Fin k → Fin k → ℝ)
    (hdiag : ∀ i, E i i = 0) (hrow : ∀ i, ∑ j : Fin k, E i j = 0) (hcol : ∀ j, ∑ i : Fin k, E i j = 0) :
    let M2 (π : Equiv.Perm (Fin k)) : ℝ :=
      sSup {v : ℝ | ∃ (x y : Fin k) (m₁ m₂ : ℕ), m₁ ≤ lenK k π x ∧ m₂ ≤ lenK k π y ∧
        v = |∑ r₁ ∈ Finset.range m₁, ∑ r₂ ∈ Finset.range m₂, E ((π ^ r₁) x) ((π ^ r₂) y)|}
    unifK k (fun π => (M2 π) ^ 2) ≤
      32768 * ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 := by
  intro M2
  let m := Nat.clog 2 (k + 1)
  have hkm : k < 2 ^ m := Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) (k + 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbij : unifK k (fun π => (M2 π) ^ 2) = unifK k (fun w => (M2 (foataInv w)) ^ 2) := by
    unfold unifK; congr 1
    exact (Fintype.sum_bijective foataInv foataInv_bijective _ _ fun _ => rfl).symm
  rw [hbij]
  have hpt : ∀ w : Equiv.Perm (Fin k),
      (M2 (foataInv w)) ^ 2 ≤
        256 * (m : ℝ) ^ 2 * ∑ s₁ : Fin m, ∑ s₂ : Fin m,
          ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
            (∑ i₁ ∈ dyadicFinset k s₁.val j₁, ∑ i₂ ∈ dyadicFinset k s₂.val j₂, E (w i₁) (w i₂)) ^ 2 := by
    intro w
    let R : ℝ := Real.sqrt ((m : ℝ) ^ 2 * ∑ s₁ : Fin m, ∑ s₂ : Fin m,
      ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
        (∑ i₁ ∈ dyadicFinset k s₁.val j₁, ∑ i₂ ∈ dyadicFinset k s₂.val j₂, E (w i₁) (w i₂)) ^ 2)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    let rect (b₁ b₂ : ℕ) : ℝ := ∑ i₁ : Fin k, ∑ i₂ : Fin k, if i₁.val < b₁ ∧ i₂.val < b₂ then E (w i₁) (w i₂) else 0
    have hrect_bd : ∀ b₁ ≤ k, ∀ b₂ ≤ k, |rect b₁ b₂| ≤ R := fun b₁ hb₁ b₂ hb₂ => by
      have h1 : (rect b₁ b₂) ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        exact prefix_sum2d_sq_le_dyadic hkm (fun i₁ i₂ => E (w i₁) (w i₂)) b₁ b₂ hb₁ hb₂
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hR_nn)
    have hint2 : ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ ≤ b₁ → b₁ ≤ k → a₂ ≤ b₂ → b₂ ≤ k →
        |intervalSum w (fun x => intervalSum w (fun y => E x y) a₂ b₂) a₁ b₁| ≤ 4 * R := by
      intro a₁ b₁ a₂ b₂ hab₁ hb₁ hab₂ hb₂
      have heq : intervalSum w (fun x => intervalSum w (fun y => E x y) a₂ b₂) a₁ b₁ =
          rect b₁ b₂ - rect b₁ a₂ - rect a₁ b₂ + rect a₁ a₂ := by
        simp only [rect, intervalSum_eq_prefix_sub w _ hab₁, intervalSum_eq_prefix_sub w _ hab₂]
        have hlin : ∀ b₁ b₂, intervalSum w (fun x => intervalSum w (fun y => E x y) 0 b₂) 0 b₁ = rect b₁ b₂ := fun b₁ b₂ => by
          unfold intervalSum rect
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          by_cases h1 : i₁.val < b₁ <;> simp [h1]
        have hsub : ∀ b, intervalSum w (fun x => intervalSum w (fun y => E x y) 0 b₂ - intervalSum w (fun y => E x y) 0 a₂) 0 b =
            rect b b₂ - rect b a₂ := fun b => by
          rw [← hlin b b₂, ← hlin b a₂]; unfold intervalSum; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [hsub b₁, hsub a₁]; ring
      rw [heq]
      have h1 := hrect_bd b₁ hb₁ b₂ hb₂
      have h2 := hrect_bd b₁ hb₁ a₂ (le_trans hab₂ hb₂)
      have h3 := hrect_bd a₁ (le_trans hab₁ hb₁) b₂ hb₂
      have h4 := hrect_bd a₁ (le_trans hab₁ hb₁) a₂ (le_trans hab₂ hb₂)
      have ht1 := abs_add_le (rect b₁ b₂ - rect b₁ a₂ - rect a₁ b₂) (rect a₁ a₂)
      have ht2 := abs_sub (rect b₁ b₂ - rect b₁ a₂) (rect a₁ b₂)
      have ht3 := abs_sub (rect b₁ b₂) (rect b₁ a₂)
      linarith
    have hM2_le : M2 (foataInv w) ≤ 16 * R := by
      refine Real.sSup_le ?_ (by positivity)
      rintro v ⟨x, y, m₁, m₂, hm₁, hm₂, rfl⟩
      rw [foata_lenK_eq] at hm₁ hm₂
      obtain ⟨a₁, b₁, a₂, b₂, hab₁, hb₁, hab₂, hb₂, hsum₁⟩ := foata_arc_sum_eq_two_intervals w x m₁ hm₁
      obtain ⟨c₁, d₁, c₂, d₂, hcd₁, hd₁, hcd₂, hd₂, hsum₂⟩ := foata_arc_sum_eq_two_intervals w y m₂ hm₂
      have hrew : ∑ r₁ ∈ Finset.range m₁, ∑ r₂ ∈ Finset.range m₂, E ((foataInv w ^ r₁) x) ((foataInv w ^ r₂) y) =
          (intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁) a₁ b₁ +
           intervalSum w (fun u => intervalSum w (fun v => E u v) c₂ d₂) a₁ b₁) +
          (intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁) a₂ b₂ +
           intervalSum w (fun u => intervalSum w (fun v => E u v) c₂ d₂) a₂ b₂) := by
        simp_rw [hsum₂]
        rw [hsum₁ (fun u => intervalSum w (fun v => E u v) c₁ d₁ + intervalSum w (fun v => E u v) c₂ d₂)]
        have hadd : ∀ a b, intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁ + intervalSum w (fun v => E u v) c₂ d₂) a b =
            intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁) a b +
            intervalSum w (fun u => intervalSum w (fun v => E u v) c₂ d₂) a b := fun a b => by
          unfold intervalSum; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [hadd a₁ b₁, hadd a₂ b₂]
      rw [hrew]
      have h1 := hint2 a₁ b₁ c₁ d₁ hab₁ hb₁ hcd₁ hd₁
      have h2 := hint2 a₁ b₁ c₂ d₂ hab₁ hb₁ hcd₂ hd₂
      have h3 := hint2 a₂ b₂ c₁ d₁ hab₂ hb₂ hcd₁ hd₁
      have h4 := hint2 a₂ b₂ c₂ d₂ hab₂ hb₂ hcd₂ hd₂
      have ht1 := abs_add_le (intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁) a₁ b₁ + intervalSum w (fun u => intervalSum w (fun v => E u v) c₂ d₂) a₁ b₁) (intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁) a₂ b₂ + intervalSum w (fun u => intervalSum w (fun v => E u v) c₂ d₂) a₂ b₂)
      have ht2 := abs_add_le (intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁) a₁ b₁) (intervalSum w (fun u => intervalSum w (fun v => E u v) c₂ d₂) a₁ b₁)
      have ht3 := abs_add_le (intervalSum w (fun u => intervalSum w (fun v => E u v) c₁ d₁) a₂ b₂) (intervalSum w (fun u => intervalSum w (fun v => E u v) c₂ d₂) a₂ b₂)
      linarith
    have hM2_nn : 0 ≤ M2 (foataInv w) := Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
    have hsq := pow_le_pow_left₀ hM2_nn hM2_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  refine (unifK_mono hpt).trans ?_
  rw [unifK_smul, unifK_sum]; simp_rw [unifK_sum]
  calc 256 * (m : ℝ) ^ 2 * ∑ s₁ : Fin m, ∑ s₂ : Fin m,
          ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
            unifK k (fun w => (∑ i₁ ∈ dyadicFinset k s₁.val j₁, ∑ i₂ ∈ dyadicFinset k s₂.val j₂, E (w i₁) (w i₂)) ^ 2)
      ≤ 256 * (m : ℝ) ^ 2 * ∑ s₁ : Fin m, ∑ s₂ : Fin m,
          ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
            128 * (((dyadicFinset k s₁.val j₁).card : ℝ) * ((dyadicFinset k s₂.val j₂).card : ℝ) / (k : ℝ) ^ 2) *
              ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ =>
          Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ =>
            unifK_subset_sum2d_sq_le hk (dyadicFinset k s₁.val j₁) (dyadicFinset k s₂.val j₂) E hdiag hrow hcol) (by positivity)
    _ = 32768 * (m : ℝ) ^ 2 * ∑ s₁ : Fin m, ∑ s₂ : Fin m,
          ((∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ((dyadicFinset k s₁.val j₁).card : ℝ)) *
           (∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)), ((dyadicFinset k s₂.val j₂).card : ℝ)) / (k : ℝ) ^ 2) *
            ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 := by
        have hpull : ∀ s₁ s₂ : Fin m,
            ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
              128 * (((dyadicFinset k s₁.val j₁).card : ℝ) * ((dyadicFinset k s₂.val j₂).card : ℝ) / (k : ℝ) ^ 2) *
                ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 =
            128 * (((∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ((dyadicFinset k s₁.val j₁).card : ℝ)) *
              (∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)), ((dyadicFinset k s₂.val j₂).card : ℝ)) / (k : ℝ) ^ 2) *
              ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2) := fun s₁ s₂ => by
          have hrew : ∀ j₁, ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)),
            128 * (((dyadicFinset k s₁.val j₁).card : ℝ) * ((dyadicFinset k s₂.val j₂).card : ℝ) / (k : ℝ) ^ 2) *
              ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 =
            ((dyadicFinset k s₁.val j₁).card : ℝ) *
              (128 * ((∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)), ((dyadicFinset k s₂.val j₂).card : ℝ)) / (k : ℝ) ^ 2) *
                ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2) := fun j₁ => by
            have hpt : ∀ j₂, 128 * (((dyadicFinset k s₁.val j₁).card : ℝ) * ((dyadicFinset k s₂.val j₂).card : ℝ) / (k : ℝ) ^ 2) *
                ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 =
                ((dyadicFinset k s₂.val j₂).card : ℝ) *
                  (((dyadicFinset k s₁.val j₁).card : ℝ) * (128 / (k : ℝ) ^ 2 * ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2)) :=
              fun _ => by ring
            simp_rw [hpt, ← Finset.sum_mul]; ring
          simp_rw [hrew, ← Finset.sum_mul]; ring
        simp_rw [hpull, ← Finset.mul_sum]; ring
    _ = 32768 * (m : ℝ) ^ 2 * ∑ _s₁ : Fin m, ∑ _s₂ : Fin m, ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
        have hc1 : ∑ j₁ ∈ Finset.range (2 ^ (m - s₁.val)), ((dyadicFinset k s₁.val j₁).card : ℝ) = (k : ℝ) := by
          exact_mod_cast sum_card_dyadicFinset hkm s₁
        have hc2 : ∑ j₂ ∈ Finset.range (2 ^ (m - s₂.val)), ((dyadicFinset k s₂.val j₂).card : ℝ) = (k : ℝ) := by
          exact_mod_cast sum_card_dyadicFinset hkm s₂
        rw [hc1, hc2, ← sq, div_self (sq_pos_of_pos hk_pos).ne', one_mul]
    _ = 32768 * ((m : ℝ) ^ 4) * ∑ i : Fin k, ∑ j : Fin k, (E i j) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MaximalArcTheorems

end Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
