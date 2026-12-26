import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part046
import Conjectures.Erdos.P99.Part053
import Conjectures.Erdos.P99.Part054

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.S18.XGroup
namespace E99Hoop.Slim.S18
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev
noncomputable section
namespace XGr
theorem csGo_zero : ∀ tab : List Cs, csGo tab 0 = ⟨2 ^ 160, 0⟩
  | [] => rfl
  | t :: l => by
    have e : csGo (t :: l) 0 = csGo l 0 := rfl
    rw [e]
    exact csGo_zero l
theorem rdT_one (tt : ℕ) : rdT tt (2 ^ 160) = tt := by
  have e : rdT tt (2 ^ 160) = (tt * 2 ^ 160 + 2 ^ 159) >>> 160 := rfl
  rw [e, Nat.shiftRight_eq_div_pow]
  omega
theorem rdT_zero (tt : ℕ) : rdT tt 0 = 0 := by
  have e : rdT tt 0 = (tt * 0 + 2 ^ 159) >>> 160 := rfl
  rw [e, Nat.shiftRight_eq_div_pow]
  omega
theorem qd_two (c s : ℕ) : (Num.qd c s 2).1.z = -(Num.qd c s 0).1.z ∧ (Num.qd c s 2).2.z = -(Num.qd c s 0).2.z := ⟨rfl, rfl⟩
theorem qd_three (c s : ℕ) : (Num.qd c s 3).1.z = -(Num.qd c s 1).1.z ∧ (Num.qd c s 3).2.z = -(Num.qd c s 1).2.z := ⟨(neg_neg (s : ℤ)).symm, rfl⟩
theorem csL_shift (tt : ℕ) {M m : ℕ} (hM : 0 < M) (hm : m < 2 * M) :
    (csL tt (2 * (2 * M)) (m + 2 * M)).1.z = -(csL tt (2 * (2 * M)) m).1.z ∧ (csL tt (2 * (2 * M)) (m + 2 * M)).2.z = -(csL tt (2 * (2 * M)) m).2.z := by
  have e : 2 * (2 * M) / 4 = M := by omega
  have hq : m / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  rw [Num.csL_qd, Num.csL_qd, e, show m + 2 * M = m + M * 2 by ring, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM]
  generalize rdT tt (csU (m % M * (12582912 / (2 * (2 * M))))).c = c
  generalize rdT tt (csU (m % M * (12582912 / (2 * (2 * M))))).s = s
  generalize m / M = q at *
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  · exact qd_two c s
  · exact qd_three c s
theorem cs_shift (tt : ℕ) {M : ℕ} (hM : 0 < M) (k : ℕ) : ctN tt (2 * (2 * M)) (k + 2 * M) = -ctN tt (2 * (2 * M)) k ∧
    snN tt (2 * (2 * M)) (k + 2 * M) = -snN tt (2 * (2 * M)) k := by
  have h0 := Nat.div_add_mod k (2 * (2 * M))
  have h1 : k % (2 * (2 * M)) < 2 * (2 * M) := Nat.mod_lt _ (by omega)
  unfold ctN snN
  generalize hm : k % (2 * (2 * M)) = m at *
  generalize k / (2 * (2 * M)) = u at *
  rcases Nat.lt_or_ge m (2 * M) with h | h
  · have e : (k + 2 * M) % (2 * (2 * M)) = m + 2 * M := by
      rw [← h0, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact csL_shift tt hM h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
    have e : (k + 2 * M) % (2 * (2 * M)) = r := by
      rw [← h0, show 2 * (2 * M) * u + (r + 2 * M) + 2 * M = 2 * (2 * M) * (u + 1) + r by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    obtain ⟨a, b⟩ := csL_shift tt hM (by omega : r < 2 * M)
    rw [a, b, neg_neg, neg_neg]
    exact ⟨rfl, rfl⟩
def pA (w : ℕ) (l : List ℕ) (b : Bool) (a : ℕ) : List ℕ :=
  @List.rec Nat (fun _ => Bool → Nat → List Nat) (fun b a => @Bool.rec (fun _ => List Nat) List.nil [a] b)
    (fun x _ ih b a => @Bool.rec (fun _ => List Nat) (ih true x) (List.cons (Nat.add a (Nat.shiftLeft x w)) (ih false 0)) b) l b a
theorem pA_cat (w : ℕ) (l : List ℕ) : (∀ a, catL (2 * w) (pA w l false a) = catL w l ∧ (pA w l false a).length = (l.length + 1) / 2) ∧
    ∀ a, catL (2 * w) (pA w l true a) = a + catL w l * 2 ^ w ∧ (pA w l true a).length = (l.length + 2) / 2 := by
  induction l with
  | nil =>
    refine ⟨fun a => ⟨rfl, rfl⟩, fun a => ⟨?_, rfl⟩⟩
    show catL (2 * w) [a] = _
    rw [catL_cons, catL_nil, catL_nil, Nat.zero_mul, Nat.zero_mul]
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun a => ⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩
    · show catL (2 * w) (pA w l true x) = _
      rw [(ih2 x).1, catL_cons]
    · show (pA w l true x).length = _
      rw [(ih2 x).2, List.length_cons]
    · show catL (2 * w) ((a + x <<< w) :: pA w l false 0) = _
      rw [catL_cons, (ih1 0).1, catL_cons, Nat.shiftLeft_eq, two_mul, pow_add]
      ring
    · show ((a + x <<< w) :: pA w l false 0).length = _
      rw [List.length_cons, (ih1 0).2, List.length_cons]
      omega
theorem catP_eq (k : ℕ) : ∀ (w : ℕ) (l : List ℕ), l.length ≤ 2 ^ k → catP k w l = catL w l := by
  induction k with
  | zero =>
    intro w l hl
    match l, hl with
    | [], _ => rfl
    | [a], _ =>
      show a = _
      rw [catL_cons, catL_nil, Nat.zero_mul, Nat.add_zero]
    | a :: b :: l, hl =>
      simp only [List.length_cons, pow_zero] at hl
      omega
  | succ k ih =>
    intro w l hl
    have h := (pA_cat w l).1 0
    show catP k (2 * w) (pA w l false 0) = _
    rw [ih _ _ (by rw [h.2]; rw [pow_succ] at hl; omega), h.1]
theorem cat_two {F R H ld : ℕ} (hld : 2 * H ≤ 2 ^ ld) (f g : ℕ → ℕ) (φ : ℕ → ℕ → ℤ) (hf : ∀ y < H, IsPack F R (f y) (φ y))
    (hg : ∀ y < H, IsPack F R (g y) (φ (y + H))) :
    IsPack F (2 * H * R) (catP ld (F * R) ((List.range H).map f ++ (List.range H).map g)) (fun D => φ (D / R) (D % R)) := by
  have hl : ((List.range H).map f ++ (List.range H).map g).length = 2 * H := by
    rw [List.length_append, List.length_map, List.length_map, List.length_range, two_mul]
  rw [catP_eq _ _ _ (by rw [hl]; exact hld)]
  have k := catL_pack (w := F) (c := R) (f := fun D => φ (D / R) (D % R)) ((List.range H).map f ++ (List.range H).map g) fun z hz => by
    rw [hl] at hz
    have key : ∀ N : ℕ, IsPack F R N (φ z) → IsPack F R N (fun t => φ ((R * z + t) / R) ((R * z + t) % R)) := fun N h => h.congr fun t ht => by
      obtain ⟨d1, d2⟩ := PackW.divmod_unique ht (rfl : R * z + t = R * z + t)
      rw [d1, d2]
    refine key _ ?_
    rw [PackW.getD_app, List.length_map, List.length_range]
    by_cases h : z < H
    · rw [if_pos h, PackW.getD_range_map f 0 H z h]
      exact hf z h
    · rw [if_neg h, PackW.getD_range_map g 0 H (z - H) (by omega)]
      have := hg (z - H) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
  rw [hl, Nat.mul_comm] at k
  exact k
theorem list_form {α : Type} (f₁ f₂ : ℕ × ℕ → ℕ) (h : α → ℕ × ℕ) (k : ℕ → α) (H : ℕ) :
    appL (mapL f₁ (mapL h (mapL k (iota 0 H)))) (mapL f₂ (mapL h (mapL k (iota 0 H)))) =
      (List.range H).map (fun y => f₁ (h (k y))) ++ (List.range H).map fun y => f₂ (h (k y)) := by
  simp only [mapL_eq, appL_eq, iota_eq, List.map_map, List.range_eq_range']
  rfl
theorem sadd_pack {F m acc x : ℕ} {f g : ℕ → ℤ} (s : SI) (ha : IsPack F m acc f) (hx : IsPack F m x g) (h : ∀ i < m, 0 ≤ f i + s.z * g i) :
    IsPack F m (sadd acc s x) (fun i => f i + s.z * g i) := by
  obtain ⟨ng, v⟩ := s
  cases v with
  | zero =>
    have e : (SI.mk ng 0).z = 0 := by cases ng <;> rfl
    show IsPack F m acc _
    exact ha.congr fun i _ => by rw [e, zero_mul, add_zero]
  | succ v =>
    cases ng with
    | false =>
      show IsPack F m (acc + (v + 1) * x) _
      exact (ha.add (hx.smul (v + 1))).congr fun i _ => rfl
    | true =>
      have e : (SI.mk true (v + 1)).z = -((v + 1 : ℕ) : ℤ) := rfl
      show IsPack F m (acc - (v + 1) * x) _
      refine (ha.sub (hx.smul (v + 1)) fun i hi => ?_).congr fun i _ => ?_
      · have h1 := h i hi
        rw [e, neg_mul] at h1
        linarith only [h1]
      · rw [e, neg_mul, sub_eq_add_neg]
theorem dot_pack {ι : Type} {F m : ℕ} {Q : ℤ} (r : ι → Pr) (s : ι → SP) (g g' : ι → ℕ → ℤ) (L : List ι) :
    (∀ e ∈ L, IsPack F m (r e).re (g e) ∧ IsPack F m (r e).im (g' e) ∧ ∀ i < m, |(s e).c.z * g e i| ≤ Q ∧ |(s e).s.z * g' e i| ≤ Q) →
    ∀ (acc : ℕ) (f : ℕ → ℤ), IsPack F m acc f → (∀ i < m, 2 * Q * (L.length : ℤ) ≤ f i) →
      IsPack F m (dotS (L.map r) (L.map s) acc) (fun i => f i + (L.map fun e => (s e).c.z * g e i + (s e).s.z * g' e i).sum) := by
  induction L with
  | nil =>
    intro _ acc f h _
    exact h.congr fun i _ => by rw [List.map_nil, List.sum_nil, add_zero]
  | cons e L ih =>
    intro h acc f ha hf
    obtain ⟨h1, h2, h3⟩ := h e List.mem_cons_self
    have hb : ∀ i < m, 2 * Q * (L.length : ℤ) + 2 * Q ≤ f i ∧ 0 ≤ Q * (L.length : ℤ) := fun i hi => by
      have hQ : 0 ≤ Q := (abs_nonneg _).trans (h3 i hi).1
      have h4 := hf i hi
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h4
      exact ⟨by linarith only [h4], mul_nonneg hQ (Int.natCast_nonneg _)⟩
    have k1 := sadd_pack (s e).c ha h1 fun i hi => by
      have b1 := (abs_le.1 (h3 i hi).1).1
      have b2 := (abs_nonneg _).trans (h3 i hi).1
      linarith only [b1, b2, (hb i hi).1, (hb i hi).2]
    have k2 := sadd_pack (s e).s k1 h2 fun i hi => by
      have b1 := (abs_le.1 (h3 i hi).1).1
      have b2 := (abs_le.1 (h3 i hi).2).1
      linarith only [b1, b2, (hb i hi).1, (hb i hi).2]
    show IsPack F m (dotS (L.map r) (L.map s) (sadd (sadd acc (s e).c (r e).re) (s e).s (r e).im)) _
    refine (ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')) _ _ k2 fun i hi => ?_).congr fun i _ => ?_
    · have b1 := (abs_le.1 (h3 i hi).1).1
      have b2 := (abs_le.1 (h3 i hi).2).1
      linarith only [b1, b2, (hb i hi).1]
    · simp only [List.map_cons, List.sum_cons]
      ring
theorem abs_sum_le {ι : Type} (φ : ι → ℤ) (Q : ℤ) (L : List ι) (h : ∀ e ∈ L, |φ e| ≤ Q) : |(L.map φ).sum| ≤ Q * (L.length : ℤ) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h3 := abs_add_le (φ e) (L.map φ).sum
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h1, h2, h3]
theorem neg_sum {ι : Type} (φ : ι → ℤ) (L : List ι) : (L.map fun e => -φ e).sum = -(L.map φ).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring
theorem split_cons (w : PairCert.Wave) (g : List PairCert.Wave) (k : ℕ) :
    (w.q % 2 = 0 ∧ splitQ false (w :: g) k = (k, w) :: splitQ false g (k + 1) ∧ splitQ true (w :: g) k = splitQ true g (k + 1)) ∨
      (w.q % 2 = 1 ∧ splitQ false (w :: g) k = splitQ false g (k + 1) ∧ splitQ true (w :: g) k = (k, w) :: splitQ true g (k + 1)) := by
  have e0 : splitQ false (w :: g) k = @Bool.rec (fun _ => List (Prod Nat PairCert.Wave)) (splitQ false g (k + 1)) ((k, w) :: splitQ false g (k + 1))
      (Nat.beq (w.q % 2) 0) := rfl
  have e1 : splitQ true (w :: g) k = @Bool.rec (fun _ => List (Prod Nat PairCert.Wave)) (splitQ true g (k + 1)) ((k, w) :: splitQ true g (k + 1))
      (Nat.beq (w.q % 2) 1) := rfl
  rw [e0, e1]
  rcases Nat.mod_two_eq_zero_or_one w.q with h | h
  · rw [h]
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [h]
    exact Or.inr ⟨rfl, rfl, rfl⟩
theorem split_sum (φ : ℕ × PairCert.Wave → ℤ) (g : List PairCert.Wave) : ∀ k : ℕ, ((splitQ false g k).map φ).sum + ((splitQ true g k).map φ).sum =
    ∑ i ∈ Finset.range g.length, φ (k + i, g.getD i ⟨0, true⟩) := by
  induction g with
  | nil => exact fun _ => rfl
  | cons w g ih =>
    intro k
    have h1 : ∑ i ∈ Finset.range (w :: g).length, φ (k + i, (w :: g).getD i ⟨0, true⟩) =
        ∑ i ∈ Finset.range g.length, φ (k + 1 + i, g.getD i ⟨0, true⟩) + φ (k, w) := by
      rw [List.length_cons, Finset.sum_range_succ']
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
      rw [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega]
    rw [h1, ← ih (k + 1)]
    rcases split_cons w g k with ⟨-, e0, e1⟩ | ⟨-, e0, e1⟩
    · rw [e0, e1, List.map_cons, List.sum_cons]
      ring
    · rw [e0, e1, List.map_cons, List.sum_cons]
      ring
theorem split_mem (g : List PairCert.Wave) : ∀ (k : ℕ) (e : ℕ × PairCert.Wave), (e ∈ splitQ false g k → (∃ i < g.length, e.1 = k + i) ∧ e.2.q % 2 = 0) ∧
    (e ∈ splitQ true g k → (∃ i < g.length, e.1 = k + i) ∧ e.2.q % 2 = 1) := by
  induction g with
  | nil => exact fun _ e => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h List.not_mem_nil⟩
  | cons w g ih =>
    intro k e
    obtain ⟨i0, i1⟩ := ih (k + 1) e
    have up : (∃ i < g.length, e.1 = k + 1 + i) → ∃ i < (w :: g).length, e.1 = k + i := fun ⟨i, hi, he⟩ =>
      ⟨i + 1, by rw [List.length_cons]; omega, by omega⟩
    rcases split_cons w g k with ⟨hq, e0, e1⟩ | ⟨hq, e0, e1⟩
    · rw [e0, e1]
      refine ⟨fun h => ?_, fun h => ⟨up (i1 h).1, (i1 h).2⟩⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨⟨0, by rw [List.length_cons]; omega, rfl⟩, hq⟩
      · exact ⟨up (i0 h).1, (i0 h).2⟩
    · rw [e0, e1]
      refine ⟨fun h => ⟨up (i0 h).1, (i0 h).2⟩, fun h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨⟨0, by rw [List.length_cons]; omega, rfl⟩, hq⟩
      · exact ⟨up (i1 h).1, (i1 h).2⟩
theorem split_len (g : List PairCert.Wave) : ∀ k : ℕ, (splitQ false g k).length = (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 0)).length ∧
    (splitQ true g k).length = (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1)).length := by
  induction g with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons w g ih =>
    intro k
    obtain ⟨i0, i1⟩ := ih (k + 1)
    rcases split_cons w g k with ⟨hq, e0, e1⟩ | ⟨hq, e0, e1⟩
    · rw [e0, e1]
      constructor
      · rw [List.filter_cons_of_pos (by simp [hq]), List.length_cons, List.length_cons, i0]
      · rw [List.filter_cons_of_neg (by simp [hq]), i1]
    · rw [e0, e1]
      constructor
      · rw [List.filter_cons_of_neg (by simp [hq]), i0]
      · rw [List.filter_cons_of_pos (by simp [hq]), List.length_cons, List.length_cons, i1]
theorem split_mem' (od : Bool) (g : List PairCert.Wave) (k : ℕ) (e : ℕ × PairCert.Wave) (h : e ∈ splitQ od g k) : ∃ i < g.length, e.1 = k + i := by
  cases od with
  | false => exact ((split_mem g k e).1 h).1
  | true => exact ((split_mem g k e).2 h).1
theorem split_len' {groups : List (List PairCert.Wave)} (hg : GrpOK groups) (od : Bool) {p : ℕ} (hp : p < 5) (k : ℕ) :
    (splitQ od (groups.getD p []) k).length ≤ 4 := by
  have hm : groups.getD p [] ∈ groups := by
    have h : p < groups.length := by rw [hg.len]; exact hp
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  cases od with
  | false => rw [(split_len _ k).1]; exact hg.even _ hm
  | true => rw [(split_len _ k).2]; exact hg.odd _ hm
theorem exT_pack {F n ext x : ℕ} {f : ℕ → ℤ} (C : ConT) (he : C.ext = ext) (hl : C.lowE = 2 ^ (F * ext) - 1) (hf : C.fn = F * n) (hx : IsPack F n x f)
    (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ F) (hm : ext ≤ n) : IsPack F (n + ext) (exT C x) (fun t => f (t % n)) := by
  unfold exT
  rw [he]
  cases ext with
  | zero =>
    show IsPack F n x _
    exact hx.congr fun t ht => by rw [Nat.mod_eq_of_lt ht]
  | succ e =>
    show IsPack F (n + (e + 1)) (x + (x &&& C.lowE) <<< C.fn) _
    rw [hl, hf, Nat.shiftLeft_eq]
    refine (hx.append (hx.take h0 h1 hm)).congr fun t ht => ?_
    by_cases h : t < n
    · simp only [if_pos h, Nat.mod_eq_of_lt h]
    · simp only [if_neg h]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
def zs (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (σ j : ℕ) : ℤ × ℤ := z (waveAt2 groups σ).1 (waveAt2 groups σ).2 j
def dR (l : LP) (n R : ℕ) (v : ℕ → ℤ × ℤ) (t : ℕ) : ℤ := if t < R then (v (t % n)).1 + 2 ^ l.bw else (v ((t - R) % n)).2 + 2 ^ l.bw
def dI (l : LP) (n R : ℕ) (v : ℕ → ℤ × ℤ) (t : ℕ) : ℤ := if t < R then 2 ^ l.bw - (v (t % n)).2 else (v ((t - R) % n)).1 + 2 ^ l.bw
variable {P : Par} {groups : List (List PairCert.Wave)} {l : LP} {Z ext : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}
theorem zs_bd (hg : groups.length = 5) (hZ : ZHolds P l groups Z z) {σ j : ℕ} (hσ : σ < kwOf groups) (hj : j < P.n) :
    (-2 ^ l.bw ≤ (zs groups z σ j).1 ∧ (zs groups z σ j).1 < 2 ^ l.bw) ∧ -2 ^ l.bw ≤ (zs groups z σ j).2 ∧ (zs groups z σ j).2 < 2 ^ l.bw := by
  obtain ⟨a, b, -⟩ := (slotStmt groups).2.1 σ hσ
  rw [hg] at a
  exact ⟨hZ.2 _ a _ b j hj false, hZ.2 _ a _ b j hj true⟩
theorem row_pack (hP : P.Good) (hg : groups.length = 5) (hr : 4096 * (2 : ℤ) ^ l.bw ≤ 2 ^ P.F) (he : ext ≤ P.n) (hZ : ZHolds P l groups Z z) {σ : ℕ}
    (hσ : σ < kwOf groups) :
    IsPack P.F ((P.n + ext) + (P.n + ext)) (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).re (dR l P.n (P.n + ext) (zs groups z σ)) ∧
      IsPack P.F ((P.n + ext) + (P.n + ext)) (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).im (dI l P.n (P.n + ext) (zs groups z σ)) := by
  have hF := hP.F_pos
  have hn := hP.n_pos
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have hK : 0 < kwOf groups := by omega
  have hZ1 : IsPack P.F (P.n * (2 * kwOf groups)) Z (wd groups P.n fun im p i j => part im (z p i j) + 2 ^ l.bw) := by
    rw [mul_comm P.n]
    exact hZ.1
  have dig : ∀ (im : Bool) (σ' j : ℕ), σ' < kwOf groups → j < P.n → ∀ D : ℕ, D / P.n = (if im then kwOf groups + σ' else σ') → D % P.n = j →
      wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D = part im (zs groups z σ' j) + 2 ^ l.bw := by
    intro im σ' j hs hj D h1 h2
    have e : wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D =
        part (decide (kwOf groups ≤ D / P.n)) (z (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 (D % P.n)) + 2 ^ l.bw := rfl
    rw [e, h1, h2]
    cases im with
    | false =>
      have a1 : (if false = true then kwOf groups + σ' else σ') = σ' := rfl
      rw [a1, decide_eq_false (by omega), Nat.mod_eq_of_lt hs]
      rfl
    | true =>
      have a1 : (if true = true then kwOf groups + σ' else σ') = kwOf groups + σ' := rfl
      rw [a1, decide_eq_true (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hs]
      rfl
  have hb : ∀ D < P.n * (2 * kwOf groups), 0 ≤ wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D ∧
      wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D < 2 ^ P.F := by
    intro D hD
    have hj : D % P.n < P.n := Nat.mod_lt _ hn
    have hd : D / P.n < 2 * kwOf groups := Nat.div_lt_of_lt_mul hD
    by_cases h : D / P.n < kwOf groups
    · rw [dig false (D / P.n) (D % P.n) h hj D rfl rfl]
      have := (zs_bd hg hZ h hj).1
      rw [PackW.part_false]
      constructor
      · linarith only [this.1]
      · linarith only [this.2, hr, hB]
    · rw [dig true (D / P.n - kwOf groups) (D % P.n) (by omega) hj D (by show D / P.n = kwOf groups + (D / P.n - kwOf groups); omega) rfl]
      have := (zs_bd hg hZ (by omega : D / P.n - kwOf groups < kwOf groups) hj).2
      rw [PackW.part_true]
      constructor
      · linarith only [this.1]
      · linarith only [this.2, hr, hB]
  have c1 := (hZ1.chunk (z := σ) (fun D hD => (hb D hD).1) (fun D hD => (hb D hD).2) (by omega)).congr (g := fun j => (zs groups z σ j).1 + 2 ^ l.bw)
    fun j hj => by
      obtain ⟨d1, d2⟩ := PackW.divmod_unique hj (rfl : P.n * σ + j = P.n * σ + j)
      exact dig false σ j hσ hj _ d1 d2
  have c2 := (hZ1.chunk (z := kwOf groups + σ) (fun D hD => (hb D hD).1) (fun D hD => (hb D hD).2) (by omega)).congr
    (g := fun j => (zs groups z σ j).2 + 2 ^ l.bw) fun j hj => by
      obtain ⟨d1, d2⟩ := PackW.divmod_unique hj (rfl : P.n * (kwOf groups + σ) + j = P.n * (kwOf groups + σ) + j)
      exact dig true σ j hσ hj _ d1 d2
  have lE : (cT P l (kwOf groups) ext).lowE = 2 ^ (P.F * ext) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * ext))
  have x1 : IsPack P.F (P.n + ext) (exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * σ)) &&& (2 ^ (P.F * P.n) - 1)))
      (fun t => (zs groups z σ (t % P.n)).1 + 2 ^ l.bw) := exT_pack (cT P l (kwOf groups) ext) rfl lE rfl c1 (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).1.1])
    (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).1.2, hr, hB]) he
  have x2 : IsPack P.F (P.n + ext) (exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * (kwOf groups + σ))) &&& (2 ^ (P.F * P.n) - 1)))
      (fun t => (zs groups z σ (t % P.n)).2 + 2 ^ l.bw) := exT_pack (cT P l (kwOf groups) ext) rfl lE rfl c2 (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).2.1])
    (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).2.2, hr, hB]) he
  have hc : IsPack P.F (P.n + ext) (cT P l (kwOf groups) ext).cC (fun _ => ((2 ^ (l.bw + 1) : ℕ) : ℤ)) := by
    have e : (cT P l (kwOf groups) ext).cC = 2 ^ (l.bw + 1) * rep P.F (P.n + ext) := congrArg (fun z : ℕ => 2 ^ (l.bw + 1) * z) (repS_eq P.F (P.n + ext))
    rw [e]
    exact const_pack hF _ _
  have e2 : ((2 ^ (l.bw + 1) : ℕ) : ℤ) = 2 * 2 ^ l.bw := by push_cast; ring
  have x3 := hc.sub x2 fun t _ => by
    have := (zs_bd hg hZ hσ (Nat.mod_lt t hn)).2.2
    rw [e2]
    linarith only [this]
  have hl : (cT P l (kwOf groups) ext).lown = 2 ^ (P.F * P.n) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * P.n))
  have ho : P.F * P.n * σ + (cT P l (kwOf groups) ext).hk = P.F * P.n * (kwOf groups + σ) := by
    show P.F * P.n * σ + P.F * P.n * kwOf groups = _
    ring
  have hre : (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).re = exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * σ)) &&& (2 ^ (P.F * P.n) - 1)) +
      exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * (kwOf groups + σ))) &&& (2 ^ (P.F * P.n) - 1)) * 2 ^ (P.F * (P.n + ext)) := by
    rw [← ho, ← hl, ← Nat.shiftLeft_eq]
    rfl
  have him : (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).im = ((cT P l (kwOf groups) ext).cC -
      exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * (kwOf groups + σ))) &&& (2 ^ (P.F * P.n) - 1))) +
      exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * σ)) &&& (2 ^ (P.F * P.n) - 1)) * 2 ^ (P.F * (P.n + ext)) := by
    rw [← ho, ← hl, ← Nat.shiftLeft_eq]
    rfl
  rw [hre, him]
  constructor
  · exact (x1.append x2).congr fun t _ => rfl
  · refine (x3.append x1).congr fun t _ => ?_
    by_cases ht : t < P.n + ext
    · simp only [dI, if_pos ht]
      rw [e2]
      ring
    · simp only [dI, if_neg ht]
def tm (l : LP) (im : Bool) (w : PairCert.Wave) (y : ℕ) (v : ℤ × ℤ) : ℤ :=
  if im then ctN l.tt (2 * l.H) (w.q * y) * (v.2 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw)
  else ctN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (2 ^ l.bw - v.2)
theorem tm_f (l : LP) (w : PairCert.Wave) (y : ℕ) (v : ℤ × ℤ) : tm l false w y v =
    ctN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (2 ^ l.bw - v.2) := rfl
theorem tm_t (l : LP) (w : PairCert.Wave) (y : ℕ) (v : ℤ × ℤ) : tm l true w y v =
    ctN l.tt (2 * l.H) (w.q * y) * (v.2 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw) := rfl
def Sg (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (p : ℕ) (od im : Bool) (y j : ℕ) : ℤ :=
  ((splitQ od (groups.getD p []) (slot0 groups p)).map fun e : ℕ × PairCert.Wave => tm l im e.2 y (zs groups z e.1 j)).sum
def sF (l : LP) (y : ℕ) (e : ℕ × PairCert.Wave) : SP :=
  SP.mk (nthL (SI.mk false 0) (cosL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.2.q y) (Nat.mul 2 l.H)))
    (flipS (@Bool.rec (fun _ => Bool) true false e.2.up) (nthL (SI.mk false 0) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.2.q y) (Nat.mul 2 l.H))))
theorem flip_sg (w : PairCert.Wave) (s : SI) : (flipS (@Bool.rec (fun _ => Bool) true false w.up) s).z = w.sg * s.z := by
  obtain ⟨q, up⟩ := w
  obtain ⟨ng, v⟩ := s
  cases up <;> cases ng
  · show -(v : ℤ) = -1 * (v : ℤ)
    ring
  · show (v : ℤ) = -1 * -(v : ℤ)
    ring
  · show (v : ℤ) = 1 * (v : ℤ)
    ring
  · show -(v : ℤ) = 1 * -(v : ℤ)
    ring
theorem sg_abs (w : PairCert.Wave) (x : ℤ) : |w.sg * x| = |x| := by
  obtain ⟨q, up⟩ := w
  cases up
  · show |(-1 : ℤ) * x| = |x|
    rw [neg_one_mul, abs_neg]
  · show |(1 : ℤ) * x| = |x|
    rw [one_mul]
def VV (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (Z ext p : ℕ) (od : Bool) (y : ℕ) : ℕ :=
  dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (mapL (fun w : ℕ × PairCert.Wave => Nat.mul (Nat.mul P.F (Nat.mul P.c P.nc)) w.1)
      (splitQ od (groups.getD p []) (slot0 groups p))))
    (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ od (groups.getD p []) (slot0 groups p))) (cT P l (kwOf groups) ext).y1
theorem kY_cast (l : LP) : (kY l : ℤ) = 16 * (2 ^ l.bw * l.tt) := by
  unfold kY
  push_cast
  ring
theorem room_z (hT : TransRoom P l) : (1 : ℤ) ≤ l.tt ∧ 4096 * ((2 : ℤ) ^ l.bw * l.tt) ≤ 2 ^ P.F ∧ 4096 * (2 : ℤ) ^ l.bw ≤ 2 ^ P.F := by
  have h1 : (1 : ℤ) ≤ l.tt := by exact_mod_cast hT.tt_pos
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have h2 : (2 : ℤ) ^ (l.bw + 12) * (l.tt : ℤ) ^ 2 ≤ 2 ^ P.F := by exact_mod_cast hT.room
  have h3 : (2 : ℤ) ^ l.bw * 1 ≤ 2 ^ l.bw * l.tt := mul_le_mul_of_nonneg_left h1 hB.le
  have h4 : (2 : ℤ) ^ l.bw * l.tt * 1 ≤ 2 ^ l.bw * l.tt * l.tt := mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : (2 : ℤ) ^ (l.bw + 12) * (l.tt : ℤ) ^ 2 = 4096 * (2 ^ l.bw * l.tt * l.tt) := by ring
  rw [e] at h2
  exact ⟨h1, by linarith only [h2, h4], by linarith only [h2, h3, h4]⟩
theorem slot_lt (hg : groups.length = 5) (od : Bool) {p : ℕ} (hp : p < 5) {e : ℕ × PairCert.Wave} (h : e ∈ splitQ od (groups.getD p []) (slot0 groups p)) :
    e.1 < kwOf groups := by
  obtain ⟨i, hi, he⟩ := split_mem' od _ _ _ h
  rw [he]
  exact ((slotStmt groups).1 p (by rw [hg]; exact hp) i hi).1
theorem Sg_bd (hC : CsStmt) (hg : GrpOK groups) (hT : TransRoom P l) (ht : l.tt ≤ 2 ^ 140) (hZ : ZHolds P l groups Z z) {p : ℕ} (hp : p < 5) (od im : Bool)
    (y : ℕ) {j : ℕ} (hj : j < P.n) : |Sg l groups z p od im y j| ≤ kY l := by
  have hc := (hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd ht).2.2.1
  have hT0 : (0 : ℤ) ≤ l.tt := Int.natCast_nonneg _
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have k := abs_sum_le (fun e : ℕ × PairCert.Wave => tm l im e.2 y (zs groups z e.1 j)) (l.tt * (2 * 2 ^ l.bw) + l.tt * (2 * 2 ^ l.bw))
    (splitQ od (groups.getD p []) (slot0 groups p)) fun e he => by
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := zs_bd hg.len hZ (slot_lt hg.len od hp he) hj
      obtain ⟨c1, c2, -⟩ := hc (e.2.q * y)
      have q1 : |(zs groups z e.1 j).1 + 2 ^ l.bw| ≤ 2 * 2 ^ l.bw := abs_le.2 ⟨by linarith only [a1, hB], by linarith only [a2]⟩
      have q2 : |(zs groups z e.1 j).2 + 2 ^ l.bw| ≤ 2 * 2 ^ l.bw := abs_le.2 ⟨by linarith only [b1, hB], by linarith only [b2]⟩
      have q3 : |2 ^ l.bw - (zs groups z e.1 j).2| ≤ 2 * 2 ^ l.bw := abs_le.2 ⟨by linarith only [b2, hB], by linarith only [b1]⟩
      cases im with
      | false =>
        rw [tm_f]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul c1 q1 (abs_nonneg _) hT0
        · rw [abs_mul, sg_abs]
          exact mul_le_mul c2 q3 (abs_nonneg _) hT0
      | true =>
        rw [tm_t]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul c1 q2 (abs_nonneg _) hT0
        · rw [abs_mul, sg_abs]
          exact mul_le_mul c2 q1 (abs_nonneg _) hT0
  have hl : ((splitQ od (groups.getD p []) (slot0 groups p)).length : ℤ) ≤ 4 := by exact_mod_cast split_len' hg od hp _
  have k2 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (l.tt : ℤ) * (2 * 2 ^ l.bw) + l.tt * (2 * 2 ^ l.bw))
  rw [kY_cast]
  exact k.trans (by linarith only [k2])
theorem V_pack (hC : CsStmt) (hP : P.Good) (hg : GrpOK groups) (hT : TransRoom P l) (ht : l.tt ≤ 2 ^ 140) (he : ext ≤ P.n) (hZ : ZHolds P l groups Z z) {p : ℕ}
    (hp : p < 5) (od : Bool) (y : ℕ) :
    IsPack P.F ((P.n + ext) + (P.n + ext)) (VV P l groups Z ext p od y)
      (fun t => if t < P.n + ext then (kY l : ℤ) + Sg l groups z p od false y (t % P.n) else (kY l : ℤ) + Sg l groups z p od true y ((t - (P.n + ext)) % P.n)) := by
  obtain ⟨-, -, hc, hs⟩ := hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd ht
  have hn := hP.n_pos
  have hT0 : (0 : ℤ) ≤ l.tt := Int.natCast_nonneg _
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have hr := (room_z hT).2.2
  have sc : ∀ e : ℕ × PairCert.Wave, (sF l y e).c.z = ctN l.tt (2 * l.H) (e.2.q * y) := fun e => (hs (e.2.q * y)).1
  have ss : ∀ e : ℕ × PairCert.Wave, (sF l y e).s.z = e.2.sg * snN l.tt (2 * l.H) (e.2.q * y) := fun e =>
    (flip_sg e.2 _).trans (congrArg (fun x : ℤ => e.2.sg * x) (hs (e.2.q * y)).2)
  have e1 : mapL (rowsZ (cT P l (kwOf groups) ext) Z) (mapL (fun w : ℕ × PairCert.Wave => Nat.mul (Nat.mul P.F (Nat.mul P.c P.nc)) w.1)
      (splitQ od (groups.getD p []) (slot0 groups p))) =
      (splitQ od (groups.getD p []) (slot0 groups p)).map fun e : ℕ × PairCert.Wave => rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * e.1) := by
    simp only [mapL_eq, List.map_map]
    rfl
  have e2 : scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ od (groups.getD p []) (slot0 groups p)) =
      (splitQ od (groups.getD p []) (slot0 groups p)).map (sF l y) := mapL_eq _ _
  have hy : IsPack P.F ((P.n + ext) + (P.n + ext)) (cT P l (kwOf groups) ext).y1 (fun _ => (kY l : ℤ)) := by
    have e : (cT P l (kwOf groups) ext).y1 = kY l * rep P.F ((P.n + ext) + (P.n + ext)) := by
      rw [← two_mul]
      exact congrArg (fun z : ℕ => kY l * z) (repS_eq P.F (2 * (P.n + ext)))
    rw [e]
    exact const_pack hP.F_pos _ _
  have hl : ((splitQ od (groups.getD p []) (slot0 groups p)).length : ℤ) ≤ 4 := by exact_mod_cast split_len' hg od hp _
  unfold VV
  rw [e1, e2]
  refine (dot_pack (Q := l.tt * (2 * 2 ^ l.bw)) (fun e : ℕ × PairCert.Wave => rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * e.1)) (sF l y)
    (fun e => dR l P.n (P.n + ext) (zs groups z e.1)) (fun e => dI l P.n (P.n + ext) (zs groups z e.1)) _ (fun e he' => ?_) _ (fun _ => (kY l : ℤ)) hy
    (fun _ _ => ?_)).congr fun t _ => ?_
  · have hσ := slot_lt hg.len od hp he'
    obtain ⟨r1, r2⟩ := row_pack hP hg.len hr he hZ hσ
    refine ⟨r1, r2, fun t _ => ?_⟩
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := zs_bd hg.len hZ hσ (Nat.mod_lt t hn)
    obtain ⟨⟨a3, a4⟩, b3, b4⟩ := zs_bd hg.len hZ hσ (Nat.mod_lt (t - (P.n + ext)) hn)
    obtain ⟨c1, c2, -⟩ := hc (e.2.q * y)
    have q1 : |dR l P.n (P.n + ext) (zs groups z e.1) t| ≤ 2 * 2 ^ l.bw := by
      unfold dR
      split_ifs
      · exact abs_le.2 ⟨by linarith only [a1, hB], by linarith only [a2]⟩
      · exact abs_le.2 ⟨by linarith only [b3, hB], by linarith only [b4]⟩
    have q2 : |dI l P.n (P.n + ext) (zs groups z e.1) t| ≤ 2 * 2 ^ l.bw := by
      unfold dI
      split_ifs
      · exact abs_le.2 ⟨by linarith only [b2, hB], by linarith only [b1]⟩
      · exact abs_le.2 ⟨by linarith only [a3, hB], by linarith only [a4]⟩
    constructor
    · rw [sc, abs_mul]
      exact mul_le_mul c1 q1 (abs_nonneg _) hT0
    · rw [ss, abs_mul, sg_abs]
      exact mul_le_mul c2 q2 (abs_nonneg _) hT0
  · have k := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * ((l.tt : ℤ) * (2 * 2 ^ l.bw)))
    rw [kY_cast]
    exact k.trans (by linarith only)
  · by_cases ht' : t < P.n + ext
    · rw [if_pos ht']
      refine congrArg (fun L : List ℤ => (kY l : ℤ) + L.sum) (List.map_congr_left fun e _ => ?_)
      rw [sc, ss, tm_f]
      simp only [dR, dI, if_pos ht']
    · rw [if_neg ht']
      refine congrArg (fun L : List ℤ => (kY l : ℤ) + L.sum) (List.map_congr_left fun e _ => ?_)
      rw [sc, ss, tm_t]
      simp only [dR, dI, if_neg ht']
theorem X_eq (hg : groups.length = 5) {p : ℕ} (hp : p < 5) (im : Bool) (y j : ℕ) :
    Sg l groups z p false im y j + Sg l groups z p true im y j = part im (Yz l groups z p y j) + bY l groups p y := by
  unfold Sg
  rw [split_sum]
  have e : ∀ i ∈ Finset.range (groups.getD p []).length, tm l im ((groups.getD p []).getD i ⟨0, true⟩) y (zs groups z (slot0 groups p + i) j) =
      tm l im ((groups.getD p []).getD i ⟨0, true⟩) y (z p i j) := fun i hi => by
    unfold zs
    rw [((slotStmt groups).1 p (by rw [hg]; exact hp) i (Finset.mem_range.1 hi)).2]
  refine (Finset.sum_congr rfl e).trans ?_
  cases im with
  | false =>
    show _ = (Yint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z p y j).1 + bY l groups p y
    simp only [Yint, bY, waveNum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tm_f]
    ring
  | true =>
    show _ = (Yint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z p y j).2 + bY l groups p y
    simp only [Yint, bY, waveNum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tm_t]
    ring
theorem per_two {f : ℕ → ℤ} {H : ℕ} (h : ∀ k, f (k + H) = -f k) (u k : ℕ) : f (k + 2 * u * H) = f k := by
  induction u with
  | zero => rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  | succ u ih => rw [show k + 2 * (u + 1) * H = k + 2 * u * H + H + H by ring, h, h, neg_neg, ih]
theorem Sg_even {p : ℕ} (hs : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k) (im : Bool)
    (y j : ℕ) : Sg l groups z p false im (y + l.H) j = Sg l groups z p false im y j := by
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hq := ((split_mem _ _ e).1 he).2
  have e1 : e.2.q * (y + l.H) = e.2.q * y + 2 * (e.2.q / 2) * l.H := by
    rw [show 2 * (e.2.q / 2) = e.2.q by omega]
    ring
  have h1 := per_two (fun k => (hs k).1) (e.2.q / 2) (e.2.q * y)
  have h2 := per_two (fun k => (hs k).2) (e.2.q / 2) (e.2.q * y)
  cases im with
  | false => rw [tm_f, tm_f, e1, h1, h2]
  | true => rw [tm_t, tm_t, e1, h1, h2]
theorem Sg_odd {p : ℕ} (hs : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k) (im : Bool)
    (y j : ℕ) : Sg l groups z p true im (y + l.H) j = -Sg l groups z p true im y j := by
  unfold Sg
  rw [← neg_sum]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hq := ((split_mem _ _ e).2 he).2
  have e1 : e.2.q * (y + l.H) = e.2.q * y + 2 * (e.2.q / 2) * l.H + l.H := by
    have e3 : e.2.q = 2 * (e.2.q / 2) + 1 := by omega
    calc e.2.q * (y + l.H) = e.2.q * y + e.2.q * l.H := by ring
      _ = e.2.q * y + (2 * (e.2.q / 2) + 1) * l.H := by rw [← e3]
      _ = _ := by ring
  have h1 := per_two (fun k => (hs k).1) (e.2.q / 2) (e.2.q * y)
  have h2 := per_two (fun k => (hs k).2) (e.2.q / 2) (e.2.q * y)
  cases im with
  | false =>
    rw [tm_f, tm_f, e1, (hs _).1, (hs _).2, h1, h2]
    ring
  | true =>
    rw [tm_t, tm_t, e1, (hs _).1, (hs _).2, h1, h2]
    ring
theorem halves {F R x : ℕ} {a b : ℕ → ℤ} (h : IsPack F (R + R) x (fun t => if t < R then a t else b (t - R))) (ha : ∀ t < R, 0 ≤ a t ∧ a t < 2 ^ F)
    (hb : ∀ t < R, 0 ≤ b t ∧ b t < 2 ^ F) : IsPack F R (x &&& (2 ^ (F * R) - 1)) a ∧ IsPack F R (x >>> (F * R)) b := by
  have h2 : ∀ t < R + R, 0 ≤ (if t < R then a t else b (t - R)) ∧ (if t < R then a t else b (t - R)) < 2 ^ F := fun t ht => by
    by_cases h' : t < R
    · rw [if_pos h']
      exact ha t h'
    · rw [if_neg h']
      exact hb _ (by omega)
  constructor
  · exact (h.take (fun t ht => (h2 t ht).1) (fun t ht => (h2 t ht).2) (Nat.le_add_left R R)).congr fun t ht => if_pos ht
  · have k := h.drop (fun t ht => (h2 t ht).1) (fun t ht => (h2 t ht).2) R
    rw [Nat.add_sub_cancel] at k
    refine k.congr fun t _ => ?_
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
end XGr
open XGr
theorem csStmt : CsStmt := by
  intro tt H hH h2 hN ht
  obtain ⟨M, rfl⟩ := h2
  have hM : 0 < M := by omega
  have h0 : 0 < 2 * (2 * M) := by omega
  have z0 : csL tt (2 * (2 * M)) 0 = (SI.mk false tt, SI.mk false 0) := by
    have e : csU (0 % (2 * (2 * M) / 4) * (12582912 / (2 * (2 * M)))) = ⟨2 ^ 160, 0⟩ := by
      rw [Nat.zero_mod, Nat.zero_mul]
      exact csGo_zero _
    rw [Num.csL_qd, e]
    show Num.qd (rdT tt (2 ^ 160)) (rdT tt 0) (0 / (2 * (2 * M) / 4)) = _
    rw [Nat.zero_div, rdT_one, rdT_zero]
    rfl
  have tr : TrigN tt (2 * (2 * M)) (ctN tt (2 * (2 * M))) (snN tt (2 * (2 * M))) (3 / 4) := by
    refine trigN_half ⟨M, by ring⟩ hN h0 ?_
    have h1 : (tt : ℝ) ≤ 2 ^ 140 := by exact_mod_cast ht
    have h3 : (tt : ℝ) * 512 / 2 ^ 160 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc (tt : ℝ) * 512 ≤ 2 ^ 140 * 512 := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ ≤ 1 / 4 * 2 ^ 160 := by norm_num
    linarith only [h3]
  refine ⟨?_, ?_, fun k => ?_, fun k => ?_⟩
  · show (csL tt (2 * (2 * M)) (0 % (2 * (2 * M)))).1.z = _
    rw [Nat.zero_mod, z0]
    rfl
  · show (csL tt (2 * (2 * M)) (0 % (2 * (2 * M)))).2.z = _
    rw [Nat.zero_mod, z0]
    rfl
  · obtain ⟨b1, b2⟩ := trigN_le tr (by norm_num) k
    obtain ⟨s1, s2⟩ := cs_shift tt hM k
    exact ⟨b1, b2, s1, s2⟩
  · have hk : k % (2 * (2 * M)) < 2 * (2 * M) := Nat.mod_lt _ h0
    have key : ∀ f : ℕ → SI, nthL (SI.mk false 0) (mapL f (iota 0 (2 * (2 * M)))) (k % (2 * (2 * M))) = f (k % (2 * (2 * M))) := fun f => by
      rw [nthL_eq, mapL_eq, iota_eq, ← List.range_eq_range']
      exact PackW.getD_range_map f _ _ _ hk
    exact ⟨congrArg SI.z (key fun k : ℕ => (csL tt (2 * (2 * M)) k).1), congrArg SI.z (key fun k : ℕ => (csL tt (2 * (2 * M)) k).2)⟩
theorem groupStmt (hC : CsStmt) : GroupStmt := by
  intro P groups l Z ext z hP hg hT ht he hZ p hp
  have hs : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k := fun k =>
    ((hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd ht).2.2.1 k).2.2
  have hn := hP.n_pos
  obtain ⟨t1, r1, r2⟩ := room_z hT
  have hBT : (0 : ℤ) < 2 ^ l.bw * l.tt := by positivity
  have hk := kY_cast l
  have bd := fun (od im : Bool) (y j : ℕ) (hj : j < P.n) => abs_le.1 (Sg_bd hC hg hT ht hZ hp od im y hj)
  have xb : ∀ (im : Bool) (y j : ℕ), j < P.n → |part im (Yz l groups z p y j) + bY l groups p y| ≤ 2 * kY l := fun im y j hj => by
    rw [← X_eq hg.len hp im y j]
    obtain ⟨a1, a2⟩ := bd false im y j hj
    obtain ⟨b1, b2⟩ := bd true im y j hj
    exact abs_le.2 ⟨by linarith only [a1, b1], by linarith only [a2, b2]⟩
  have db : ∀ (im : Bool) (y t : ℕ), 0 ≤ part im (Yz l groups z p y (t % P.n)) + bY l groups p y + 2 * kY l ∧
      part im (Yz l groups z p y (t % P.n)) + bY l groups p y + 2 * kY l < 2 ^ P.F := fun im y t => by
    obtain ⟨a1, a2⟩ := abs_le.1 (xb im y (t % P.n) (Nat.mod_lt t hn))
    exact ⟨by linarith only [a1], by linarith only [a2, hk, r1, hBT]⟩
  have hy2 : IsPack P.F ((P.n + ext) + (P.n + ext)) (cT P l (kwOf groups) ext).y2 (fun _ => 2 * (kY l : ℤ)) := by
    have e : (cT P l (kwOf groups) ext).y2 = 2 * kY l * rep P.F ((P.n + ext) + (P.n + ext)) := by
      rw [← two_mul]
      exact congrArg (fun z : ℕ => 2 * kY l * z) (repS_eq P.F (2 * (P.n + ext)))
    rw [e]
    exact (const_pack hP.F_pos _ _).congr fun _ _ => by push_cast; ring
  have w0 : ∀ y : ℕ, IsPack P.F ((P.n + ext) + (P.n + ext)) (VV P l groups Z ext p false y + VV P l groups Z ext p true y)
      (fun t => if t < P.n + ext then part false (Yz l groups z p y (t % P.n)) + bY l groups p y + 2 * kY l
        else part true (Yz l groups z p y ((t - (P.n + ext)) % P.n)) + bY l groups p y + 2 * kY l) := fun y => by
    refine ((V_pack hC hP hg hT ht he hZ hp false y).add (V_pack hC hP hg hT ht he hZ hp true y)).congr fun t _ => ?_
    by_cases h : t < P.n + ext
    · simp only [if_pos h]
      rw [← X_eq hg.len hp]
      ring
    · simp only [if_neg h]
      rw [← X_eq hg.len hp]
      ring
  have w1 : ∀ y : ℕ, IsPack P.F ((P.n + ext) + (P.n + ext)) (VV P l groups Z ext p false y + (cT P l (kwOf groups) ext).y2 - VV P l groups Z ext p true y)
      (fun t => if t < P.n + ext then part false (Yz l groups z p (y + l.H) (t % P.n)) + bY l groups p (y + l.H) + 2 * kY l
        else part true (Yz l groups z p (y + l.H) ((t - (P.n + ext)) % P.n)) + bY l groups p (y + l.H) + 2 * kY l) := fun y => by
    refine (((V_pack hC hP hg hT ht he hZ hp false y).add hy2).sub (V_pack hC hP hg hT ht he hZ hp true y) fun t _ => ?_).congr fun t _ => ?_
    · by_cases h : t < P.n + ext
      · simp only [if_pos h]
        linarith only [(bd false false y (t % P.n) (Nat.mod_lt t hn)).1, (bd true false y (t % P.n) (Nat.mod_lt t hn)).2]
      · simp only [if_neg h]
        linarith only [(bd false true y ((t - (P.n + ext)) % P.n) (Nat.mod_lt _ hn)).1, (bd true true y ((t - (P.n + ext)) % P.n) (Nat.mod_lt _ hn)).2]
    · by_cases h : t < P.n + ext
      · simp only [if_pos h]
        rw [← X_eq hg.len hp, Sg_even hs, Sg_odd hs]
        ring
      · simp only [if_neg h]
        rw [← X_eq hg.len hp, Sg_even hs, Sg_odd hs]
        ring
  have h0 := fun y : ℕ => halves (w0 y) (fun t _ => db false y t) (fun t _ => db true y t)
  have h1 := fun y : ℕ => halves (w1 y) (fun t _ => db false (y + l.H) t) (fun t _ => db true (y + l.H) t)
  have hl : (cT P l (kwOf groups) ext).lowR = 2 ^ (P.F * (P.n + ext)) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * (P.n + ext)))
  have ere : (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).re = catP l.ld (P.F * (P.n + ext))
      ((List.range l.H).map (fun y => (VV P l groups Z ext p false y + VV P l groups Z ext p true y) &&& (2 ^ (P.F * (P.n + ext)) - 1)) ++
        (List.range l.H).map fun y => (VV P l groups Z ext p false y + (cT P l (kwOf groups) ext).y2 - VV P l groups Z ext p true y) &&& (2 ^ (P.F * (P.n + ext)) - 1)) := by
    rw [← hl]
    exact congrArg (catP l.ld (P.F * (P.n + ext))) (list_form
      (fun v : ℕ × ℕ => Nat.land (Nat.add v.1 v.2) (cT P l (kwOf groups) ext).lowR)
      (fun v : ℕ × ℕ => Nat.land (Nat.sub (Nat.add v.1 (cT P l (kwOf groups) ext).y2) v.2) (cT P l (kwOf groups) ext).lowR)
      (fun s : List SP × List SP => Prod.mk
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).ev) s.1 (cT P l (kwOf groups) ext).y1)
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).od) s.2 (cT P l (kwOf groups) ext).y1))
      (fun y : ℕ => Prod.mk
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ false (groups.getD p []) (slot0 groups p)))
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ true (groups.getD p []) (slot0 groups p)))) l.H)
  have eim : (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).im = catP l.ld (P.F * (P.n + ext))
      ((List.range l.H).map (fun y => (VV P l groups Z ext p false y + VV P l groups Z ext p true y) >>> (P.F * (P.n + ext))) ++
        (List.range l.H).map fun y => (VV P l groups Z ext p false y + (cT P l (kwOf groups) ext).y2 - VV P l groups Z ext p true y) >>> (P.F * (P.n + ext))) :=
    congrArg (catP l.ld (P.F * (P.n + ext))) (list_form
      (fun v : ℕ × ℕ => Nat.shiftRight (Nat.add v.1 v.2) (cT P l (kwOf groups) ext).fR)
      (fun v : ℕ × ℕ => Nat.shiftRight (Nat.sub (Nat.add v.1 (cT P l (kwOf groups) ext).y2) v.2) (cT P l (kwOf groups) ext).fR)
      (fun s : List SP × List SP => Prod.mk
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).ev) s.1 (cT P l (kwOf groups) ext).y1)
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).od) s.2 (cT P l (kwOf groups) ext).y1))
      (fun y : ℕ => Prod.mk
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ false (groups.getD p []) (slot0 groups p)))
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ true (groups.getD p []) (slot0 groups p)))) l.H)
  refine ⟨?_, ?_, fun y _ j hj => ⟨xb false y j hj, xb true y j hj⟩⟩
  · rw [ere]
    exact cat_two hT.ld _ _ (fun y t => (Yz l groups z p y (t % P.n)).1 + bY l groups p y + 2 * kY l) (fun y _ => (h0 y).1) (fun y _ => (h1 y).1)
  · rw [eim]
    exact cat_two hT.ld _ _ (fun y t => (Yz l groups z p y (t % P.n)).2 + bY l groups p y + 2 * kY l) (fun y _ => (h0 y).2) (fun y _ => (h1 y).2)
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.XPos
namespace E99Hoop.Slim.S18
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev
noncomputable section
namespace XPo
abbrev En : Type := ℕ × ℕ × List PairCert.Wave
def spG (od : Bool) (gs : List (List PairCert.Wave)) (p st : ℕ) : List En :=
  @List.rec (List PairCert.Wave) (fun _ => Nat → Nat → List (Prod Nat (Prod Nat (List PairCert.Wave)))) (fun _ _ => List.nil)
    (fun g _ ih p st => @Bool.rec (fun _ => List (Prod Nat (Prod Nat (List PairCert.Wave)))) (ih (Nat.succ p) (Nat.add st (lenL g)))
      (List.cons (Prod.mk p (Prod.mk st g)) (ih (Nat.succ p) (Nat.add st (lenL g))))
      (andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 (lenL g)))) gs p st
theorem splitP_eq (od : Bool) (gs : List (List PairCert.Wave)) : splitP od gs = spG od gs 0 0 := rfl
theorem andB_iff' {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
theorem par_iff (od : Bool) (k : ℕ) : (@Bool.rec (fun _ => Bool) (Nat.beq k 0) (Nat.beq k 1) od) = true ↔ k = od.toNat := by
  cases od
  · exact ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; rfl⟩
  · exact ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; rfl⟩
theorem spG_cons (od : Bool) (g : List PairCert.Wave) (gs : List (List PairCert.Wave)) (p st : ℕ) : spG od (g :: gs) p st =
    if p % 2 = od.toNat ∧ 1 ≤ g.length then (p, st, g) :: spG od gs (p + 1) (st + g.length) else spG od gs (p + 1) (st + g.length) := by
  have h0 : spG od (g :: gs) p st = @Bool.rec (fun _ => List En) (spG od gs (p + 1) (st + lenL g)) ((p, st, g) :: spG od gs (p + 1) (st + lenL g))
      (andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 (lenL g))) := rfl
  rw [h0, PackW.lenL_eq]
  by_cases h : p % 2 = od.toNat ∧ 1 ≤ g.length
  · have e : andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 g.length) = true :=
      andB_iff'.2 ⟨(par_iff od _).2 h.1, Nat.ble_eq_true_of_le h.2⟩
    rw [if_pos h]
    exact congrArg (fun b : Bool => @Bool.rec (fun _ => List En) (spG od gs (p + 1) (st + g.length)) ((p, st, g) :: spG od gs (p + 1) (st + g.length)) b) e
  · have e : andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 g.length) = false :=
      Bool.eq_false_iff.2 fun h' => h ⟨(par_iff od _).1 (andB_iff'.1 h').1, Nat.le_of_ble_eq_true (andB_iff'.1 h').2⟩
    rw [if_neg h]
    exact congrArg (fun b : Bool => @Bool.rec (fun _ => List En) (spG od gs (p + 1) (st + g.length)) ((p, st, g) :: spG od gs (p + 1) (st + g.length)) b) e
theorem spG_mem (od : Bool) (gs : List (List PairCert.Wave)) (p st : ℕ) (e : En) (he : e ∈ spG od gs p st) :
    ∃ i < gs.length, e = (p + i, st + ((gs.take i).map List.length).sum, gs.getD i []) := by
  induction gs generalizing p st with
  | nil =>
    have h : spG od [] p st = [] := rfl
    rw [h] at he
    exact absurd he List.not_mem_nil
  | cons g gs ih =>
    have h : e = (p, st, g) ∨ e ∈ spG od gs (p + 1) (st + g.length) := by
      rw [spG_cons] at he
      split_ifs at he
      · exact List.mem_cons.1 he
      · exact Or.inr he
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih _ _ h
      refine ⟨i + 1, by rw [List.length_cons]; omega, ?_⟩
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, ← Nat.add_assoc st, show p + 1 + i = p + (i + 1) by omega]
theorem spG_len (od : Bool) (gs : List (List PairCert.Wave)) (p st : ℕ) : (spG od gs p st).length ≤ gs.length := by
  induction gs generalizing p st with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    have h := ih (p + 1) (st + g.length)
    rw [spG_cons, List.length_cons]
    split_ifs
    · rw [List.length_cons]
      omega
    · omega
theorem spG_sum (od : Bool) (t : ℕ → ℤ) (gs : List (List PairCert.Wave)) (p st : ℕ) (ht : ∀ i < gs.length, (gs.getD i []).length = 0 → t (p + i) = 0) :
    ((spG od gs p st).map fun e : En => t e.1).sum = ∑ i ∈ Finset.range gs.length, if (p + i) % 2 = od.toNat then t (p + i) else 0 := by
  induction gs generalizing p st with
  | nil => rfl
  | cons g gs ih =>
    have ih' := ih (p + 1) (st + g.length) fun i hi h0 => by
      have h := ht (i + 1) (by rw [List.length_cons]; omega) (by rw [List.getD_cons_succ]; exact h0)
      rwa [show p + 1 + i = p + (i + 1) by omega]
    have e1 : (∑ i ∈ Finset.range gs.length, if (p + (i + 1)) % 2 = od.toNat then t (p + (i + 1)) else 0) =
        ((spG od gs (p + 1) (st + g.length)).map fun e : En => t e.1).sum := by
      rw [ih']
      exact Finset.sum_congr rfl fun i _ => by rw [show p + (i + 1) = p + 1 + i by omega]
    rw [spG_cons, List.length_cons, Finset.sum_range_succ', e1, show p + 0 = p from rfl]
    by_cases h1 : p % 2 = od.toNat
    · by_cases h2 : 1 ≤ g.length
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, List.map_cons, List.sum_cons]
        exact add_comm _ _
      · have h := ht 0 (by rw [List.length_cons]; omega) (by rw [List.getD_cons_zero]; omega)
        rw [Nat.add_zero] at h
        rw [if_neg fun h' => h2 h'.2, if_pos h1, h, add_zero]
    · rw [if_neg fun h' => h1 h'.1, if_neg h1, add_zero]
theorem splitP_mem {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) {od : Bool} {e : En} (he : e ∈ splitP od groups) :
    e.1 < 5 ∧ e.2.1 = slot0 groups e.1 ∧ e.2.2 = groups.getD e.1 [] := by
  obtain ⟨i, hi, rfl⟩ := spG_mem od groups 0 0 e he
  rw [h5] at hi
  refine ⟨by show 0 + i < 5; omega, ?_, ?_⟩
  · show 0 + ((groups.take i).map List.length).sum = ((groups.take (0 + i)).map List.length).sum
    rw [Nat.zero_add, Nat.zero_add]
  · show groups.getD i [] = groups.getD (0 + i) []
    rw [Nat.zero_add]
theorem splitP_even {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) (t : ℕ → ℤ) (ht : ∀ p < 5, (groups.getD p []).length = 0 → t p = 0) :
    ((splitP false groups).map fun e : En => t e.1).sum = t 0 + t 2 + t 4 := by
  rw [splitP_eq, spG_sum false t groups 0 0 fun i hi h => by rw [Nat.zero_add]; exact ht i (h5 ▸ hi) h, h5]
  simp [Finset.sum_range_succ]
theorem splitP_odd {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) (t : ℕ → ℤ) (ht : ∀ p < 5, (groups.getD p []).length = 0 → t p = 0) :
    ((splitP true groups).map fun e : En => t e.1).sum = t 1 + t 3 := by
  rw [splitP_eq, spG_sum true t groups 0 0 fun i hi h => by rw [Nat.zero_add]; exact ht i (h5 ▸ hi) h, h5]
  simp [Finset.sum_range_succ]
theorem splitP_head {groups : List (List PairCert.Wave)} (h : 1 ≤ (groups.getD 0 []).length) :
    ∃ (e₀ : En) (r : List En), splitP false groups = e₀ :: r ∧ e₀.1 = 0 ∧ ∀ e ∈ r, e.1 ≠ 0 := by
  cases groups with
  | nil => simp at h
  | cons g gs =>
    rw [List.getD_cons_zero] at h
    refine ⟨(0, 0, g), spG false gs (0 + 1) (0 + g.length), ?_, rfl, fun e he => ?_⟩
    · rw [splitP_eq, spG_cons, if_pos ⟨rfl, h⟩]
    · obtain ⟨i, -, rfl⟩ := spG_mem _ _ _ _ _ he
      show 0 + 1 + i ≠ 0
      omega
theorem sadd_pack {F M acc x : ℕ} {g A : ℕ → ℤ} (s : SI) (hg : IsPack F M acc g) (hx : IsPack F M x A) (h0 : ∀ D < M, 0 ≤ g D + s.z * A D) :
    IsPack F M (sadd acc s x) (fun D => g D + s.z * A D) := by
  obtain ⟨ng, v⟩ := s
  cases v with
  | zero =>
    have ez : SI.z ⟨ng, 0⟩ = 0 := by cases ng <;> rfl
    have e : sadd acc ⟨ng, 0⟩ x = acc := rfl
    rw [e]
    exact hg.congr fun D _ => by rw [ez, zero_mul, add_zero]
  | succ v =>
    cases ng with
    | false =>
      have ez : SI.z ⟨false, v + 1⟩ = ((v + 1 : ℕ) : ℤ) := rfl
      have e : sadd acc ⟨false, v + 1⟩ x = acc + (v + 1) * x := rfl
      rw [e]
      exact (hg.add (hx.smul (v + 1))).congr fun D _ => by rw [ez]
    | true =>
      have ez : SI.z ⟨true, v + 1⟩ = -((v + 1 : ℕ) : ℤ) := rfl
      have e : sadd acc ⟨true, v + 1⟩ x = acc - (v + 1) * x := rfl
      rw [e]
      refine (hg.sub (hx.smul (v + 1)) fun D hD => ?_).congr fun D _ => by rw [ez]; ring
      have h := h0 D hD
      rw [ez, neg_mul] at h
      linarith only [h]
theorem dotS_pack {F M : ℕ} {ι : Type} (ρ : ι → Pr) (σ : ι → SP) (A B m : ι → ℕ → ℤ) (l : List ι) (acc : ℕ) (g : ℕ → ℤ) (hg : IsPack F M acc g)
    (he : ∀ e ∈ l, IsPack F M (ρ e).re (A e) ∧ IsPack F M (ρ e).im (B e) ∧
      ∀ D < M, 0 ≤ m e D ∧ 0 ≤ m e D + (σ e).c.z * A e D ∧ 0 ≤ m e D + (σ e).c.z * A e D + (σ e).s.z * B e D)
    (hm : ∀ D < M, (l.map fun e : ι => m e D).sum ≤ g D) :
    IsPack F M (dotS (l.map ρ) (l.map σ) acc) (fun D => g D + (l.map fun e : ι => (σ e).c.z * A e D + (σ e).s.z * B e D).sum) := by
  induction l generalizing acc g with
  | nil => exact hg.congr fun D _ => by rw [List.map_nil, List.sum_nil, add_zero]
  | cons e l ih =>
    obtain ⟨pA, pB, pm⟩ := he e List.mem_cons_self
    have hr : ∀ D < M, 0 ≤ (l.map fun e : ι => m e D).sum := fun D hD => List.sum_nonneg fun x hx => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
      exact ((he e' (List.mem_cons_of_mem _ he')).2.2 D hD).1
    have hm' : ∀ D < M, m e D + (l.map fun e : ι => m e D).sum ≤ g D := fun D hD => by
      have h := hm D hD
      rwa [List.map_cons, List.sum_cons] at h
    have h1 := sadd_pack (σ e).c hg pA fun D hD => by
      have a1 := (pm D hD).2.1
      have a2 := hr D hD
      have a3 := hm' D hD
      linarith only [a1, a2, a3]
    have h2 := sadd_pack (σ e).s h1 pB fun D hD => by
      have a1 := (pm D hD).2.2
      have a2 := hr D hD
      have a3 := hm' D hD
      show 0 ≤ g D + (σ e).c.z * A e D + (σ e).s.z * B e D
      linarith only [a1, a2, a3]
    have h3 := ih _ _ h2 (fun e' he' => he e' (List.mem_cons_of_mem _ he')) fun D hD => by
      have a1 := (pm D hD).2.2
      have a3 := hm' D hD
      show _ ≤ g D + (σ e).c.z * A e D + (σ e).s.z * B e D
      linarith only [a1, a3]
    have e1 : dotS ((e :: l).map ρ) ((e :: l).map σ) acc = dotS (l.map ρ) (l.map σ) (sadd (sadd acc (σ e).c (ρ e).re) (σ e).s (ρ e).im) := rfl
    rw [e1]
    refine h3.congr fun D _ => ?_
    rw [List.map_cons, List.sum_cons]
    ring
theorem sum_le_len {ι : Type} (l : List ι) (f : ι → ℤ) (c : ℤ) (h : ∀ e ∈ l, f e ≤ c) : (l.map f).sum ≤ (l.length : ℤ) * c := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [h1, h2]
theorem sum_split {ι : Type} (l : List ι) (f g h : ι → ℤ) (H : ∀ e : ι, f e = g e + h e) : (l.map f).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih, H e]
    ring
theorem sum_const (ι : Type) (l : List ι) (c : ℤ) : (l.map fun _ : ι => c).sum = (l.length : ℤ) * c := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
theorem half {ι : Type} {F M acc₀ top : ℕ} (q : List ι) (ρ₀ ρ₁ : ι → Pr) (σ : ι → SP) (W Y₁ Y₂ : ι → ℕ → ℤ) (κ S G : ℤ)
    (h0 : IsPack F M acc₀ (fun _ => S)) (h1 : IsPack F M top (fun _ => G + S))
    (hρ : ∀ e ∈ q, IsPack F M (ρ₀ e).re (W e) ∧ IsPack F M (ρ₀ e).im (W e) ∧ IsPack F M (ρ₁ e).re (fun D => Y₁ e D + W e D) ∧
      IsPack F M (ρ₁ e).im (fun D => Y₂ e D + W e D))
    (hb : ∀ e ∈ q, ∀ D < M, (-(3 * κ) ≤ (σ e).c.z * W e D ∧ (σ e).c.z * W e D ≤ 3 * κ) ∧ (-(3 * κ) ≤ (σ e).s.z * W e D ∧ (σ e).s.z * W e D ≤ 3 * κ) ∧
      -κ ≤ (σ e).c.z * Y₁ e D ∧ -κ ≤ (σ e).s.z * Y₂ e D)
    (hκ : 0 ≤ κ) (hS : (q.length : ℤ) * (6 * κ) ≤ S) (hG : (q.length : ℤ) * (6 * κ) ≤ G) :
    IsPack F M (dotS (q.map ρ₁) (q.map σ) (top - dotS (q.map ρ₀) (q.map σ) acc₀))
      (fun D => G + (q.map fun e : ι => (σ e).c.z * Y₁ e D + (σ e).s.z * Y₂ e D).sum) := by
  have d0 := dotS_pack ρ₀ σ W W (fun _ _ => 6 * κ) q acc₀ _ h0
    (fun e he => ⟨(hρ e he).1, (hρ e he).2.1, fun D hD => by
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, -⟩ := hb e he D hD
      exact ⟨by linarith only [hκ], by linarith only [hκ, a1], by linarith only [a1, a3]⟩⟩)
    (fun D _ => by rw [sum_const]; exact hS)
  have hle : ∀ D < M, (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum ≤ (q.length : ℤ) * (6 * κ) := fun D hD =>
    sum_le_len q _ _ fun e he => by
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, -⟩ := hb e he D hD
      linarith only [a2, a4]
  have d1 := h1.sub d0 fun D hD => by
    have h := hle D hD
    show S + (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum ≤ G + S
    linarith only [h, hG]
  refine (dotS_pack ρ₁ σ (fun e D => Y₁ e D + W e D) (fun e D => Y₂ e D + W e D) (fun e D => 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D)) q _ _ d1
    (fun e he => ⟨(hρ e he).2.2.1, (hρ e he).2.2.2, fun D hD => ?_⟩) fun D _ => ?_).congr fun D _ => ?_
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hb e he D hD
    refine ⟨?_, ?_, ?_⟩
    · linarith only [a2, a4]
    · show 0 ≤ 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D) + (σ e).c.z * (Y₁ e D + W e D)
      rw [mul_add]
      linarith only [a4, a5, hκ]
    · show 0 ≤ 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D) + (σ e).c.z * (Y₁ e D + W e D) + (σ e).s.z * (Y₂ e D + W e D)
      rw [mul_add, mul_add]
      linarith only [a5, a6, hκ]
  · have h := sum_split q (fun _ : ι => 6 * κ) (fun e : ι => 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D)) (fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D)
      fun e => by ring
    rw [sum_const] at h
    show (q.map fun e : ι => 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D)).sum ≤ G + S - (S + (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum)
    linarith only [h, hG]
  · have h := sum_split q (fun e : ι => (σ e).c.z * (Y₁ e D + W e D) + (σ e).s.z * (Y₂ e D + W e D)) (fun e : ι => (σ e).c.z * Y₁ e D + (σ e).s.z * Y₂ e D)
      (fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D) fun e => by ring
    show G + S - (S + (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum) +
        (q.map fun e : ι => (σ e).c.z * (Y₁ e D + W e D) + (σ e).s.z * (Y₂ e D + W e D)).sum = _
    rw [h]
    ring
theorem pm {u v U V : ℤ} (hu : |u| ≤ U) (hv : |v| ≤ V) : -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have h : |u * v| ≤ U * V := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  exact abs_le.1 h
theorem sg_pm (w : PairCert.Wave) : w.sg = 1 ∨ w.sg = -1 := by
  unfold PairCert.Wave.sg
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem term_le {U t a b c s g : ℤ} (ha : |a| ≤ U) (hb : |b| ≤ U) (hc : |c| ≤ t) (hs : |s| ≤ t) (hg : g = 1 ∨ g = -1) :
    |a * c - g * b * s| ≤ 2 * (U * t) ∧ |b * c + g * a * s| ≤ 2 * (U * t) := by
  obtain ⟨p1, p2⟩ := pm ha hc
  obtain ⟨p3, p4⟩ := pm hb hs
  obtain ⟨p5, p6⟩ := pm hb hc
  obtain ⟨p7, p8⟩ := pm ha hs
  rcases hg with rfl | rfl
  · rw [one_mul, one_mul]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rw [neg_one_mul, neg_one_mul, neg_mul, neg_mul]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
theorem sum8 (N : ℕ) (f : ℕ → ℤ) (c : ℤ) (hN : N ≤ 8) (hc : 0 ≤ c) (h : ∀ i < N, |f i| ≤ c) : |∑ i ∈ Finset.range N, f i| ≤ 8 * c := by
  have h1 : ∀ k ≤ N, |∑ i ∈ Finset.range k, f i| ≤ (k : ℤ) * c := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a1 := ih (by omega)
      have a2 := h k (by omega)
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have hN' : (N : ℤ) ≤ 8 := by exact_mod_cast hN
  exact (h1 N le_rfl).trans (mul_le_mul_of_nonneg_right hN' hc)
theorem len_le (g : List PairCert.Wave) : g.length ≤ (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 0)).length +
    (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1)).length := by
  induction g with
  | nil => simp
  | cons w g ih =>
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h
    · have a1 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) = w :: g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) :=
        List.filter_cons_of_pos (by simp [h])
      have a2 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) = g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) :=
        List.filter_cons_of_neg (by simp [h])
      rw [a1, a2, List.length_cons, List.length_cons]
      omega
    · have a1 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) = g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) :=
        List.filter_cons_of_neg (by simp [h])
      have a2 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) = w :: g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) :=
        List.filter_cons_of_pos (by simp [h])
      rw [a1, a2, List.length_cons, List.length_cons]
      omega
theorem wn_le {groups : List (List PairCert.Wave)} (hG : GrpOK groups) {p : ℕ} (hp : p < 5) : waveNum groups p ≤ 8 := by
  have hl : p < groups.length := by rw [hG.len]; exact hp
  have hm : groups.getD p [] ∈ groups := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact List.getElem_mem hl
  have h1 := len_le (groups.getD p [])
  have h2 := hG.even _ hm
  have h3 := hG.odd _ hm
  unfold waveNum
  omega
theorem kY_cast (l : LP) : ((kY l : ℕ) : ℤ) = 16 * (2 ^ l.bw * (l.tt : ℤ)) := by
  unfold kY
  push_cast
  ring
theorem yz_le {n : ℕ} {l : LP} {groups : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hG : GrpOK groups)
    (hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt)
    (hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw) {p j : ℕ} (hp : p < 5) (hj : j < n)
    (y : ℕ) : |(Yz l groups z p y j).1| ≤ kY l ∧ |(Yz l groups z p y j).2| ≤ kY l := by
  have hU : ∀ i < waveNum groups p, |(z p i j).1| ≤ 2 ^ l.bw ∧ |(z p i j).2| ≤ 2 ^ l.bw := fun i hi =>
    ⟨abs_le.2 ⟨(hz p hp i hi j hj false).1, (hz p hp i hi j hj false).2.le⟩, abs_le.2 ⟨(hz p hp i hi j hj true).1, (hz p hp i hi j hj true).2.le⟩⟩
  have h0 : (0 : ℤ) ≤ 2 * (2 ^ l.bw * (l.tt : ℤ)) := by positivity
  have key : ∀ i < waveNum groups p, _ := fun i hi =>
    term_le (hU i hi).1 (hU i hi).2 (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).1 (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).2
      (sg_pm ((groups.getD p []).getD i ⟨0, true⟩))
  have a1 := sum8 (waveNum groups p) _ _ (wn_le hG hp) h0 fun i hi => (key i hi).1
  have a2 := sum8 (waveNum groups p) _ _ (wn_le hG hp) h0 fun i hi => (key i hi).2
  rw [kY_cast]
  exact ⟨le_trans a1 (le_of_eq (by ring)), le_trans a2 (le_of_eq (by ring))⟩
theorem bY_le {l : LP} {groups : List (List PairCert.Wave)} (hG : GrpOK groups) (hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt)
    {p : ℕ} (hp : p < 5) (y : ℕ) : |bY l groups p y| ≤ kY l := by
  have h0 : (0 : ℤ) ≤ 2 * (1 * (l.tt : ℤ)) := by positivity
  have key : ∀ i < waveNum groups p, |ctN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y) +
      ((groups.getD p []).getD i ⟨0, true⟩).sg * snN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y)| ≤ 2 * (1 * (l.tt : ℤ)) := fun i _ => by
    have h := (term_le (U := 1) (a := 1) (b := 1) (by simp) (by simp) (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).1
      (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).2 (sg_pm ((groups.getD p []).getD i ⟨0, true⟩))).2
    rwa [one_mul, mul_one] at h
  have a1 := sum8 (waveNum groups p) _ _ (wn_le hG hp) h0 key
  have hp2 : (0 : ℤ) ≤ 2 ^ l.bw := by positivity
  rw [kY_cast]
  unfold bY
  rw [abs_mul, abs_of_nonneg hp2]
  exact (mul_le_mul_of_nonneg_left a1 hp2).trans (le_of_eq (by ring))
def tx (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j p : ℕ) : ℤ :=
  (Yz l groups z p y j).1 * ctN l.tt (2 * l.H) (p * x) - 1 * (Yz l groups z p y j).2 * snN l.tt (2 * l.H) (p * x)
theorem Vz_tx (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j : ℕ) :
    Vz l groups z x y j = tx l groups z x y j 0 + tx l groups z x y j 1 + tx l groups z x y j 2 + tx l groups z x y j 3 + tx l groups z x y j 4 := by
  have h : Vz l groups z x y j = ∑ p ∈ Finset.range 5, tx l groups z x y j p := rfl
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
theorem tx_empty (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j p : ℕ) (h : (groups.getD p []).length = 0) :
    tx l groups z x y j p = 0 := by
  have h1 : waveNum groups p = 0 := h
  have h2 : Yz l groups z p y j = (0, 0) := by
    unfold Yz Yint
    rw [h1, Finset.sum_range_zero, Finset.sum_range_zero]
  unfold tx
  rw [h2]
  ring
theorem tx_le {n : ℕ} {l : LP} {groups : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hG : GrpOK groups)
    (hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt)
    (hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw) {p j : ℕ} (hp : p < 5) (hj : j < n)
    (x y : ℕ) : -(2 * ((kY l : ℤ) * l.tt)) ≤ tx l groups z x y j p ∧ tx l groups z x y j p ≤ 2 * ((kY l : ℤ) * l.tt) := by
  obtain ⟨h1, h2⟩ := yz_le hG hcs hz hp hj y
  obtain ⟨a1, a2⟩ := pm h1 (hcs (p * x)).1
  obtain ⟨a3, a4⟩ := pm h2 (hcs (p * x)).2
  unfold tx
  rw [one_mul]
  constructor <;> linarith only [a1, a2, a3, a4]
theorem flip5 (f : ℕ → ℤ) (H : ℕ) (hf : ∀ k : ℕ, f (k + H) = -f k) (x : ℕ) : f (0 * (x + H)) = f (0 * x) ∧ f (1 * (x + H)) = -f (1 * x) ∧
    f (2 * (x + H)) = f (2 * x) ∧ f (3 * (x + H)) = -f (3 * x) ∧ f (4 * (x + H)) = f (4 * x) := by
  refine ⟨by rw [Nat.zero_mul, Nat.zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [show 1 * (x + H) = 1 * x + H by ring, hf]
  · rw [show 2 * (x + H) = 2 * x + H + H by ring, hf, hf, neg_neg]
  · rw [show 3 * (x + H) = 3 * x + H + H + H by ring, hf, hf, hf, neg_neg]
  · rw [show 4 * (x + H) = 4 * x + H + H + H + H by ring, hf, hf, hf, hf, neg_neg, neg_neg]
theorem Vz_flip (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ)
    (hf : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k) (x y j : ℕ) :
    Vz l groups z (x + l.H) y j = tx l groups z x y j 0 - tx l groups z x y j 1 + tx l groups z x y j 2 - tx l groups z x y j 3 + tx l groups z x y j 4 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := flip5 (ctN l.tt (2 * l.H)) l.H (fun k => (hf k).1) x
  obtain ⟨s0, s1, s2, s3, s4⟩ := flip5 (snN l.tt (2 * l.H)) l.H (fun k => (hf k).2) x
  rw [Vz_tx]
  unfold tx
  rw [c0, c1, c2, c3, c4, s0, s1, s2, s3, s4]
  ring
def gdL (P : Par) (l : LP) (q : List En) : List GD :=
  mapL (fun g : En => gdOf (Nat.mul P.F (Nat.mul P.c P.nc)) l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) g.2.2 g.2.1) q
def sX (l : LP) (x : ℕ) (q : List En) : List SP := scX (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) x q
def sc1 (l : LP) (x : ℕ) (e : En) : SP :=
  SP.mk (nthL (SI.mk false 0) (cosL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.1 x) (Nat.mul 2 l.H)))
    (flipS true (nthL (SI.mk false 0) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.1 x) (Nat.mul 2 l.H))))
def Z0 (P : Par) (l : LP) (groups : List (List PairCert.Wave)) : ℕ := Nat.mul (Nat.pow 2 l.bw) (conW P (kwOf groups)).d2
def bi (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext x : ℕ) (q : List En) : ℕ :=
  dotS (mapL (groupZ (cT P l (kwOf groups) ext) (Z0 P l groups)) (gdL P l q)) (sX l x q) (Nat.mul (Nat.pow 2 (Nat.sub P.F 2)) (cT P l (kwOf groups) ext).one)
def vE (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext e0 Z a x : ℕ) : ℕ :=
  dotS (addH (cT P l (kwOf groups) ext) a (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP false groups)))) (sX l x (splitP false groups))
    (Nat.sub (Nat.mul e0 (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP false groups)))
def vO (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext Z x : ℕ) : ℕ :=
  dotS (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP true groups))) (sX l x (splitP true groups))
    (Nat.sub (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub P.F 3))) (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP true groups)))
theorem mapL_two {α β : Type} (f : α → β) (g : ℕ → α) (n : ℕ) : mapL f (mapL g (iota 0 n)) = (List.range n).map fun x : ℕ => f (g x) := by
  rw [mapL_eq, mapL_eq, List.map_map, iota_eq, ← List.range_eq_range']
  rfl
theorem posL_list (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext e0 Z a : ℕ) :
    posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a = (List.range l.H).map fun x : ℕ =>
      ((vE P l groups ext e0 Z a x + vO P l groups ext Z x, vE P l groups ext e0 Z a x + (cT P l (kwOf groups) ext).x2 - vO P l groups ext Z x) : ℕ × ℕ) := by
  have h : posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a =
      mapL (fun x : XD => (fun v : Prod Nat Nat => Prod.mk (Nat.add v.1 v.2) (Nat.sub (Nat.add v.1 (cT P l (kwOf groups) ext).x2) v.2))
          (sumX (addH (cT P l (kwOf groups) ext) a (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP false groups))))
            (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP true groups))) x))
        (mapL (fun x : ℕ => XD.mk (sX l x (splitP false groups)) (sX l x (splitP true groups))
            (Nat.sub (Nat.mul e0 (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP false groups)))
            (Nat.sub (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub P.F 3))) (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP true groups)))) (iota 0 l.H)) := rfl
  exact h.trans (mapL_two _ _ _)
theorem rows_eq {P : Par} {l : LP} {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) (C : ConT) (Z : ℕ) (od : Bool) :
    mapL (groupZ C Z) (gdL P l (splitP od groups)) = (splitP od groups).map fun e : En => groupZ C Z (gdP P l groups e.1) := by
  unfold gdL
  rw [mapL_eq, mapL_eq, List.map_map]
  refine List.map_congr_left fun e he => ?_
  obtain ⟨-, h1, h2⟩ := splitP_mem h5 he
  show groupZ C Z (gdOf _ _ _ _ e.2.2 e.2.1) = groupZ C Z (gdOf _ _ _ _ (groups.getD e.1 []) (slot0 groups e.1))
  rw [h1, h2]
theorem sX_eq (l : LP) (x : ℕ) (q : List En) : sX l x q = q.map (sc1 l x) := mapL_eq _ _
theorem flip_z (s : SI) : (flipS true s).z = -s.z := by
  obtain ⟨ng, v⟩ := s
  cases ng
  · rfl
  · exact (neg_neg _).symm
theorem cT_one (P : Par) (l : LP) (kw ext : ℕ) : (cT P l kw ext).one = rep P.F (2 * l.H * (P.n + ext)) := repS_eq _ _
theorem cT_x2 (P : Par) (l : LP) (kw ext : ℕ) : (cT P l kw ext).x2 = 2 ^ (P.F - 2) * rep P.F (2 * l.H * (P.n + ext)) :=
  congrArg (fun k : ℕ => 2 ^ (P.F - 2) * k) (repS_eq P.F (2 * l.H * (P.n + ext)))
theorem zero_holds {P : Par} (hP : P.Good) (l : LP) (groups : List (List PairCert.Wave)) : ZHolds P l groups (Z0 P l groups) (fun _ _ _ => (0, 0)) := by
  constructor
  · have h := const_pack hP.F_pos (2 * kwOf groups * P.n) (2 ^ l.bw)
    have e : Z0 P l groups = 2 ^ l.bw * rep P.F (2 * kwOf groups * P.n) := congrArg (fun k : ℕ => 2 ^ l.bw * k) (conW_d2 P (kwOf groups))
    rw [e]
    refine h.congr fun D _ => ?_
    unfold wd part
    push_cast
    split_ifs <;> simp
  · intro p _ i _ j _ im
    have h2 : (0 : ℤ) < 2 ^ l.bw := by positivity
    have h3 : part im ((0 : ℤ), (0 : ℤ)) = 0 := by cases im <;> rfl
    show -2 ^ l.bw ≤ part im ((0 : ℤ), (0 : ℤ)) ∧ part im ((0 : ℤ), (0 : ℤ)) < 2 ^ l.bw
    rw [h3]
    exact ⟨by linarith only [h2], h2⟩
theorem Yz_zero (l : LP) (groups : List (List PairCert.Wave)) (p y j : ℕ) : Yz l groups (fun _ _ _ => (0, 0)) p y j = (0, 0) := by
  unfold Yz Yint
  simp
theorem side_run (hC : CsStmt) (hGr : GroupStmt) {P : Par} {groups : List (List PairCert.Wave)} {l : LP} {ext : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hP : P.Good) (hG : GrpOK groups)
    (hT : TransRoom P l) (hext : ext ≤ P.n)
    (hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw)
    (od : Bool) (x : ℕ) (ρ₁ : En → Pr) (α : ℕ → ℤ) (hα : ∀ p : ℕ, 0 ≤ ctN l.tt (2 * l.H) (p * x) * α p)
    (hρ : ∀ e ∈ splitP od groups,
      IsPack P.F (2 * l.H * (P.n + ext)) (ρ₁ e).re (fun D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).1 + α e.1 +
        (bY l groups e.1 (D / (P.n + ext)) + 2 * kY l)) ∧
      IsPack P.F (2 * l.H * (P.n + ext)) (ρ₁ e).im (fun D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).2 +
        (bY l groups e.1 (D / (P.n + ext)) + 2 * kY l)))
    (top : ℕ) (G : ℤ) (hκ : 32 * ((kY l : ℤ) * l.tt) ≤ G) (hκ2 : 32 * ((kY l : ℤ) * l.tt) ≤ 2 ^ (P.F - 2))
    (htop : IsPack P.F (2 * l.H * (P.n + ext)) top (fun _ => G + 2 ^ (P.F - 2))) :
    IsPack P.F (2 * l.H * (P.n + ext)) (dotS ((splitP od groups).map ρ₁) (sX l x (splitP od groups)) (top - bi P l groups ext x (splitP od groups)))
      (fun D => G + ((splitP od groups).map fun e : En =>
        tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) e.1 + ctN l.tt (2 * l.H) (e.1 * x) * α e.1).sum) := by
  obtain ⟨-, -, hk, hn⟩ := hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd hT.tt_hi
  have hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt := fun k => ⟨(hk k).1, (hk k).2.1⟩
  have hF := hP.F_pos
  have hκ0 : 0 ≤ (kY l : ℤ) * l.tt := by positivity
  have hlen : ((splitP od groups).length : ℤ) ≤ 5 := by
    have h := spG_len od groups 0 0
    rw [hG.len] at h
    exact_mod_cast h
  have hl6 := mul_le_mul_of_nonneg_right hlen (by linarith only [hκ0] : 0 ≤ 6 * ((kY l : ℤ) * l.tt))
  have hc : ∀ e : En, (sc1 l x e).c.z = ctN l.tt (2 * l.H) (e.1 * x) := fun e => (hn (e.1 * x)).1
  have hs : ∀ e : En, (sc1 l x e).s.z = -snN l.tt (2 * l.H) (e.1 * x) := fun e => (flip_z _).trans (congrArg Neg.neg (hn (e.1 * x)).2)
  have h0 : IsPack P.F (2 * l.H * (P.n + ext)) (Nat.mul (Nat.pow 2 (Nat.sub P.F 2)) (cT P l (kwOf groups) ext).one) (fun _ => (2 : ℤ) ^ (P.F - 2)) := by
    rw [cT_one]
    exact (const_pack hF _ (2 ^ (P.F - 2))).congr fun D _ => by push_cast; rfl
  unfold bi
  rw [rows_eq hG.len, sX_eq]
  refine (half (splitP od groups) (fun e : En => groupZ (cT P l (kwOf groups) ext) (Z0 P l groups) (gdP P l groups e.1)) ρ₁ (sc1 l x)
    (fun e D => bY l groups e.1 (D / (P.n + ext)) + 2 * kY l) (fun e D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).1 + α e.1)
    (fun e D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).2) ((kY l : ℤ) * l.tt) (2 ^ (P.F - 2)) G h0 htop (fun e he => ?_) (fun e he D _ => ?_) hκ0
    (by linarith only [hl6, hκ2, hκ0]) (by linarith only [hl6, hκ, hκ0])).congr fun D _ => ?_
  · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
    obtain ⟨a1, a2, -⟩ := hGr P groups l (Z0 P l groups) ext _ hP hG hT hT.tt_hi hext (zero_holds hP l groups) e.1 hp
    refine ⟨a1.congr fun D _ => ?_, a2.congr fun D _ => ?_, (hρ e he).1, (hρ e he).2⟩
    · rw [Yz_zero, zero_add]
    · rw [Yz_zero, zero_add]
  · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
    have hj : D % (P.n + ext) % P.n < P.n := Nat.mod_lt _ hP.n_pos
    obtain ⟨y1, y2⟩ := yz_le hG hcs hz hp hj (D / (P.n + ext))
    have hb := abs_le.1 (bY_le hG hcs hp (D / (P.n + ext)))
    have hW : |bY l groups e.1 (D / (P.n + ext)) + 2 * (kY l : ℤ)| ≤ 3 * (kY l : ℤ) := abs_le.2 ⟨by linarith only [hb.1, hb.2], by linarith only [hb.1, hb.2]⟩
    have hs' : |-snN l.tt (2 * l.H) (e.1 * x)| ≤ l.tt := by rw [abs_neg]; exact (hcs _).2
    obtain ⟨b1, b2⟩ := pm (hcs (e.1 * x)).1 hW
    obtain ⟨b3, b4⟩ := pm hs' hW
    obtain ⟨b5, -⟩ := pm (hcs (e.1 * x)).1 y1
    obtain ⟨b6, -⟩ := pm hs' y2
    have b7 := hα e.1
    have e1 : (l.tt : ℤ) * (3 * (kY l : ℤ)) = 3 * ((kY l : ℤ) * l.tt) := by ring
    have e2 : (l.tt : ℤ) * (kY l : ℤ) = (kY l : ℤ) * l.tt := mul_comm _ _
    rw [e1] at b1 b2 b3 b4
    rw [e2] at b5 b6
    rw [hc, hs]
    refine ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ?_, b6⟩
    rw [mul_add]
    linarith only [b5, b7]
  · refine congrArg (fun k : ℤ => G + k) (congrArg List.sum (List.map_congr_left fun e _ => ?_))
    rw [hc, hs]
    unfold tx
    ring
def rA (C : ConT) (a : ℕ) (ρ : En → Pr) (e : En) : Pr := if e.1 = 0 then Pr.mk (Nat.add (ρ e).re (Nat.mul a C.one)) (ρ e).im else ρ e
theorem addH_map (C : ConT) (a : ℕ) (ρ : En → Pr) {groups : List (List PairCert.Wave)} (h : 1 ≤ (groups.getD 0 []).length) :
    addH C a ((splitP false groups).map ρ) = (splitP false groups).map (rA C a ρ) := by
  obtain ⟨e₀, r, hq, h0, hr⟩ := splitP_head h
  have e1 : r.map ρ = r.map (rA C a ρ) := List.map_congr_left fun e he => (if_neg (hr e he)).symm
  have e2 : rA C a ρ e₀ = Pr.mk (Nat.add (ρ e₀).re (Nat.mul a C.one)) (ρ e₀).im := if_pos h0
  rw [hq, List.map_cons, List.map_cons, e2, ← e1]
  rfl
end XPo
open XPo
theorem xStmt (hC : CsStmt) (hGr : GroupStmt) : XStmt := by
  intro P groups l Z a ext e0 z hP hG hT hext he0 he1 ha hZ
  obtain ⟨c0, -, hk, -⟩ := hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd hT.tt_hi
  have hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt := fun k => ⟨(hk k).1, (hk k).2.1⟩
  have hz := hZ.2
  have hF := hP.F_pos
  have hn := hP.n_pos
  have hF4 := hT.F_lo
  have p3 : (2 : ℤ) ^ (P.F - 3) = 2 * 2 ^ (P.F - 4) := by rw [show P.F - 3 = P.F - 4 + 1 by omega, pow_succ]; ring
  have p2 : (2 : ℤ) ^ (P.F - 2) = 4 * 2 ^ (P.F - 4) := by rw [show P.F - 2 = P.F - 4 + 2 by omega, pow_add]; ring
  have hroom : 16 * ((kY l : ℤ) * l.tt) ≤ 2 ^ (P.F - 4) := by
    have h : ((2 ^ (l.bw + 12) * l.tt ^ 2 : ℕ) : ℤ) ≤ ((2 ^ P.F : ℕ) : ℤ) := by exact_mod_cast hT.room
    have h2 : (2 : ℤ) ^ P.F = 16 * 2 ^ (P.F - 4) := by
      conv_lhs => rw [show P.F = P.F - 4 + 4 by omega]
      rw [pow_add]
      ring
    push_cast at h
    rw [h2] at h
    have h3 : (2 : ℤ) ^ (l.bw + 12) * (l.tt : ℤ) ^ 2 = 256 * ((kY l : ℤ) * l.tt) := by
      rw [kY_cast]
      ring
    rw [h3] at h
    linarith only [h]
  have hκ0 : 0 ≤ (kY l : ℤ) * l.tt := by positivity
  have he0' : 3 * (2 : ℤ) ^ (P.F - 3) ≤ (e0 : ℤ) := by exact_mod_cast he0
  have hgt : ∀ (x y j p : ℕ), p < 5 → j < P.n → -(2 * ((kY l : ℤ) * l.tt)) ≤ tx l groups z x y j p ∧ tx l groups z x y j p ≤ 2 * ((kY l : ℤ) * l.tt) :=
    fun x y j p hp hj => tx_le hG hcs hz hp hj x y
  refine ⟨fun x _ y _ j hj => ?_, by rw [posL_list, List.length_map, List.length_range], fun x hx => ?_⟩
  · rw [Vz_tx]
    obtain ⟨a0, b0⟩ := hgt x y j 0 (by norm_num) hj
    obtain ⟨a1, b1⟩ := hgt x y j 1 (by norm_num) hj
    obtain ⟨a2, b2⟩ := hgt x y j 2 (by norm_num) hj
    obtain ⟨a3, b3⟩ := hgt x y j 3 (by norm_num) hj
    obtain ⟨a4, b4⟩ := hgt x y j 4 (by norm_num) hj
    exact abs_le.2 ⟨by linarith only [a0, a1, a2, a3, a4, hroom, hκ0], by linarith only [b0, b1, b2, b3, b4, hroom, hκ0]⟩
  have hgrp := hGr P groups l Z ext z hP hG hT hT.tt_hi hext hZ
  have hone : ∀ k : ℕ, IsPack P.F (2 * l.H * (P.n + ext)) (Nat.mul k (cT P l (kwOf groups) ext).one) (fun _ => (k : ℤ)) := fun k => by
    rw [cT_one]
    exact const_pack hF _ k
  have hE : IsPack P.F (2 * l.H * (P.n + ext)) (vE P l groups ext e0 Z a x) (fun D => (e0 : ℤ) - 2 ^ (P.F - 2) +
      (tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 0 + tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 2 +
        tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 4 + l.tt * a)) := by
    unfold vE
    rw [rows_eq hG.len, addH_map _ _ _ hG.first]
    have hα : ∀ p : ℕ, ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0) = if p = 0 then (l.tt : ℤ) * a else 0 := by
      intro p
      by_cases h : p = 0
      · rw [if_pos h, if_pos h, h, Nat.zero_mul, c0]
      · rw [if_neg h, if_neg h, mul_zero]
    refine (side_run hC hGr hP hG hT hext hz false x _ (fun p : ℕ => if p = 0 then (a : ℤ) else 0) (fun p => ?_) (fun e he => ?_)
      (Nat.mul e0 (cT P l (kwOf groups) ext).one) ((e0 : ℤ) - 2 ^ (P.F - 2)) (by linarith only [he0', p2, p3, hroom]) (by linarith only [p2, hroom, hκ0])
      ((hone e0).congr fun D _ => by ring)).congr fun D _ => ?_
    · show 0 ≤ ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0)
      rw [hα]
      split_ifs
      · positivity
      · exact le_rfl
    · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
      obtain ⟨g1, g2, -⟩ := hgrp e.1 hp
      by_cases h : e.1 = 0
      · have e2 : rA (cT P l (kwOf groups) ext) a (fun e : En => groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups e.1)) e = _ := if_pos h
        rw [e2]
        refine ⟨(g1.add (hone a)).congr fun D _ => ?_, g2.congr fun D _ => ?_⟩
        · rw [if_pos h]
          ring
        · ring
      · have e2 : rA (cT P l (kwOf groups) ext) a (fun e : En => groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups e.1)) e = _ := if_neg h
        rw [e2]
        refine ⟨g1.congr fun D _ => ?_, g2.congr fun D _ => ?_⟩
        · rw [if_neg h]
          ring
        · ring
    · refine congrArg (fun k : ℤ => (e0 : ℤ) - 2 ^ (P.F - 2) + k) ?_
      refine (splitP_even hG.len (fun p : ℕ => tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) p + ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0))
        fun p _ h => ?_).trans ?_
      · have hp0 : p ≠ 0 := by
          rintro rfl
          have h1 := hG.first
          omega
        show tx l groups z x _ _ p + ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0) = 0
        rw [tx_empty l groups z x _ _ p h, if_neg hp0, mul_zero, add_zero]
      · show tx l groups z x _ _ 0 + ctN l.tt (2 * l.H) (0 * x) * (if 0 = 0 then (a : ℤ) else 0) + (tx l groups z x _ _ 2 + ctN l.tt (2 * l.H) (2 * x) * (if 2 = 0 then (a : ℤ) else 0)) +
          (tx l groups z x _ _ 4 + ctN l.tt (2 * l.H) (4 * x) * (if 4 = 0 then (a : ℤ) else 0)) = _
        rw [hα, hα, hα, if_pos rfl, if_neg (by norm_num), if_neg (by norm_num)]
        ring
  have hO : IsPack P.F (2 * l.H * (P.n + ext)) (vO P l groups ext Z x) (fun D => 2 ^ (P.F - 3) +
      (tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 1 + tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 3)) := by
    unfold vO
    rw [rows_eq hG.len]
    refine (side_run hC hGr hP hG hT hext hz true x _ (fun _ : ℕ => 0) (fun p => by rw [mul_zero]) (fun e he => ?_)
      (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub P.F 3))) (cT P l (kwOf groups) ext).one) (2 ^ (P.F - 3)) (by linarith only [p3, hroom]) (by linarith only [p2, hroom, hκ0])
      ((hone (3 * 2 ^ (P.F - 3))).congr fun D _ => ?_)).congr fun D _ => ?_
    · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
      obtain ⟨g1, g2, -⟩ := hgrp e.1 hp
      exact ⟨g1.congr fun D _ => by ring, g2.congr fun D _ => by ring⟩
    · push_cast
      linarith only [p2, p3]
    · refine congrArg (fun k : ℤ => (2 : ℤ) ^ (P.F - 3) + k) ?_
      refine (splitP_odd hG.len (fun p : ℕ => tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) p + ctN l.tt (2 * l.H) (p * x) * 0) fun p _ h => ?_).trans ?_
      · show tx l groups z x _ _ p + ctN l.tt (2 * l.H) (p * x) * 0 = 0
        rw [tx_empty l groups z x _ _ p h, mul_zero, add_zero]
      · show tx l groups z x _ _ 1 + ctN l.tt (2 * l.H) (1 * x) * 0 + (tx l groups z x _ _ 3 + ctN l.tt (2 * l.H) (3 * x) * 0) = _
        ring
  have hx2 : IsPack P.F (2 * l.H * (P.n + ext)) (cT P l (kwOf groups) ext).x2 (fun _ => (2 : ℤ) ^ (P.F - 2)) := by
    rw [cT_x2]
    exact (const_pack hF _ (2 ^ (P.F - 2))).congr fun D _ => by push_cast; rfl
  rw [posL_list, PackW.getD_range_map _ _ _ _ hx]
  constructor
  · refine (hE.add hO).congr fun D _ => ?_
    rw [Vz_tx]
    linarith only [p2, p3]
  · refine ((hE.add hx2).sub hO fun D _ => ?_).congr fun D _ => ?_
    · have hj : D % (P.n + ext) % P.n < P.n := Nat.mod_lt _ hn
      obtain ⟨a0, -⟩ := hgt x (D / (P.n + ext)) _ 0 (by norm_num) hj
      obtain ⟨-, b1⟩ := hgt x (D / (P.n + ext)) _ 1 (by norm_num) hj
      obtain ⟨a2, -⟩ := hgt x (D / (P.n + ext)) _ 2 (by norm_num) hj
      obtain ⟨-, b3⟩ := hgt x (D / (P.n + ext)) _ 3 (by norm_num) hj
      obtain ⟨a4, -⟩ := hgt x (D / (P.n + ext)) _ 4 (by norm_num) hj
      have h7 : (0 : ℤ) ≤ (l.tt : ℤ) * a := by positivity
      linarith only [a0, b1, a2, b3, a4, h7, he0', p2, p3, hroom, hκ0]
    · rw [Vz_flip l groups z (fun k => ⟨(hk k).2.2.1, (hk k).2.2.2⟩)]
      linarith only [p2, p3]
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.W4.LitE
namespace E99Hoop.Slim.W4.E
open E99Hoop.Slim.S02.Lev
def cE8 : List SI := [
  SI.mk false 1692316757157826965942948114456120168664005170385536610844262253657964150232715452765790691751471641772386098686765111973638196637369307370149958434150186552,
  SI.mk false 1692316757157826965942948114456120168664005170385536610844262253657964150232715452765790691751471641772386098686765111973638196637369307370149958434150186552,
  SI.mk true 5216003908951935438334990997448462544720561007524622034045593999229386355653549335239119545941125142811075658193710320380508491357750898820794850188472558132435332583458888788266784952135576675677187707452308104594079196125229997536058529090056840962667213172974074211204728829382310053520835016,
  SI.mk false 5216003908951935438334990997448462544720561007524622034045593999229386355653549335239119545941125142811075658193710320380508491357750898817410216674156930423122937185999482391348803679513460586750348256059594832341080545000422452033633868593631321568396525445973243939048706865161251787777277496,
  SI.mk false 10076498762767385001813691363737322921842695227045315362390457542206509862111554639970135749456254522958691248999038463553203336859164190774042234837800986135434915617500739763586226251702035311472493580464369665798555966966706775120968893724715166983169965372737365956823310457700465616648961592,
  SI.mk true 10076498762767385001813691363737322921842695227045315362390457542206509862111554639970135749456254522958691248999038463553203336859164190770657601323485435307564173879234511198130844354160972490684493082057405236026524148659548469255721946256142120821011881563335953424261278545273186536967340488,
  SI.mk true 14250299810082481716345079304802293997955421076827795309655302378746944669088388230025026093241769192153037238112834426681698951563636428783552944833972785432760138085500222535548726009109259524662960085765977322591008213097461090119356742362371683456219141159173747642823104439270626234453688776,
  SI.mk false 14250299810082481716345079304802293997955421076827795309655302378746944669088388230025026093241769192153037238112834426681698951563636428780168311319657356905447912918947956895269804132016475241516244653484839489277231842374428380394880551739174624440527088413832883359362997398452716611215326776]
end E99Hoop.Slim.W4.E
end

section -- E99Hoop.Slim.W4.LitG
namespace E99Hoop.Slim.W4
open E99Hoop.Slim.S02.Lev
def cosC : List SI := [⟨false, 0x1f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e380000001f8e00000007e38⟩,
  ⟨false, 0x1e7ac0000006d4f000000165000000003f1c000000082abfffffffffffffffff7d53ffffffc0e3ffffffe9affffffff92b0ffffffe1853ffffff81c7ffffffe1853ffffff92b0ffffffe9affffffffc0e3fffffff7d540000000000000000082ac0000003f1c000000165000000006d4f0000001e7ac0000007e38⟩,
  ⟨false, 0x1b53c0000003f1bfffffffffffffffffc0e3ffffffe4ac3ffffff81c7ffffffe4ac3ffffffc0e4000000000000000003f1c0000001b53c0000007e380000001b53c0000003f1bfffffffffffffffffc0e3ffffffe4ac3ffffff81c7ffffffe4ac3ffffffc0e4000000000000000003f1c0000001b53c0000007e38⟩,
  ⟨false, 0x164ffffffffffffffffffe9affffffff81c7ffffffe9b000000000000000000165000000007e38000000164ffffffffffffffffffe9affffffff81c7ffffffe9b000000000000000000165000000007e38000000164ffffffffffffffffffe9affffffff81c7ffffffe9b000000000000000000165000000007e38⟩]
def sinC : List SI := [⟨false, 0x0⟩,
  ⟨true, 0x82ac0000003f1c000000165000000006d4f0000001e7ac0000007e380000001e7ac0000006d4f000000165000000003f1c000000082abfffffffffffffffff7d53ffffffc0e3ffffffe9affffffff92b0ffffffe1853ffffff81c7ffffffe1853ffffff92b0ffffffe9affffffffc0e3fffffff7d540000000000⟩,
  ⟨true, 0xfc700000006d4f0000001f8e00000006d4f0000000fc6ffffffffffffffffff038fffffff92b0ffffffe071fffffff92b0fffffff039000000000000000000fc700000006d4f0000001f8e00000006d4f0000000fc6ffffffffffffffffff038fffffff92b0ffffffe071fffffff92b0fffffff03900000000000⟩,
  ⟨true, 0x165000000007e38000000164ffffffffffffffffffe9affffffff81c7ffffffe9b000000000000000000165000000007e38000000164ffffffffffffffffffe9affffffff81c7ffffffe9b000000000000000000165000000007e38000000164ffffffffffffffffffe9affffffff81c7ffffffe9b000000000000⟩]
end E99Hoop.Slim.W4
end

section -- E99Hoop.Slim.W4.PackZ
namespace E99Hoop.Slim.W4
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
set_option maxRecDepth 100000 in
def pz (w n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range n, f i * 2 ^ (w * i)
set_option maxRecDepth 100000 in
theorem pz_congr {w n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) : pz w n f = pz w n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
set_option maxRecDepth 100000 in
theorem pz_add (w n : ℕ) (f g : ℕ → ℤ) : pz w n (fun i => f i + g i) = pz w n f + pz w n g := by
  simp only [pz, add_mul, Finset.sum_add_distrib]
set_option maxRecDepth 100000 in
theorem pz_sub (w n : ℕ) (f g : ℕ → ℤ) : pz w n (fun i => f i - g i) = pz w n f - pz w n g := by
  simp only [pz, sub_mul, Finset.sum_sub_distrib]
set_option maxRecDepth 100000 in
theorem pz_smul (w n : ℕ) (a : ℤ) (f : ℕ → ℤ) : pz w n (fun i => a * f i) = a * pz w n f := by
  simp only [pz, Finset.mul_sum, mul_assoc]
set_option maxRecDepth 100000 in
theorem pz_const {w : ℕ} (hw : 0 < w) (n : ℕ) (a : ℤ) : pz w n (fun _ => a) = a * rep w n := by
  have h := rep_pack hw n
  unfold IsPack at h
  rw [h, pz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
set_option maxRecDepth 100000 in
theorem rep_mul {w : ℕ} (hw : 0 < w) (n : ℕ) : (rep w n : ℤ) * (2 ^ w - 1) = 2 ^ (w * n) - 1 := by
  have h := rep_pack hw n
  unfold IsPack at h
  have h2 := geom_sum_mul ((2 : ℤ) ^ w) n
  rw [h, pow_mul, ← h2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by show (1 : ℤ) * _ = _; rw [one_mul, pow_mul]
set_option maxRecDepth 100000 in
theorem abs_pz_le {w : ℕ} (hw : 0 < w) {n : ℕ} {f : ℕ → ℤ} {M : ℤ} (h : ∀ i < n, |f i| ≤ M) : |pz w n f| ≤ M * rep w n := by
  rw [← pz_const hw n M, pz, pz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (w * i))]
  exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range.1 hi)) (by positivity)
set_option maxRecDepth 100000 in
theorem pz_nest (F : ℕ) {k : ℕ} (hk : 0 < k) (c : ℕ) (f g : ℕ → ℤ) :
    pz (k * F) c f * pz F k g = pz F (k * c) (fun D => f (D / k) * g (D % k)) := by
  rw [pz, pz, pz, sum_range_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, show F * (k * j + i) = k * F * j + F * i by ring, pow_add]
  ring
set_option maxRecDepth 100000 in
theorem pz_list (w n : ℕ) {α : Type} (T : List α) (h : α → ℕ → ℤ) : (T.map fun t => pz w n (h t)).sum = pz w n fun D => (T.map fun t => h t D).sum := by
  induction T with
  | nil => simp [pz]
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← pz_add]
set_option maxRecDepth 100000 in
theorem list_mul_sum {α : Type} (c : ℤ) (T : List α) (h : α → ℤ) : (T.map fun t => c * h t).sum = c * (T.map h).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
set_option maxRecDepth 100000 in
theorem rep40 (N : ℕ) : (rep 40 N : ℤ) * 1099511627775 = 2 ^ (40 * N) - 1 := by
  have h := rep_mul (w := 40) (by norm_num) N
  norm_num at h ⊢
  exact h
set_option maxRecDepth 100000 in
theorem abs_pz40 {N : ℕ} {w : ℕ → ℤ} (h : ∀ D < N, |w D| < 2 ^ 40) : |pz 40 N w| < 2 ^ (40 * N) := by
  have h1 := abs_pz_le (w := 40) (by norm_num) (M := 2 ^ 40 - 1) fun D hD => Int.le_sub_one_of_lt (h D hD)
  have h2 := rep40 N
  have h3 : ((2 : ℤ) ^ 40 - 1) * rep 40 N = 2 ^ (40 * N) - 1 := by rw [← h2]; ring
  linarith
set_option maxRecDepth 100000 in
theorem SIabs (s : SI) : |s.z| = (s.v : ℤ) := by
  rcases s with ⟨_ | _, v⟩ <;> simp [SI.z, abs_neg]
set_option maxRecDepth 100000 in
theorem negS_z (s : SI) : (negS s).z = -s.z := by
  rcases s with ⟨_ | _, v⟩ <;> simp [negS, notB, SI.z]
set_option maxRecDepth 100000 in
theorem negS_v (s : SI) : (negS s).v = s.v := rfl
set_option maxRecDepth 100000 in
theorem mapL_iota_getD (g : ℕ → ℕ) {i : ℕ} (hi : i < 24) : (mapL g (iota 0 24)).getD i 0 = g i := by
  interval_cases i <;> rfl
set_option maxRecDepth 100000 in
theorem mapL_iota_len (g : ℕ → ℕ) : (mapL g (iota 0 24)).length = 24 := rfl
set_option maxRecDepth 100000 in
theorem catL_pz (l : List ℕ) : ((catL 40 l : ℕ) : ℤ) = pz 40 l.length (fun i => (l.getD i 0 : ℤ)) := by
  have h := catL_pack (w := 40) (c := 1) (f := fun i => ((l.getD i 0 : ℕ) : ℤ)) l fun z _ => by simp [IsPack]
  simpa [IsPack, pz] using h
set_option maxRecDepth 100000 in
theorem numC_z (f : ℕ → SI) (k : ℕ) : (numC f k).z = pz 40 24 (fun y => (f y).z) * 2 ^ k := by
  have e : ((posN f : ℕ) : ℤ) - ((negN f : ℕ) : ℤ) = pz 40 24 (fun y => (f y).z) := by
    rw [posN, negN, catL_pz, catL_pz, mapL_iota_len, mapL_iota_len, ← pz_sub]
    refine pz_congr fun y hy => ?_
    rw [mapL_iota_getD _ hy, mapL_iota_getD _ hy]
    cases h : (f y).ng <;> simp [SI.z, h]
  rw [← e]
  by_cases hb : negN f ≤ posN f
  · have hb' : Nat.ble (negN f) (posN f) = true := Nat.ble_eq_true_of_le hb
    have h1 : numC f k = SI.mk false (Nat.shiftLeft (Nat.sub (posN f) (negN f)) k) := by unfold numC; beta_reduce; rw [hb']
    rw [h1]
    show (((posN f - negN f) <<< k : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_sub hb, Nat.cast_pow, Nat.cast_ofNat]
  · have hb' : Nat.ble (negN f) (posN f) = false := by
      rcases h : Nat.ble (negN f) (posN f) with _ | _
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) hb
    have h1 : numC f k = SI.mk true (Nat.shiftLeft (Nat.sub (negN f) (posN f)) k) := by unfold numC; beta_reduce; rw [hb']
    rw [h1]
    show -((((negN f - posN f) <<< k : ℕ) : ℤ)) = _
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
    ring
set_option maxRecDepth 100000 in
theorem stepT_int {Z : ℕ} {t : Te} {acc : ℕ} (h : Nat.land Z t.m * t.c.v ≤ acc) :
    ((stepT Z t acc : ℕ) : ℤ) = acc + ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z := by
  obtain ⟨m, ⟨ng, v⟩⟩ := t
  cases v with
  | zero => cases ng <;> simp [stepT, SI.z]
  | succ v =>
    cases ng
    · show ((acc + Nat.land Z m * (v + 1) : ℕ) : ℤ) = _
      simp [SI.z]
    · show ((acc - Nat.land Z m * (v + 1) : ℕ) : ℤ) = _
      rw [Nat.cast_sub h]
      simp only [SI.z, if_true, Nat.cast_mul]
      ring
set_option maxRecDepth 100000 in
theorem accT_int {Z B : ℕ} : ∀ (T : List Te) (acc : ℕ), (∀ t ∈ T, Nat.land Z t.m * t.c.v ≤ B) → T.length * B ≤ acc →
    ((accT Z T acc : ℕ) : ℤ) = acc + (T.map fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z).sum ∧ acc ≤ accT Z T acc + T.length * B
  | [], acc, _, _ => by simp [accT]
  | t :: T, acc, h, hl => by
    have ht := h t List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul] at hl
    have hs := stepT_int (Z := Z) (t := t) (acc := acc) (ht.trans (by omega))
    have hb : Nat.land Z t.m * t.c.v ≤ B := ht
    have hz : |((Nat.land Z t.m : ℕ) : ℤ) * t.c.z| ≤ (B : ℤ) := by
      rw [abs_mul, SIabs, abs_of_nonneg (by positivity)]
      exact_mod_cast hb
    have hz' := abs_le.1 hz
    have h1 : T.length * B ≤ stepT Z t acc := by
      have : ((T.length * B : ℕ) : ℤ) ≤ ((stepT Z t acc : ℕ) : ℤ) := by
        rw [hs]; push_cast
        have : ((T.length * B + B : ℕ) : ℤ) ≤ acc := by exact_mod_cast hl
        push_cast at this; linarith
      exact_mod_cast this
    have ih := accT_int T (stepT Z t acc) (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) h1
    have e : accT Z (t :: T) acc = accT Z T (stepT Z t acc) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [ih.1, hs, List.map_cons, List.sum_cons]; ring
    · have h2 := ih.2
      have h3 : (acc : ℤ) ≤ ((stepT Z t acc : ℕ) : ℤ) + B := by rw [hs]; linarith [hz'.1]
      have h4 : acc ≤ stepT Z t acc + B := by exact_mod_cast h3
      simp only [List.length_cons, Nat.succ_mul]
      omega
set_option maxRecDepth 100000 in
theorem land_slot {n k x : ℕ} (hn : 0 < n) {u : ℕ → ℤ} (hx : IsPack 32 (30 * n) x u) (h0 : ∀ i < 30 * n, 0 ≤ u i) (h1 : ∀ i < 30 * n, u i < 2 ^ 32) (hk : k < 30) :
    ((Nat.land x (Nat.shiftLeft (cnOf n).m0 (Nat.mul 32 k)) : ℕ) : ℤ) = 2 ^ (32 * k) * pz 960 n (fun j => u (30 * j + k)) := by
  have e : Nat.land x (Nat.shiftLeft (cnOf n).m0 (Nat.mul 32 k)) = 2 ^ (32 * k) * ((x >>> (32 * k)) &&& ((2 ^ 32 - 1) * rep (30 * 32) n)) := by
    show x &&& ((4294967295 * repS 960 n) <<< (32 * k)) = _
    rw [repS_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ (32 * k)), LPack.and_shift]
    norm_num
  have h2 := hx.drop h0 h1 k
  have h3 := h2.pick (k := 30) (s := 0) (m := 32) (c := n) (by norm_num) (by norm_num) (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega) (by norm_num)
    (fun i hi => by simpa using h1 (k + 30 * i) (by omega))
  rw [Nat.shiftRight_zero] at h3
  unfold IsPack at h3
  rw [e, Nat.cast_mul, h3, Nat.cast_pow, Nat.cast_ofNat, pz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show u (k + 30 * i) / 2 ^ 0 * _ = _
  rw [pow_zero, Int.ediv_one, add_comm k (30 * i)]
set_option maxRecDepth 100000 in
theorem teOf_m (m0 : ℕ) (t : Tb) : (teOf m0 t).m = Nat.shiftLeft m0 (Nat.mul 32 t.k) := by simp only [teOf]
set_option maxRecDepth 100000 in
theorem teOf_c (m0 : ℕ) (t : Tb) : (teOf m0 t).c = numC t.f (Nat.sub 960 (Nat.mul 32 t.k)) := by simp only [teOf]
set_option maxRecDepth 100000 in
theorem te_val {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (30 * n) x u) (h0 : ∀ i < 30 * n, 0 ≤ u i) (h1 : ∀ i < 30 * n, u i < 2 ^ 32) {t : Tb}
    (hk : t.k < 30) : ((Nat.land x (teOf (cnOf n).m0 t).m : ℕ) : ℤ) * (teOf (cnOf n).m0 t).c.z =
      2 ^ 960 * pz 40 (24 * n) (fun D => u (30 * (D / 24) + t.k) * (t.f (D % 24)).z) := by
  rw [teOf_m, teOf_c, land_slot hn hx h0 h1 hk, numC_z, Nat.sub_eq, Nat.mul_eq]
  have h := pz_nest 40 (k := 24) (by norm_num) n (fun j => u (30 * j + t.k)) (fun y => (t.f y).z)
  rw [show 24 * 40 = 960 from rfl] at h
  rw [← h, show (2 : ℤ) ^ 960 = 2 ^ (32 * t.k) * 2 ^ (960 - 32 * t.k) by rw [← pow_add]; congr 1; omega]
  ring
set_option maxRecDepth 100000 in
theorem te_le {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (30 * n) x u) (h0 : ∀ i < 30 * n, 0 ≤ u i) (h1 : ∀ i < 30 * n, u i < 2 ^ 22) {t : Tb}
    (hk : t.k < 30) (hf : ∀ y, |(t.f y).z| ≤ 2 ^ 15) :
    Nat.land x (teOf (cnOf n).m0 t).m * (teOf (cnOf n).m0 t).c.v ≤ 2 ^ 960 * (2 ^ 37 * rep 40 (24 * n)) := by
  have h := te_val hn hx h0 (fun i hi => (h1 i hi).trans (by norm_num)) hk
  have h2 : (((Nat.land x (teOf (cnOf n).m0 t).m * (teOf (cnOf n).m0 t).c.v : ℕ)) : ℤ) = |((Nat.land x (teOf (cnOf n).m0 t).m : ℕ) : ℤ) * (teOf (cnOf n).m0 t).c.z| := by
    rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul]
  have h3 : |pz 40 (24 * n) (fun D => u (30 * (D / 24) + t.k) * (t.f (D % 24)).z)| ≤ 2 ^ 37 * rep 40 (24 * n) := by
    refine abs_pz_le (by norm_num) fun D hD => ?_
    have hD' : 30 * (D / 24) + t.k < 30 * n := by omega
    rw [abs_mul, abs_of_nonneg (h0 _ hD')]
    calc u (30 * (D / 24) + t.k) * |(t.f (D % 24)).z| ≤ 2 ^ 22 * 2 ^ 15 :=
          mul_le_mul (h1 _ hD').le (hf _) (abs_nonneg _) (by positivity)
      _ = 2 ^ 37 := by norm_num
  have h4 : (((Nat.land x (teOf (cnOf n).m0 t).m * (teOf (cnOf n).m0 t).c.v : ℕ)) : ℤ) ≤ ((2 ^ 960 * (2 ^ 37 * rep 40 (24 * n)) : ℕ) : ℤ) := by
    rw [h2, h, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 960)]
    push_cast
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast h4
set_option maxRecDepth 100000 in
def rv (d : ℕ → ℕ → ℤ) (T : List Tb) (D : ℕ) : ℤ := (T.map fun t : Tb => d t.k (D / 24) * (t.f (D % 24)).z).sum
variable {n Z : ℕ} {d : ℕ → ℕ → ℤ} {T : List Tb}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rowT_val (hn : 0 < n) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21)) (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30) (hf : ∀ t ∈ T, ∀ y, |(t.f y).z| ≤ 2 ^ 15) :
    ((rowT (cnOf n) Z T : ℕ) : ℤ) = 2 ^ 960 * (64 * 2 ^ (40 * (24 * n)) + pz 40 (24 * n) (fun D => 2 ^ 39 + 2 ^ 17 + rv d T D)) := by
  set N := 24 * n with hN
  set R := rep 40 N with hR
  have hR2 := rep40 N
  rw [← hR] at hR2
  set B := 2 ^ 960 * (2 ^ 37 * R) with hB
  have hz0 : ∀ i < 30 * n, 0 ≤ d (i % 30) (i / 30) + 2 ^ 21 ∧ d (i % 30) (i / 30) + 2 ^ 21 < 2 ^ 22 := fun i hi => by
    have := hd (i % 30) (Nat.mod_lt _ (by norm_num)) (i / 30) (by omega)
    constructor <;> linarith [this.1, this.2]
  have hzb : IsPack 32 (30 * n) (cnOf n).zb (fun _ => 2 ^ 21) := by
    have h := const_pack (w := 32) (by norm_num) (30 * n) (2 ^ 21)
    have e : (cnOf n).zb = 2 ^ 21 * rep 32 (30 * n) := by
      show Nat.mul 2097152 (repS 32 (Nat.mul 30 n)) = _
      rw [repS_eq]; rfl
    rw [e]; exact_mod_cast h
  have ha0 : ((cnOf n).a0 : ℤ) = 2 ^ 960 * (64 * 2 ^ (40 * N) + (2 ^ 39 + 2 ^ 17) * R) := by
    have e : (cnOf n).a0 = (64 * 2 ^ (960 * n) + 549755944960 * rep 40 (24 * n)) * 2 ^ 960 := by
      show Nat.shiftLeft (Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 960 n))) (Nat.mul 549755944960 (repS 40 (Nat.mul 24 n)))) 960 = _
      rw [repS_eq]
      show ((64 * (1 <<< (960 * n)) + 549755944960 * rep 40 (24 * n)) <<< 960 : ℕ) = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    rw [e]; push_cast
    rw [show 40 * N = 960 * n by rw [hN]; ring, hR, hN]; ring
  have hB32 : 32 * B ≤ (cnOf n).a0 := by
    have h1 : (32 * 2 ^ 37 * R : ℤ) ≤ 64 * 2 ^ (40 * N) + (2 ^ 39 + 2 ^ 17) * R := by nlinarith [hR2]
    have h2 : ((32 * B : ℕ) : ℤ) ≤ ((cnOf n).a0 : ℤ) := by
      rw [ha0, hB]; push_cast
      calc 32 * (2 ^ 960 * (2 ^ 37 * (R : ℤ))) = 2 ^ 960 * (32 * 2 ^ 37 * R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact_mod_cast h2
  have hneg : ∀ t ∈ T.map negT, t.k < 30 ∧ ∀ y, |(t.f y).z| ≤ 2 ^ 15 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact ⟨hk s hs, fun y => by show |(negS (s.f y)).z| ≤ _; rw [negS_z, abs_neg]; exact hf s hs y⟩
  have h1 := accT_int (Z := (cnOf n).zb) (B := B) ((T.map negT).map (teOf (cnOf n).m0)) (cnOf n).a0 (fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_le hn hzb (fun _ _ => by positivity) (fun _ _ => by norm_num) (hneg s hs).1 (hneg s hs).2)
    (by simp only [List.length_map]; calc T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
      _ ≤ (cnOf n).a0 := by omega)
  set acc1 := accT (cnOf n).zb ((T.map negT).map (teOf (cnOf n).m0)) (cnOf n).a0 with hacc1
  have h2 := accT_int (Z := Z) (B := B) (T.map (teOf (cnOf n).m0)) acc1 (fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_le hn hZ (fun i hi => (hz0 i hi).1) (fun i hi => (hz0 i hi).2) (hk s hs) (hf s hs))
    (by
      have h3 := h1.2
      simp only [List.length_map] at h3 ⊢
      have h4 : T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
      omega)
  have e : rowT (cnOf n) Z T = accT Z (T.map (teOf (cnOf n).m0)) acc1 := by
    unfold rowT
    rw [mapL_eq, mapL_eq, mapL_eq]
  rw [e, h2.1, h1.1, ha0]
  have hs1 : ((T.map negT).map (teOf (cnOf n).m0)).map (fun t => ((Nat.land (cnOf n).zb t.m : ℕ) : ℤ) * t.c.z) =
      T.map fun t => 2 ^ 960 * pz 40 N (fun D => -(2 ^ 21 * (t.f (D % 24)).z)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have h3 : ((Nat.land (cnOf n).zb (teOf (cnOf n).m0 (negT t)).m : ℕ) : ℤ) * (teOf (cnOf n).m0 (negT t)).c.z =
        2 ^ 960 * pz 40 (24 * n) (fun D => 2 ^ 21 * ((negT t).f (D % 24)).z) :=
      te_val hn hzb (fun _ _ => by positivity) (fun _ _ => by norm_num) (hneg _ (List.mem_map_of_mem ht)).1
    have key : pz 40 (24 * n) (fun D => 2 ^ 21 * ((negT t).f (D % 24)).z) = pz 40 N (fun D => -(2 ^ 21 * (t.f (D % 24)).z)) := pz_congr fun D _ => by
      show 2 ^ 21 * (negS (t.f (D % 24))).z = _
      rw [negS_z]; ring
    simp only [Function.comp_apply]
    rw [h3, key]
  have hs2 : (T.map (teOf (cnOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z) =
      T.map fun t => 2 ^ 960 * pz 40 N (fun D => (d t.k (D / 24) + 2 ^ 21) * (t.f (D % 24)).z) := by
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have h3 : ((Nat.land Z (teOf (cnOf n).m0 t).m : ℕ) : ℤ) * (teOf (cnOf n).m0 t).c.z =
        2 ^ 960 * pz 40 (24 * n) (fun D => (d ((30 * (D / 24) + t.k) % 30) ((30 * (D / 24) + t.k) / 30) + 2 ^ 21) * (t.f (D % 24)).z) :=
      te_val hn hZ (fun i hi => (hz0 i hi).1) (fun i hi => (hz0 i hi).2.trans (by norm_num)) (hk t ht)
    have key : pz 40 (24 * n) (fun D => (d ((30 * (D / 24) + t.k) % 30) ((30 * (D / 24) + t.k) / 30) + 2 ^ 21) * (t.f (D % 24)).z) =
        pz 40 N (fun D => (d t.k (D / 24) + 2 ^ 21) * (t.f (D % 24)).z) := pz_congr fun D hD => by
      have e1 : (30 * (D / 24) + t.k) % 30 = t.k := by have := hk t ht; omega
      have e2 : (30 * (D / 24) + t.k) / 30 = D / 24 := by have := hk t ht; omega
      rw [e1, e2]
    simp only [Function.comp_apply]
    rw [h3, key]
  rw [hs1, hs2, list_mul_sum, list_mul_sum, pz_list, pz_list]
  have hc := pz_const (w := 40) (by norm_num) N (2 ^ 39 + 2 ^ 17)
  rw [← hR] at hc
  have hsum : pz 40 N (fun D => (T.map fun t => -(2 ^ 21 * (t.f (D % 24)).z)).sum) + pz 40 N (fun D => (T.map fun t => (d t.k (D / 24) + 2 ^ 21) * (t.f (D % 24)).z).sum) =
      pz 40 N (rv d T) := by
    rw [← pz_add]
    refine pz_congr fun D _ => ?_
    rw [rv, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    ring
  rw [pz_add, hc]
  linear_combination 2 ^ 960 * hsum
set_option maxRecDepth 100000 in
theorem cutT_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℤ} (hr : ∀ D < 24 * n, |r D| ≤ 2 ^ 39 - 2 ^ 21)
    (hx : (x : ℤ) = 2 ^ 960 * (64 * 2 ^ (40 * (24 * n)) + pz 40 (24 * n) (fun D => 2 ^ 39 + 2 ^ 17 + r D))) :
    ((cutT (cnOf n) g x : ℕ) : ℤ) = g * 2 ^ (40 * (24 * n)) + pz 40 (24 * n) (fun D => (r D + 2 ^ 17) / 2 ^ 18) := by
  set N := 24 * n with hN
  have hR2 := rep40 N
  set e : ℕ → ℤ := fun D => if D < N then 2 ^ 39 + 2 ^ 17 + r D else 64 with he
  have he0 : ∀ D < N + 1, 0 ≤ e D ∧ e D < 2 ^ 40 := fun D hD => by
    by_cases h : D < N
    · have := abs_le.1 (hr D h)
      simp only [he, if_pos h]
      constructor <;> linarith [this.1, this.2]
    · simp only [he, if_neg h]; norm_num
  have hY : pz 40 (N + 1) e = 64 * 2 ^ (40 * N) + pz 40 N (fun D => 2 ^ 39 + 2 ^ 17 + r D) := by
    rw [pz, Finset.sum_range_succ, ← pz, add_comm]
    congr 1
    · simp only [he, lt_irrefl, if_false]
    · exact pz_congr fun D hD => by simp only [he, if_pos hD]
  have hY0 : 0 ≤ pz 40 (N + 1) e := Finset.sum_nonneg fun i hi => mul_nonneg (he0 i (Finset.mem_range.1 hi)).1 (by positivity)
  obtain ⟨Y, hYn⟩ := Int.eq_ofNat_of_zero_le hY0
  have hxY : x = 2 ^ 960 * Y := by
    have : (x : ℤ) = ((2 ^ 960 * Y : ℕ) : ℤ) := by rw [hx, ← hY, hYn]; push_cast; rfl
    exact_mod_cast this
  have hYp : IsPack 40 (N + 1) Y e := hYn.symm
  have hm := hYp.mask (s := 18) (m := 22) (by norm_num) (fun i hi => (he0 i hi).1) (fun i hi => (he0 i hi).2) (by norm_num) (fun i hi => (he0 i hi).2)
  have hsh : x >>> 978 = Y >>> 18 := by
    rw [hxY, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 978 = 2 ^ 960 * 2 ^ 18 by rw [← pow_add],
      Nat.mul_div_mul_left _ _ (by positivity)]
  have hml : (cnOf n).ml = (2 ^ 22 - 1) * rep 40 (N + 1) := by
    show Nat.mul 4194303 (repS 40 (Nat.succ (Nat.mul 24 n))) = _
    rw [repS_eq]; rfl
  have hR3 : ((2097152 * rep 40 N : ℕ) : ℤ) ≤ ((g * 2 ^ (40 * N) : ℕ) : ℤ) := by
    push_cast
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    nlinarith [hR2, (by positivity : (0 : ℤ) < 2 ^ (40 * N)), (by positivity : (0 : ℤ) ≤ rep 40 N)]
  have hkf : (((cnOf n).kf g : ℕ) : ℤ) = g * 2 ^ (40 * N) - 2 ^ 21 * rep 40 N := by
    have e1 : (cnOf n).kf g = g * 2 ^ (40 * N) - 2097152 * rep 40 N := by
      show Nat.sub (Nat.mul g (Nat.shiftLeft 1 (Nat.mul 960 n))) (Nat.mul 2097152 (repS 40 (Nat.mul 24 n))) = _
      rw [repS_eq, show 40 * N = 960 * n by rw [hN]; ring, hN]
      show g * (1 <<< (960 * n)) - 2097152 * rep 40 (24 * n) = _
      rw [Nat.shiftLeft_eq, one_mul]
    rw [e1, Nat.cast_sub (by exact_mod_cast hR3)]
    push_cast; ring
  have e1 : cutT (cnOf n) g x = ((Y >>> 18) &&& ((2 ^ 22 - 1) * rep 40 (N + 1))) + (cnOf n).kf g := by
    show ((x >>> 978) &&& (cnOf n).ml) + (cnOf n).kf g = _
    rw [hsh, hml]
  have hc := pz_const (w := 40) (by norm_num) N (2 ^ 21)
  rw [e1, Nat.cast_add, hkf]
  unfold IsPack at hm
  rw [hm, ← pz, pz, Finset.sum_range_succ, ← pz]
  have e2 : pz 40 N (fun i => e i / 2 ^ 18) = pz 40 N (fun D => (r D + 2 ^ 17) / 2 ^ 18) + pz 40 N (fun _ => 2 ^ 21) := by
    rw [← pz_add]
    refine pz_congr fun D hD => ?_
    simp only [he, if_pos hD]
    rw [show (2 : ℤ) ^ 39 + 2 ^ 17 + r D = r D + 2 ^ 17 + 2 ^ 21 * 2 ^ 18 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
  have e3 : e N / 2 ^ 18 = 0 := by simp only [he, lt_irrefl, if_false]; norm_num
  rw [e2, e3, hc]
  ring
end E99Hoop.Slim.W4
end

section -- E99Hoop.Slim.W6.CovZ
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.W6
open E99Hoop.Slim.S04
noncomputable section
structure Zn where
  a₀ : ℕ
  a₁ : ℕ
  u₀ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
  M : ℕ
def Zn.Ok (Φ : R2d → R2d → ℝ) (z : Zn) : Prop :=
  ∀ p q y t m₀ m₁ : ℝ, ang z.a₀ ≤ p → p < q → q ≤ ang z.a₁ → ang z.u₀ ≤ y → y ≤ ang z.u₁ → ang z.v₀ ≤ t → t ≤ ang z.v₁ → 3 * q + y + t ≤ π / 2 →
    Tree_.RClaim Φ p y t m₀ → Tree_.RClaim Φ q y t m₁ → ∀ x : ℝ, p ≤ x → x ≤ q →
    Tree_.RClaim Φ x y t (((q - x) * m₀ + (x - p) * m₁) / (q - p) - (z.M : ℝ) / 64 * ((x - p) * (q - x)) / 2)
def Zn.Known (Φ : R2d → R2d → ℝ) (z : Zn) : Prop := Cov Φ z.a₀ z.a₁ z.u₀ z.u₁ z.v₀ z.v₁
inductive ZT where
  | o : ZT
  | g (i : Nat) : ZT
  | q (i k : Nat) : ZT
  | c (k : Nat) : ZT
  | a (x : Nat) (l r : ZT) : ZT
  | u (x : Nat) (l r : ZT) : ZT
  | v (x : Nat) (l r : ZT) : ZT
def inZ (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) (f : Nat → Bool) (L : List Zn) : Nat → Bool :=
  @List.rec Zn (fun _ => Nat → Bool) (fun _ => false)
    (fun z _ ih i => @Nat.rec (fun _ => Bool)
      (andB (andB (andB (Nat.ble z.a₀ a₀) (Nat.ble a₁ z.a₁)) (andB (andB (Nat.ble z.u₀ u₀) (Nat.ble u₁ z.u₁)) (andB (Nat.ble z.v₀ v₀) (Nat.ble v₁ z.v₁)))) (f z.M))
      (fun j _ => ih j) i) L
def lossZ (d M : Nat) : Nat := cmN (Nat.mul 34270 M) 1000000 (Nat.mul (Nat.mul d d) 16384)
def stripZ (Z : List Zn) (S : Cov_.RT) (i k a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (andB (Nat.ble k 128) (andB (Nat.ble (Nat.succ a₀) a₁) (Nat.ble (Nat.add (Nat.add (Nat.mul 3 a₁) u₁) v₁) 3145728)))
    (inZ a₀ a₁ u₀ u₁ v₀ v₁ (fun M : Nat => letN (lossZ (Nat.sub a₁ a₀) M) (fun A : Nat =>
      andB (Cov_.hasT S a₀ u₀ u₁ v₀ v₁ (cmN (Nat.mul k k) 4096 A)) (Cov_.hasT S a₁ u₀ u₁ v₀ v₁ (cmN (Nat.mul (Nat.sub 128 k) (Nat.sub 128 k)) 4096 A)))) Z i)
def covZ (K : LConst) (Z G : List Zn) (S : Cov_.RT) (T : ZT) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @ZT.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun a₀ _ u₀ _ v₀ v₁ => outB a₀ u₀ v₀ v₁)
    (fun i a₀ a₁ u₀ u₁ v₀ v₁ => inZ a₀ a₁ u₀ u₁ v₀ v₁ (fun _ => true) G i)
    (fun i k => stripZ Z S i k)
    (fun k => Cov_.stripQ K S k)
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ x u₀ u₁ v₀ v₁) (ir x a₁ u₀ u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ x v₀ v₁) (ir a₀ a₁ x u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ u₁ v₀ x) (ir a₀ a₁ u₀ u₁ x v₁)) T
section right
open Tree_
variable {Φ : R2d → R2d → ℝ}
theorem inZ_ok {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} {f : ℕ → Bool} : ∀ (L : List Zn) (i : ℕ), inZ a₀ a₁ u₀ u₁ v₀ v₁ f L i = true →
    ∃ z ∈ L, ((z.a₀ ≤ a₀ ∧ a₁ ≤ z.a₁) ∧ (z.u₀ ≤ u₀ ∧ u₁ ≤ z.u₁) ∧ z.v₀ ≤ v₀ ∧ v₁ ≤ z.v₁) ∧ f z.M = true
  | [], _, h => Bool.noConfusion h
  | z :: _, 0, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨h3, h4⟩ := andB_iff.1 h1
    obtain ⟨h5, h6⟩ := andB_iff.1 h3
    obtain ⟨h7, h8⟩ := andB_iff.1 h4
    obtain ⟨h9, h10⟩ := andB_iff.1 h7
    obtain ⟨h11, h12⟩ := andB_iff.1 h8
    exact ⟨z, List.mem_cons_self, ⟨⟨ble_iff.1 h5, ble_iff.1 h6⟩, ⟨ble_iff.1 h9, ble_iff.1 h10⟩, ble_iff.1 h11, ble_iff.1 h12⟩, h2⟩
  | _ :: L, i + 1, h => by
    obtain ⟨z, hz, h'⟩ := inZ_ok L i h
    exact ⟨z, List.mem_cons_of_mem _ hz, h'⟩
theorem lossZ_ok (d M : ℕ) : ang d ^ 2 / 8 * ((M : ℝ) / 64) ≤ ((lossZ d M : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := succ_div (Nat.mul (Nat.mul 34270 M) (Nat.mul (Nat.mul d d) 16384)) 1000000 (by norm_num)
  have e1 : ((Nat.mul (Nat.mul 34270 M) (Nat.mul (Nat.mul d d) 16384) : ℕ) : ℝ) = 34270 * M * ((d : ℝ) * d * 16384) := by
    have e : Nat.mul (Nat.mul 34270 M) (Nat.mul (Nat.mul d d) 16384) = 34270 * M * (d * d * 16384) := rfl
    rw [e]
    push_cast
    ring
  rw [e1] at h1
  have h2 : 34270 * (M : ℝ) * ((d : ℝ) * d * 16384) / 1000000 ≤ ((lossZ d M : ℕ) : ℝ) := by exact_mod_cast h1
  have hp : π ^ 2 ≤ 9.86976 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h2
  have h0 : (0 : ℝ) ≤ (M : ℝ) * ((d : ℝ) * d) := by positivity
  calc ang d ^ 2 / 8 * ((M : ℝ) / 64) * 2 ^ 60 = π ^ 2 * ((M : ℝ) * ((d : ℝ) * d)) * (16384 / 288) := by
        unfold ang
        ring
    _ ≤ 9.86976 * ((M : ℝ) * ((d : ℝ) * d)) * (16384 / 288) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp h0) (by norm_num)
    _ = 34270 * (M : ℝ) * ((d : ℝ) * d * 16384) / 1000000 := by ring
theorem cov_sub {a₀ a₁ u₀ u₁ v₀ v₁ p₀ p₁ q₀ q₁ r₀ r₁ : ℕ} (h : Cov Φ p₀ p₁ q₀ q₁ r₀ r₁) (h1 : p₀ ≤ a₀ ∧ a₁ ≤ p₁) (h2 : q₀ ≤ u₀ ∧ u₁ ≤ q₁) (h3 : r₀ ≤ v₀ ∧ v₁ ≤ r₁) :
    Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  have low : ∀ {m n : ℕ} {x : ℝ}, m ≤ n → (n = 0 ∨ ang n < x) → (m = 0 ∨ ang m < x) := by
    intro m n x hmn h
    rcases h with rfl | h
    · exact .inl (Nat.le_zero.1 hmn)
    · exact .inr ((ang_mono hmn).trans_lt h)
  exact fun x y z hm hx hy hyz hzb => h x y z ⟨hm.x1.trans (ang_mono h1.2), hm.y1.trans (ang_mono h2.2), hm.z1.trans (ang_mono h3.2), low h1.1 hm.x0, low h2.1 hm.y0,
    low h3.1 hm.z0⟩ hx hy hyz hzb
set_option maxRecDepth 20000 in
theorem stripZ_ok {Z : List Zn} (hZ : ∀ z ∈ Z, z.Ok Φ) {S : Cov_.RT} (hS : Cov_.RAll (fun r : Rec => r.Claim Φ) S) {i k a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}
    (h : stripZ Z S i k a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨hk, h3⟩ := andB_iff.1 h1
  obtain ⟨h4, h5⟩ := andB_iff.1 h3
  have hk' : k ≤ 128 := ble_iff.1 hk
  have ha : a₀ < a₁ := ble_iff.1 h4
  have hs : 3 * a₁ + u₁ + v₁ ≤ 3 * 2 ^ 20 := by
    have h6 : 3 * a₁ + u₁ + v₁ ≤ 3145728 := ble_iff.1 h5
    omega
  obtain ⟨z, hz, ⟨⟨za0, za1⟩, ⟨zu0, zu1⟩, zv0, zv1⟩, hf⟩ := inZ_ok Z i h2
  simp only [letN_eq] at hf
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  have r0 := Cov_.hasT_ok hS c0
  have r1 := Cov_.hasT_ok hS c1
  have hs' := ang_mono hs
  rw [Tree_.ang_add, Tree_.ang_add, ang_mul, ang_mul, Tree_.ang_full] at hs'
  push_cast at hs'
  intro x y t hm hx hy hyt _
  have hx0 : ang a₀ ≤ x := lower hx hm.x0
  have hy0 : ang u₀ ≤ y := lower hy hm.y0
  have ht0 : ang v₀ ≤ t := lower (hy.trans hyt) hm.z0
  have hx1 : x ≤ ang a₁ := hm.x1
  have hy1 : y ≤ ang u₁ := hm.y1
  have ht1 : t ≤ ang v₁ := hm.z1
  have haa : ang a₀ < ang a₁ := by
    unfold ang
    have : (a₀ : ℝ) < a₁ := by exact_mod_cast ha
    have hp := Real.pi_pos
    gcongr
  have s1 : 3 * ang a₁ + y + t ≤ π / 2 := by linarith
  have k0 : RClaim Φ (ang a₀) y t _ := r0 y t hy0 hy1 ht0 ht1 (by change 3 * ang a₀ + y + t ≤ π / 2; linarith)
  have k1 : RClaim Φ (ang a₁) y t _ := r1 y t hy0 hy1 ht0 ht1 s1
  have key := hZ z hz (ang a₀) (ang a₁) y t _ _ (ang_mono za0) haa (ang_mono za1) ((ang_mono zu0).trans hy0) (hy1.trans (ang_mono zu1)) ((ang_mono zv0).trans ht0)
    (ht1.trans (ang_mono zv1)) s1 k0 k1 x hx0 hx1
  refine RClaim.mono key ?_
  have hL : (ang a₁ - ang a₀) ^ 2 / 8 * ((z.M : ℝ) / 64) ≤ ((lossZ (Nat.sub a₁ a₀) z.M : ℕ) : ℝ) / 2 ^ 60 := by
    have := lossZ_ok (a₁ - a₀) z.M
    rw [ang_sub ha.le] at this
    exact this
  refine Cov_.bend (κ := (k : ℝ) / 64) haa hx0 hx1 (by positivity) hL (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _)) (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _))
  · have e : ((Nat.mul k k : ℕ) : ℝ) = (k : ℝ) * k := Nat.cast_mul k k
    rw [e]
    ring
  · have e1 : ((Nat.sub 128 k : ℕ) : ℝ) = 128 - k := by
      have e2 : ((128 - k : ℕ) : ℝ) = ((128 : ℕ) : ℝ) - k := Nat.cast_sub hk'
      rw [Nat.cast_ofNat] at e2
      exact e2
    have e : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = (128 - k) * (128 - k) := by
      have e3 : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = ((Nat.sub 128 k : ℕ) : ℝ) * ((Nat.sub 128 k : ℕ) : ℝ) := Nat.cast_mul _ _
      rw [e3, e1]
    rw [e]
    ring
theorem covZ_ok {K : LConst} {Z G : List Zn} (hZ : ∀ z ∈ Z, z.Ok Φ) (hG : ∀ z ∈ G, z.Known Φ) {S : Cov_.RT} (hS : Cov_.RAll (fun r : Rec => r.Claim Φ) S)
    (hc : ∀ k a₀ a₁ u₀ u₁ v₀ v₁ : ℕ, Cov_.stripQ K S k a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov Φ a₀ a₁ u₀ u₁ v₀ v₁) :
    ∀ (T : ZT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), covZ K Z G S T a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov Φ a₀ a₁ u₀ u₁ v₀ v₁
  | .o, _, _, _, _, _, _, h => Cov_.outB_ok h
  | .g i, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : inZ a₀ a₁ u₀ u₁ v₀ v₁ (fun _ => true) G i = true := h
    obtain ⟨z, hz, ⟨h1, h2, h3⟩, _⟩ := inZ_ok G i h'
    exact cov_sub (hG z hz) h1 h2 h3
  | .q _ _, _, _, _, _, _, _, h => stripZ_ok hZ hS h
  | .c k, _, _, _, _, _, _, h => hc k _ _ _ _ _ _ h
  | .a x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.a x (covZ_ok hZ hG hS hc T₁ _ _ _ _ _ _ h'.1) (covZ_ok hZ hG hS hc T₂ _ _ _ _ _ _ h'.2)
  | .u x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.u x (covZ_ok hZ hG hS hc T₁ _ _ _ _ _ _ h'.1) (covZ_ok hZ hG hS hc T₂ _ _ _ _ _ _ h'.2)
  | .v x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.v x (covZ_ok hZ hG hS hc T₁ _ _ _ _ _ _ h'.1) (covZ_ok hZ hG hS hc T₂ _ _ _ _ _ _ h'.2)
variable {ws : List WaveCoef} {C : StepConst} {K : LConst}
theorem sorted_of_covZ (hK : K.Is C) (hC : StepBounds ws C) (hg : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {Z G : List Zn}
    (hZ : ∀ z ∈ Z, z.Ok (tablePhi ws)) (hG : ∀ z ∈ G, z.Known (tablePhi ws)) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {T : ZT}
    (h : covZ K Z G (Cov_.insRecs R) T 0 1048576 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) :=
  have hS := Cov_.insRecs_all R hR
  sortedCert_of_cov (covZ_ok hZ hG hS
    (fun _ _ _ _ _ _ _ h' => Cov_.stripQ_ok hK hC (StepBounds.four_self hC hws) (lineALemma hC hws hg) hS h') T _ _ _ _ _ _ h)
theorem known_of_cov {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁) : Zn.Known Φ ⟨a₀, a₁, u₀, u₁, v₀, v₁, 0⟩ := h
theorem known_of_raysB (hK : K.Is C) (hC : StepBounds ws C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w) {l : List (ℕ × ℕ)}
    (h : raysB K R w l = true) : Zn.Known (tablePhi ws) ⟨Nat.sub 1048576 w, 1048576, 0, 1572864, 0, 1572864, 0⟩ := cov_of_raysB hK hC hR hw h _ _ _ _ _
theorem known_of_zeroR (hK : K.Is C) (hC : StepBounds ws C) (hg : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {R : List Rec}
    (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {a u v : ℕ} (h : Cov_.zeroR K (Cov_.insRecs R) 0 a 0 u 0 v = true) : Zn.Known (tablePhi ws) ⟨0, a, 0, u, 0, v, 0⟩ :=
  Cov_.zeroR_ok hK hC (StepBounds.four_self hC hws) (lineBLemma hC) (lineALemma hC hws hg) (Cov_.insRecs_all R hR) h
end right
end
end E99Hoop.Slim.W6
end
