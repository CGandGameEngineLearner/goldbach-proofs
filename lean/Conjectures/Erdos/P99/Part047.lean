import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part042
import Conjectures.Erdos.P99.Part045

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

section -- E99Hoop.Slim.S03.ProdW
namespace E99Hoop.Slim.S03
open E99Hoop.PairCert
noncomputable section
namespace ProdW
theorem cw_hk (P : Par) (kw : ℕ) : (conW P kw).hk = P.F * (kw * P.n) := by
  have e : (conW P kw).hk = P.F * P.n * kw := rfl
  rw [e]; ring
theorem cw_lowK (P : Par) (kw : ℕ) : (conW P kw).lowK = 2 ^ (P.F * (kw * P.n)) - 1 := by
  have e : (conW P kw).lowK = 1 <<< (conW P kw).hk - 1 := rfl
  rw [e, cw_hk, Nat.shiftLeft_eq, Nat.one_mul]
theorem cw_cg (P : Par) (kw : ℕ) : (conW P kw).cg = 6 * 2 ^ P.sm * rep P.F (kw * P.n) := by
  have e : (conW P kw).cg = 6 * 2 ^ P.sm * repS P.F (kw * P.n) := rfl
  rw [e, repS_eq]
theorem cw_g3 (P : Par) (kw : ℕ) : (conW P kw).g3 = 3 * 2 ^ P.sm := rfl
theorem cw_se1 (P : Par) (kw : ℕ) : (conW P kw).se1 = P.se + 1 := rfl
theorem cw_nb (P : Par) (kw : ℕ) : (conW P kw).nb = P.se + 2 := rfl
theorem cw_kP (P : Par) (kw : ℕ) : (conW P kw).kP = 2 ^ (P.sm + P.se + 4) * rep P.F (2 * kw * P.n) := by
  have e : (conW P kw).kP = 2 ^ (P.sm + P.se + 4) * repS P.F (2 * kw * P.n) := rfl
  rw [e, repS_eq]
theorem cw_sX (P : Par) (kw : ℕ) : (conW P kw).sX = P.sX := rfl
theorem cw_rnd (P : Par) (kw : ℕ) : (conW P kw).rnd = 2 ^ (P.sX - 1) * rep P.F (2 * kw * P.n) := by
  have e : (conW P kw).rnd = 2 ^ (P.sX - 1) * repS P.F (2 * kw * P.n) := rfl
  rw [e, repS_eq]
theorem cw_mX (P : Par) (kw : ℕ) : (conW P kw).mX = (2 ^ (P.sx + 4) - 1) * rep P.F (2 * kw * P.n) := by
  have e : (conW P kw).mX = (2 ^ (P.sx + 4) - 1) * repS P.F (2 * kw * P.n) := rfl
  rw [e, repS_eq]
theorem prodW_eq (W : ConW) (g : ℕ) (E : EW) : prodW W g E =
    mulW g (W.cg - g >>> W.hk + (g &&& W.lowK) <<< W.hk) E.ms + W.kP - ((g + (W.cg - g >>> W.hk + (g &&& W.lowK) <<< W.hk)) <<< W.se1 + E.ec) := rfl
theorem ewOf_ms (W : ConW) (d : Pr) : (ewOf W d).ms = mapL (fun b : ℕ => Pr.mk (maskOf W (dbl W d.re) b) (maskOf W (dbl W d.im) b)) (downL W.nb) := rfl
theorem ewOf_ec (W : ConW) (d : Pr) : (ewOf W d).ec = W.g3 * (dbl W d.re + dbl W d.im) := rfl
theorem dbl_eq (W : ConW) (x : ℕ) : dbl W x = x + x <<< W.hk := rfl
theorem xW_three (W : ConW) (K : Con) (TV : List Var) (Es : List EW) (c0 c1 c2 : CornerA) :
    xW W K TV Es [c0, c1, c2] = ((cornerP W K TV Es c0 + cornerP W K TV Es c1 + cornerP W K TV Es c2 + W.rnd) >>> W.sX) &&& W.mX := rfl
theorem cornersA_eq (P : Par) (a : ℕ) (s : Shape) : ∃ (c0 c1 c2 : CornerA) (C0 C1 C2 : Corner), cornersA a s = [c0, c1, c2] ∧ corners P.con a s = [C0, C1, C2] ∧
    c0.pos < 12582912 ∧ c1.pos < 12582912 ∧ c2.pos < 12582912 ∧ c0.e = 0 ∧ c1.e = s.e2 ∧ c2.e = s.e3 ∧
    C0 = cornerOf P.con c0.pos c0.Al c0.Bl c0.Ac c0.Bc c0.e ∧ C1 = cornerOf P.con c1.pos c1.Al c1.Bl c1.Ac c1.Bc c1.e ∧
    C2 = cornerOf P.con c2.pos c2.Al c2.Bl c2.Ac c2.Bc c2.e := by
  refine ⟨_, _, _, _, _, _, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show (0 : ℕ) < 12582912
    norm_num
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)
theorem getD_map' {α β : Type} (f : α → β) (l : List α) (k : ℕ) (d : α) (d' : β) (h : k < l.length) : (l.map f).getD k d' = f (l.getD k d) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getD_eq_getElem _ _ h, List.getElem_map]
def sd (groups : List (List PairCert.Wave)) (n : ℕ) (v : ℕ → ℕ → ℕ → ℤ) (k : ℕ) : ℤ := v (waveAt2 groups (k / n)).1 (waveAt2 groups (k / n)).2 (k % n)
def dd (M : ℕ) (a b : ℕ → ℤ) (D : ℕ) : ℤ := if D < M then a D else b (D - M)
theorem dd_lo {M : ℕ} {a b : ℕ → ℤ} {D : ℕ} (h : D < M) : dd M a b D = a D := by
  unfold dd
  rw [if_pos h]
theorem dd_hi {M : ℕ} {a b : ℕ → ℤ} (k : ℕ) : dd M a b (M + k) = b k := by
  unfold dd
  rw [if_neg (by omega), Nat.add_sub_cancel_left]
theorem dd_split {M D : ℕ} (hD : D < M + M) : D < M ∨ ∃ k < M, D = M + k := by
  rcases Nat.lt_or_ge D M with h | h
  · exact Or.inl h
  · exact Or.inr ⟨D - M, by omega, by omega⟩
theorem pack_two {F kw n x : ℕ} {f : ℕ → ℤ} : IsPack F (2 * kw * n) x f ↔ IsPack F (kw * n + kw * n) x f := by
  rw [show 2 * kw * n = kw * n + kw * n by ring]
theorem wd_dd (groups : List (List PairCert.Wave)) {n : ℕ} (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) {D : ℕ} (hD : D < 2 * kwOf groups * n) :
    wd groups n v D = dd (kwOf groups * n) (sd groups n (v false)) (sd groups n (v true)) D := by
  have hN : 2 * kwOf groups * n = kwOf groups * n + kwOf groups * n := by ring
  unfold wd dd sd
  by_cases hlt : D < kwOf groups * n
  · have h1 : D / n < kwOf groups := (Nat.div_lt_iff_lt_mul hn).2 hlt
    have h2 : ¬ kwOf groups ≤ D / n := by omega
    rw [if_pos hlt, Nat.mod_eq_of_lt h1, decide_eq_false h2]
  · have h1 : kwOf groups ≤ D / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
    have h2 : D = n * kwOf groups + (D - kwOf groups * n) := by rw [Nat.mul_comm n]; omega
    have h3 : (D - kwOf groups * n) / n < kwOf groups := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
    have h4 : D / n = kwOf groups + (D - kwOf groups * n) / n := by
      conv_lhs => rw [h2]
      rw [Nat.mul_add_div hn]
    have h5 : D % n = (D - kwOf groups * n) % n := by
      conv_lhs => rw [h2]
      rw [Nat.mul_add_mod]
    rw [if_neg hlt, decide_eq_true h1, h4, Nat.add_mod_left, Nat.mod_eq_of_lt h3, h5]
theorem wd_rot (groups : List (List PairCert.Wave)) {n : ℕ} (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) (D j : ℕ) (hj : j < n) :
    wd groups n v (D / n * n + j) = v (decide (kwOf groups ≤ D / n)) (waveAt2 groups (D / n % kwOf groups)).1 (waveAt2 groups (D / n % kwOf groups)).2 j := by
  have e1 : (D / n * n + j) / n = D / n := by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  have e2 : (D / n * n + j) % n = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold wd
  rw [e1, e2]
theorem sl_idx (h0 : SlotStmt) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {n k : ℕ} (hn : 0 < n) (hk : k < kwOf groups * n) :
    (waveAt2 groups (k / n)).1 < 5 ∧ (waveAt2 groups (k / n)).2 < waveNum groups (waveAt2 groups (k / n)).1 := by
  obtain ⟨a, b, -⟩ := (h0 groups).2.1 (k / n) ((Nat.div_lt_iff_lt_mul hn).2 hk)
  rw [hg] at a
  exact ⟨a, b⟩
theorem wd_idx (h0 : SlotStmt) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {n D : ℕ} (hD : D < 2 * kwOf groups * n) :
    (waveAt2 groups (D / n % kwOf groups)).1 < 5 ∧ (waveAt2 groups (D / n % kwOf groups)).2 < waveNum groups (waveAt2 groups (D / n % kwOf groups)).1 := by
  have hk : 0 < kwOf groups := by
    rcases Nat.eq_zero_or_pos (kwOf groups) with e | e
    · rw [e] at hD
      simp at hD
    · exact e
  obtain ⟨a, b, -⟩ := (h0 groups).2.1 (D / n % kwOf groups) (Nat.mod_lt _ hk)
  rw [hg] at a
  exact ⟨a, b⟩
theorem rot_back {j rot n : ℕ} (hj : j < n) (hr : rot ≤ n) : ((j + rot) % n + n - rot) % n = j := by
  rcases Nat.lt_or_ge (j + rot) n with h | h
  · rw [Nat.mod_eq_of_lt h, show j + rot + n - rot = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have e : (j + rot) % n = j + rot - n := by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e, show j + rot - n + n - rot = j by omega, Nat.mod_eq_of_lt hj]
theorem prod_arith {X Y gr gi er ei : ℤ} (hY : 0 < Y) (hG : |gr| + |gi| ≤ 3 * X) (hr : 16 * |er| ≤ 17 * Y) (hi : 16 * |ei| ≤ 17 * Y) :
    (0 ≤ gr + 3 * X ∧ gr + 3 * X ≤ 6 * X) ∧ (0 ≤ gi + 3 * X ∧ gi + 3 * X ≤ 6 * X) ∧ (0 ≤ er + 2 * Y ∧ er + 2 * Y < 4 * Y) ∧ (0 ≤ ei + 2 * Y ∧ ei + 2 * Y < 4 * Y) ∧
      16 * |gr * er - gi * ei| ≤ 51 * (X * Y) ∧ 16 * |gr * ei + gi * er| ≤ 51 * (X * Y) := by
  have a1 := le_abs_self gr
  have a2 := neg_abs_le gr
  have a3 := le_abs_self gi
  have a4 := neg_abs_le gi
  have a5 := abs_nonneg gr
  have a6 := abs_nonneg gi
  have b1 := le_abs_self er
  have b2 := neg_abs_le er
  have b3 := le_abs_self ei
  have b4 := neg_abs_le ei
  have r := prod_abs (g1 := gr) (g2 := gi) hr hi
  have m := mul_le_mul_of_nonneg_right hG (show (0 : ℤ) ≤ 17 * Y by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith [r.1], by linarith [r.2]⟩
theorem mul_arith {X Y Fp u u' v v' : ℤ} (hX : 0 < X) (hY : 0 < Y) (hF : 64 * (X * Y) ≤ Fp) (hu : 0 ≤ u ∧ u ≤ 6 * X) (hu' : 0 ≤ u' ∧ u' ≤ 6 * X) (hv : 0 ≤ v ∧ v < 4 * Y)
    (hv' : 0 ≤ v' ∧ v' < 4 * Y) : 0 ≤ u ∧ u < Fp ∧ 0 ≤ u' ∧ u' < Fp ∧ 0 ≤ v ∧ v < 4 * Y ∧ 0 ≤ v' ∧ v' < 4 * Y ∧ u * v + u' * v' < Fp := by
  have hY1 : 1 ≤ Y := by omega
  have hXY : 0 < X * Y := mul_pos hX hY
  have hXle : X ≤ X * Y := le_mul_of_one_le_right hX.le hY1
  have p1 : u * v ≤ 6 * X * (4 * Y) := mul_le_mul hu.2 hv.2.le hv.1 (by linarith)
  have p2 : u' * v' ≤ 6 * X * (4 * Y) := mul_le_mul hu'.2 hv'.2.le hv'.1 (by linarith)
  refine ⟨hu.1, by linarith [hu.2], hu'.1, by linarith [hu'.2], hv.1, hv.2, hv'.1, hv'.2, by linarith⟩
theorem part_bd (im : Bool) (z : ℤ × ℤ) (B : ℤ) (h1 : 16 * |z.1| ≤ B) (h2 : 16 * |z.2| ≤ B) : -B ≤ 16 * part im z ∧ 16 * part im z ≤ B := by
  cases im
  · show -B ≤ 16 * z.1 ∧ 16 * z.1 ≤ B
    constructor <;> linarith [le_abs_self z.1, neg_abs_le z.1]
  · show -B ≤ 16 * z.2 ∧ 16 * z.2 ≤ B
    constructor <;> linarith [le_abs_self z.2, neg_abs_le z.2]
theorem prodW_pack (h3 : MulWStmt) {P : Par} (h : P.Good) (kw : ℕ) {g : ℕ} {d : Pr} {Gr Gi Er Ei : ℕ → ℤ}
    (hg : IsPack P.F (2 * kw * P.n) g (dd (kw * P.n) (fun k => Gr k + 3 * 2 ^ P.sm) (fun k => Gi k + 3 * 2 ^ P.sm)))
    (hGb : ∀ k < kw * P.n, |Gr k| + |Gi k| ≤ 3 * 2 ^ P.sm)
    (her : IsPack P.F (kw * P.n) d.re (fun k => Er k + 2 ^ (P.se + 1)))
    (hei : IsPack P.F (kw * P.n) d.im (fun k => Ei k + 2 ^ (P.se + 1)))
    (hEb : ∀ k < kw * P.n, 16 * |Er k| ≤ 17 * 2 ^ P.se ∧ 16 * |Ei k| ≤ 17 * 2 ^ P.se) :
    IsPack P.F (2 * kw * P.n) (prodW (conW P kw) g (ewOf (conW P kw) d))
        (dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2))) ∧
      ∀ D < 2 * kw * P.n,
        0 ≤ dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D ∧
        dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D < 2 ^ P.F := by
  have hF := h.F_pos
  have hN : 2 * kw * P.n = kw * P.n + kw * P.n := by ring
  have hX : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hY : (0 : ℤ) < 2 ^ P.se := by positivity
  have hXY : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := mul_pos hX hY
  have hY1 : (1 : ℤ) ≤ 2 ^ P.se := by omega
  have hXle : (2 : ℤ) ^ P.sm ≤ 2 ^ P.sm * 2 ^ P.se := le_mul_of_one_le_right hX.le hY1
  have eY : (2 : ℤ) ^ (P.se + 1) = 2 * 2 ^ P.se := by rw [pow_succ]; ring
  have eY2 : (2 : ℤ) ^ (P.se + 2) = 4 * 2 ^ P.se := by rw [pow_add]; ring
  have e4 : (2 : ℤ) ^ (P.sm + P.se + 2) = 4 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have e16 : (2 : ℤ) ^ (P.sm + P.se + 4) = 16 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have e64 : (64 : ℤ) * (2 ^ P.sm * 2 ^ P.se) ≤ 2 ^ P.F := by
    have e : (2 : ℤ) ^ (P.sm + P.se + 6) = 64 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
    rw [← e]
    exact pow_le_pow_right₀ (by norm_num) h.smse
  have bnd := fun (k : ℕ) (hk : k < kw * P.n) => prod_arith hY (hGb k hk) (hEb k hk).1 (hEb k hk).2
  have bb : ∀ D < 2 * kw * P.n,
      0 ≤ dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D ∧
      dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D < 2 ^ P.F := by
    intro D hD
    rw [hN] at hD
    rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
    · obtain ⟨-, -, -, -, z1, -⟩ := bnd D hlt
      have a1 := le_abs_self (Gr D * Er D - Gi D * Ei D)
      have a2 := neg_abs_le (Gr D * Er D - Gi D * Ei D)
      simp only [dd_lo hlt]
      rw [e4]
      constructor <;> linarith
    · obtain ⟨-, -, -, -, -, z2⟩ := bnd k hk
      have a1 := le_abs_self (Gr k * Ei k + Gi k * Er k)
      have a2 := neg_abs_le (Gr k * Ei k + Gi k * Er k)
      simp only [dd_hi]
      rw [e4]
      constructor <;> linarith
  refine ⟨?_, bb⟩
  replace her := her.congr (g := fun k => Er k + 2 * 2 ^ P.se) fun k _ => by rw [eY]
  replace hei := hei.congr (g := fun k => Ei k + 2 * 2 ^ P.se) fun k _ => by rw [eY]
  have gb : ∀ D < kw * P.n + kw * P.n, 0 ≤ dd (kw * P.n) (fun k => Gr k + 3 * 2 ^ P.sm) (fun k => Gi k + 3 * 2 ^ P.sm) D ∧
      dd (kw * P.n) (fun k => Gr k + 3 * 2 ^ P.sm) (fun k => Gi k + 3 * 2 ^ P.sm) D < 2 ^ P.F := by
    intro D hD
    rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
    · obtain ⟨b1, -, -, -, -, -⟩ := bnd D hlt
      simp only [dd_lo hlt]
      constructor <;> linarith [b1.1, b1.2]
    · obtain ⟨-, b2, -, -, -, -⟩ := bnd k hk
      simp only [dd_hi]
      constructor <;> linarith [b2.1, b2.2]
  obtain ⟨A, B, eg, hA, pA, pB⟩ := (pack_two.1 hg).split_at (fun D hD => (gb D hD).1) (fun D hD => (gb D hD).2) (s := kw * P.n) (Nat.le_add_right _ _)
  have pA' : IsPack P.F (kw * P.n) A (fun k => Gr k + 3 * 2 ^ P.sm) := pA.congr fun k hk => dd_lo hk
  have pB' : IsPack P.F (kw * P.n) B (fun k => Gi k + 3 * 2 ^ P.sm) := by
    rw [Nat.add_sub_cancel] at pB
    exact pB.congr fun k _ => dd_hi k
  have egi : g >>> (P.F * (kw * P.n)) = B := by
    rw [Nat.shiftRight_eq_div_pow, eg, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add]
  have egr : g &&& (2 ^ (P.F * (kw * P.n)) - 1) = A := by
    rw [Nat.and_two_pow_sub_one_eq_mod, eg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  have c6 : ((6 * 2 ^ P.sm : ℕ) : ℤ) = 6 * 2 ^ P.sm := by norm_num
  have pcg : IsPack P.F (kw * P.n) (6 * 2 ^ P.sm * rep P.F (kw * P.n)) (fun _ => 6 * 2 ^ P.sm) := (const_pack hF (kw * P.n) (6 * 2 ^ P.sm)).congr fun _ _ => c6
  have pcB : IsPack P.F (kw * P.n) (6 * 2 ^ P.sm * rep P.F (kw * P.n) - B) (fun k => 6 * 2 ^ P.sm - (Gi k + 3 * 2 ^ P.sm)) :=
    pcg.sub pB' fun k hk => (bnd k hk).2.1.2
  have pg2 : IsPack P.F (2 * kw * P.n) (6 * 2 ^ P.sm * rep P.F (kw * P.n) - B + A * 2 ^ (P.F * (kw * P.n)))
      (dd (kw * P.n) (fun k => 6 * 2 ^ P.sm - (Gi k + 3 * 2 ^ P.sm)) (fun k => Gr k + 3 * 2 ^ P.sm)) := pack_two.2 (pcB.append pA')
  have per : IsPack P.F (2 * kw * P.n) (d.re + d.re * 2 ^ (P.F * (kw * P.n))) (dd (kw * P.n) (fun k => Er k + 2 * 2 ^ P.se) (fun k => Er k + 2 * 2 ^ P.se)) :=
    pack_two.2 (her.append her)
  have pei : IsPack P.F (2 * kw * P.n) (d.im + d.im * 2 ^ (P.F * (kw * P.n))) (dd (kw * P.n) (fun k => Ei k + 2 * 2 ^ P.se) (fun k => Ei k + 2 * 2 ^ P.se)) :=
    pack_two.2 (hei.append hei)
  have hm := h3 P kw (P.se + 2) g (6 * 2 ^ P.sm * rep P.F (kw * P.n) - B + A * 2 ^ (P.F * (kw * P.n))) (d.re + d.re * 2 ^ (P.F * (kw * P.n)))
    (d.im + d.im * 2 ^ (P.F * (kw * P.n))) _ _ _ _ h (by have := h.smse; omega) hg pg2 per pei (by
      intro D hD
      rw [hN] at hD
      rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
      · obtain ⟨b1, b2, b3, b4, -, -⟩ := bnd D hlt
        have bu : 0 ≤ 6 * 2 ^ P.sm - (Gi D + 3 * 2 ^ P.sm) ∧ 6 * 2 ^ P.sm - (Gi D + 3 * 2 ^ P.sm) ≤ 6 * 2 ^ P.sm := ⟨by linarith [b2.2], by linarith [b2.1]⟩
        obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mul_arith hX hY e64 b1 bu b3 b4
        simp only [dd_lo hlt]
        rw [eY2]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨b1, b2, b3, b4, -, -⟩ := bnd k hk
        obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mul_arith hX hY e64 b2 b1 b3 b4
        simp only [dd_hi]
        rw [eY2]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have c16 : ((2 ^ (P.sm + P.se + 4) : ℕ) : ℤ) = 16 * (2 ^ P.sm * 2 ^ P.se) := by push_cast; exact e16
  have c2 : ((2 ^ (P.se + 1) : ℕ) : ℤ) = 2 * 2 ^ P.se := by push_cast; exact eY
  have c3 : ((3 * 2 ^ P.sm : ℕ) : ℤ) = 3 * 2 ^ P.sm := by norm_num
  have pkP : IsPack P.F (2 * kw * P.n) (2 ^ (P.sm + P.se + 4) * rep P.F (2 * kw * P.n)) (fun _ => 16 * (2 ^ P.sm * 2 ^ P.se)) :=
    (const_pack hF (2 * kw * P.n) (2 ^ (P.sm + P.se + 4))).congr fun _ _ => c16
  have psh := (hg.add pg2).smul (2 ^ (P.se + 1))
  rw [Nat.mul_comm (2 ^ (P.se + 1))] at psh
  have pec := (per.add pei).smul (3 * 2 ^ P.sm)
  have pfin := (hm.add pkP).sub (psh.add pec) (by
    intro D hD
    rw [hN] at hD
    rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
    · obtain ⟨-, -, -, -, z1, -⟩ := bnd D hlt
      have a2 := neg_abs_le (Gr D * Er D - Gi D * Ei D)
      simp only [dd_lo hlt]
      rw [c2, c3]
      linarith
    · obtain ⟨-, -, -, -, -, z2⟩ := bnd k hk
      have a2 := neg_abs_le (Gr k * Ei k + Gi k * Er k)
      simp only [dd_hi]
      rw [c2, c3]
      linarith)
  have eg' : (conW P kw).cg - g >>> (conW P kw).hk + (g &&& (conW P kw).lowK) <<< (conW P kw).hk =
      6 * 2 ^ P.sm * rep P.F (kw * P.n) - B + A * 2 ^ (P.F * (kw * P.n)) := by
    rw [cw_cg, cw_lowK, cw_hk, egi, egr, Nat.shiftLeft_eq]
  have eer : dbl (conW P kw) d.re = d.re + d.re * 2 ^ (P.F * (kw * P.n)) := by rw [dbl_eq, cw_hk, Nat.shiftLeft_eq]
  have eei : dbl (conW P kw) d.im = d.im + d.im * 2 ^ (P.F * (kw * P.n)) := by rw [dbl_eq, cw_hk, Nat.shiftLeft_eq]
  rw [prodW_eq, ewOf_ms, ewOf_ec, eg', eer, eei, cw_kP, cw_se1, cw_g3, cw_nb, Nat.shiftLeft_eq]
  refine pfin.congr fun D hD => ?_
  rw [hN] at hD
  rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
  · simp only [dd_lo hlt]
    rw [c2, c3, e4]
    ring
  · simp only [dd_hi]
    rw [c2, c3, e4]
    ring
def zr (P : Par) (td ed : Dig) (C : Corner) (e rot : ℕ) (im : Bool) (p i j : ℕ) : ℤ :=
  part im ((Gint P td C p i ((j + P.n - rot) % P.n)).1 * (ed e p i j).1 - (Gint P td C p i ((j + P.n - rot) % P.n)).2 * (ed e p i j).2,
    (Gint P td C p i ((j + P.n - rot) % P.n)).1 * (ed e p i j).2 + (Gint P td C p i ((j + P.n - rot) % P.n)).2 * (ed e p i j).1) + 2 ^ (P.sm + P.se + 2)
def zc (P : Par) (td ed : Dig) (C : Corner) (p i j : ℕ) : ℤ × ℤ :=
  ((Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2,
    (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1)
theorem zc_bd {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (td ed : Dig) (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C)
    (hEb : EBd P groups (ed C.e)) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) (j : ℕ) :
    16 * |(zc P td ed C p i j).1| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) ∧ 16 * |(zc P td ed C p i j).2| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) := by
  have g := gint_one h hB hC hp hi j
  have e := hEb p hp i hi ((j + C.rot) % P.n) (Nat.mod_lt _ h.n_pos)
  have r := prod_abs (g1 := (Gint P td C p i j).1) (g2 := (Gint P td C p i j).2) e.1 e.2
  have hY : (0 : ℤ) ≤ 17 * 2 ^ P.se := by positivity
  have m := mul_le_mul_of_nonneg_right g hY
  constructor
  · show 16 * |(Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2| ≤ _
    linarith [r.1]
  · show 16 * |(Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1| ≤ _
    linarith [r.2]
theorem cornerP_pack (h0 : SlotStmt) (h2 : RotWStmt) (h3 : MulWStmt) (h4 : CornerWStmt) (h5 : DenseEStmt) {P : Par} {groups : List (List PairCert.Wave)} {T : Circ}
    {td : Dig} {Es : List (List (List (List Pr)))} {ed : Dig} (h : P.Good) (hg : groups.length = 5) (h9 : ∀ g ∈ groups, g.length ≤ 9) (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (c : CornerA) (C : Corner) (hCC : C = cornerOf P.con c.pos c.Al c.Bl c.Ac c.Bc c.e) (hpos : c.pos < 12582912) (hce : c.e < Es.length)
    (hE : ETabHolds P groups (Es.getD c.e []) (ed c.e)) (hEb : EBd P groups (ed c.e)) :
    IsPack P.F (2 * kwOf groups * P.n) (cornerP (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) c)
      (wd groups P.n fun im p i j => part im (zc P td ed C p i j) + 2 ^ (P.sm + P.se + 2)) := by
  have hn := h.n_pos
  have hf := cornerOf_fine h c.pos c.Al c.Bl c.Ac c.Bc c.e hpos
  rw [← hCC] at hf
  obtain ⟨hC, hCe⟩ := hf
  have hrot : C.rot = c.pos / P.st := by rw [hCC]; rfl
  have hr : c.pos / P.st < P.n := by rw [← hrot]; exact hC.rot
  have g4 := h4 P groups T td c h hg h9 hT hB hpos
  rw [← hCC] at g4
  obtain ⟨e5r, e5i⟩ := h5 P groups (Es.getD c.e []) (ed c.e) h hg hE hEb
  have gG : IsPack P.F (2 * kwOf groups * P.n) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
      (dd (kwOf groups * P.n) (fun k => sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).1) k + 3 * 2 ^ P.sm)
        (fun k => sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).2) k + 3 * 2 ^ P.sm)) :=
    g4.congr fun D hD => by
      rw [wd_dd groups hn _ hD]
      rfl
  have hGb : ∀ k < kwOf groups * P.n, |sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).1) k| +
      |sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).2) k| ≤ 3 * 2 ^ P.sm := by
    intro k hk
    obtain ⟨hp, hi⟩ := sl_idx h0 hg hn hk
    unfold sd
    exact gint_one h hB hC hp hi _
  have hEb' : ∀ k < kwOf groups * P.n, 16 * |sd groups P.n (fun p i j => (ed c.e p i j).1) k| ≤ 17 * 2 ^ P.se ∧
      16 * |sd groups P.n (fun p i j => (ed c.e p i j).2) k| ≤ 17 * 2 ^ P.se := by
    intro k hk
    obtain ⟨hp, hi⟩ := sl_idx h0 hg hn hk
    unfold sd
    exact hEb _ hp _ hi (k % P.n) (Nat.mod_lt _ hn)
  obtain ⟨pp, pb⟩ := prodW_pack h3 h (kwOf groups) (d := denseE (conW P (kwOf groups)) P.con (Es.getD c.e []))
    (Er := sd groups P.n (fun p i j => (ed c.e p i j).1)) (Ei := sd groups P.n (fun p i j => (ed c.e p i j).2)) gG hGb e5r e5i hEb'
  have pp' : IsPack P.F (2 * kwOf groups * P.n) (prodW (conW P (kwOf groups)) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
      (ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD c.e [])))) (wd groups P.n (zr P td ed C c.e (c.pos / P.st))) :=
    pp.congr fun D hD => by
      rw [wd_dd groups hn _ hD]
      rfl
  have pb' : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (zr P td ed C c.e (c.pos / P.st)) D ∧ wd groups P.n (zr P td ed C c.e (c.pos / P.st)) D < 2 ^ P.F := by
    intro D hD
    rw [wd_dd groups hn _ hD]
    exact pb D hD
  have pr := h2 P (kwOf groups) _ (c.pos / P.st) _ h pp' pb' hr.le
  have e1 : nthL (EW.mk [] 0) (ewsOf P groups Es) c.e = ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD c.e [])) := by
    unfold ewsOf
    rw [nthL_eq, mapL_eq, getD_map' _ _ _ [] _ hce]
  have e0 : cornerP (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) c =
      rotW (conW P (kwOf groups)) (prodW (conW P (kwOf groups)) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
        (nthL (EW.mk [] 0) (ewsOf P groups Es) c.e)) (c.pos / P.st) := rfl
  rw [e0, e1]
  refine pr.congr fun D hD => ?_
  have hj := Nat.mod_lt D hn
  have e2 := rot_back hj hr.le
  show wd groups P.n (zr P td ed C c.e (c.pos / P.st)) (D / P.n * P.n + (D % P.n + c.pos / P.st) % P.n) = _
  rw [wd_rot groups hn _ D _ (Nat.mod_lt _ hn)]
  simp only [wd, zr, zc, e2, hCe, hrot]
def xs3 (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) : ℤ :=
  part im (zc P td ed C0 p i j) + part im (zc P td ed C1 p i j) + part im (zc P td ed C2 p i j)
def xv (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) : ℤ := xs3 P td ed C0 C1 C2 im p i j + 2 ^ (P.sX - 1) + 6 * 2 ^ P.sx * 2 ^ P.sX
theorem xint_part (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) :
    part im (Xint P td ed [C0, C1, C2] p i j) = (xs3 P td ed C0 C1 C2 im p i j + 2 ^ (P.sX - 1)) / 2 ^ P.sX := by
  cases im
  · show (Xint P td ed [C0, C1, C2] p i j).1 = ((zc P td ed C0 p i j).1 + (zc P td ed C1 p i j).1 + (zc P td ed C2 p i j).1 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    ring
  · show (Xint P td ed [C0, C1, C2] p i j).2 = ((zc P td ed C0 p i j).2 + (zc P td ed C1 p i j).2 + (zc P td ed C2 p i j).2 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    ring
theorem fin_digit (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) :
    xv P td ed C0 C1 C2 im p i j / 2 ^ P.sX = part im (Xint P td ed [C0, C1, C2] p i j) + 6 * 2 ^ P.sx := by
  unfold xv
  rw [xint_part, Int.add_mul_ediv_right _ _ (pow_ne_zero _ (by norm_num))]
end ProdW
theorem xWStmt (h0 : SlotStmt) (h2 : RotWStmt) (h3 : MulWStmt) (h4 : CornerWStmt) (h5 : DenseEStmt) : XWStmt := by
  intro P groups T td Es ed a offs s h hg h9 hT hB hl hE hs
  obtain ⟨c0, c1, c2, C0, C1, C2, hcs, hCs, hp0, hp1, hp2, he0, he1, he2, hC0, hC1, hC2⟩ := ProdW.cornersA_eq P a s
  obtain ⟨-, -, -, -, hs2, hs3, hs0⟩ := hs
  have hF := h.F_pos
  have hn := h.n_pos
  have l0 : c0.e < Es.length := by rw [he0, hl]; exact hs0
  have l1 : c1.e < Es.length := by rw [he1, hl]; exact hs2
  have l2 : c2.e < Es.length := by rw [he2, hl]; exact hs3
  have q0 := ProdW.cornerP_pack h0 h2 h3 h4 h5 h hg h9 hT hB c0 C0 hC0 hp0 l0 (hE _ l0).1 (hE _ l0).2
  have q1 := ProdW.cornerP_pack h0 h2 h3 h4 h5 h hg h9 hT hB c1 C1 hC1 hp1 l1 (hE _ l1).1 (hE _ l1).2
  have q2 := ProdW.cornerP_pack h0 h2 h3 h4 h5 h hg h9 hT hB c2 C2 hC2 hp2 l2 (hE _ l2).1 (hE _ l2).2
  have f0 := cornerOf_fine h c0.pos c0.Al c0.Bl c0.Ac c0.Bc c0.e hp0
  have f1 := cornerOf_fine h c1.pos c1.Al c1.Bl c1.Ac c1.Bc c1.e hp1
  have f2 := cornerOf_fine h c2.pos c2.Al c2.Bl c2.Ac c2.Bc c2.e hp2
  rw [← hC0] at f0
  rw [← hC1] at f1
  rw [← hC2] at f2
  have b0 : EBd P groups (ed C0.e) := by rw [f0.2]; exact (hE _ l0).2
  have b1 : EBd P groups (ed C1.e) := by rw [f1.2]; exact (hE _ l1).2
  have b2 : EBd P groups (ed C2.e) := by rw [f2.2]; exact (hE _ l2).2
  have hX : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hY : (0 : ℤ) < 2 ^ P.se := by positivity
  have hXY : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := mul_pos hX hY
  have e4 : (2 : ℤ) ^ (P.sm + P.se + 2) = 4 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have eXx : (2 : ℤ) ^ P.sX * 2 ^ P.sx = 2 * (2 ^ P.sm * 2 ^ P.se) := by rw [← pow_add, h.sX_add, pow_succ, pow_add]; ring
  have hsum : P.sX + (P.sx + 4) = P.sm + P.se + 5 := by have := h.sX_add; omega
  have e32 : (2 : ℤ) ^ (P.sX + (P.sx + 4)) = 32 * (2 ^ P.sm * 2 ^ P.se) := by rw [hsum, pow_add, pow_add]; ring
  have hsF : P.sX + (P.sx + 4) ≤ P.F := by have := h.smse; omega
  have hr2 : (2 : ℤ) ^ (P.sX - 1) ≤ 2 ^ P.sm * 2 ^ P.se := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := h.sX_add; have := h.sx_lo; omega)
  have hr0 : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
  have crn : ((2 ^ (P.sX - 1) : ℕ) : ℤ) = 2 ^ (P.sX - 1) := by norm_num
  have prnd : IsPack P.F (2 * kwOf groups * P.n) (2 ^ (P.sX - 1) * rep P.F (2 * kwOf groups * P.n)) (fun _ => 2 ^ (P.sX - 1)) :=
    (const_pack hF (2 * kwOf groups * P.n) (2 ^ (P.sX - 1))).congr fun _ _ => crn
  have psum := (((q0.add q1).add q2).add prnd).congr (g := wd groups P.n (ProdW.xv P td ed C0 C1 C2)) fun D _ => by
    simp only [wd, ProdW.xv, ProdW.xs3]
    rw [e4]
    linear_combination (-6 : ℤ) * eXx
  have bd : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (ProdW.xv P td ed C0 C1 C2) D ∧ wd groups P.n (ProdW.xv P td ed C0 C1 C2) D < 2 ^ (P.sX + (P.sx + 4)) := by
    intro D hD
    obtain ⟨hp, hi⟩ := ProdW.wd_idx h0 hg hD
    have z0 := ProdW.zc_bd h td ed hB f0.1 b0 hp hi (D % P.n)
    have z1 := ProdW.zc_bd h td ed hB f1.1 b1 hp hi (D % P.n)
    have z2 := ProdW.zc_bd h td ed hB f2.1 b2 hp hi (D % P.n)
    obtain ⟨u0, v0⟩ := ProdW.part_bd (decide (kwOf groups ≤ D / P.n)) _ _ z0.1 z0.2
    obtain ⟨u1, v1⟩ := ProdW.part_bd (decide (kwOf groups ≤ D / P.n)) _ _ z1.1 z1.2
    obtain ⟨u2, v2⟩ := ProdW.part_bd (decide (kwOf groups ≤ D / P.n)) _ _ z2.1 z2.2
    simp only [wd, ProdW.xv, ProdW.xs3]
    rw [e32]
    constructor <;> linarith
  have pm := IsPack.mask hF psum (fun D hD => (bd D hD).1) (fun D hD => lt_of_lt_of_le (bd D hD).2 (pow_le_pow_right₀ (by norm_num) hsF)) hsF
    (fun D hD => (bd D hD).2)
  rw [hcs, hCs, ProdW.xW_three, ProdW.cw_rnd, ProdW.cw_sX, ProdW.cw_mX]
  refine pm.congr fun D _ => ?_
  simp only [wd]
  exact ProdW.fin_digit P td ed C0 C1 C2 _ _ _ _
end
end E99Hoop.Slim.S03
end

section -- E99Hoop.Sound.BoundsA
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds.A
set_option maxRecDepth 100000 in
def ka20 : Key := ⟨2, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  7031750656, 198302498792377679872⟩
set_option maxRecDepth 100000 in
def ka10 : Key := ⟨1, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  731090489, 14240886424903773847⟩
set_option maxRecDepth 100000 in
def ka11 : Key := ⟨1, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094, 182583026, 182583026, 182583026, 210828719, 210828719, 210828719],
  2631925760, 100442521481348508549⟩
set_option maxRecDepth 100000 in
def ka02 : Key := ⟨0, [
  220779325, 220779325, 220779325, 662337964, 662337964, 662337964, 883117284, 883117284, 883117284, 1545455246, 1545455246, 1545455246, 1545455246,
  1545455246, 1545455246, 1987013878, 1987013878, 1987013878, 2649351856, 2649351856, 2649351856],
  1392508928, 196642291825743820226⟩
set_option maxRecDepth 100000 in
def ka01 : Key := ⟨0, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094, 182583026, 182583026, 182583026, 210828719, 210828719, 210828719],
  163997287, 28407985873512709488⟩
set_option maxRecDepth 100000 in
def kc40 : Key := ⟨4, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 16979738, 17301492, 16979738, 17301492, 17178729,
  17136880, 17504253, 17136880, 17581607, 17101079, 17581607],
  74644170211328, 61851932879148126568448⟩
set_option maxRecDepth 100000 in
def kc31 : Key := ⟨3, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  19187806240768, 23150663812505487278080⟩
set_option maxRecDepth 100000 in
def kc22 : Key := ⟨2, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068, 2029610695, 2073120685, 2029610695, 2776376176, 2700494109, 2776376176],
  1111016603648, 12248638064943142273024⟩
set_option maxRecDepth 100000 in
def kc21 : Key := ⟨2, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  91412758528, 1442535386564086936371⟩
set_option maxRecDepth 100000 in
def kc13 : Key := ⟨1, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15011903659, 15296368624,
  15011903659, 15296368624, 15187833022, 22087839849, 22561350213, 22087839849, 34888972629, 33935410430, 34888972629],
  415844270080, 8153460880579621814272⟩
set_option maxRecDepth 100000 in
def kc12 : Key := ⟨1, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068, 2029610695, 2073120685, 2029610695, 2776376176, 2700494109, 2776376176],
  34215034880, 865152297056977970790⟩
set_option maxRecDepth 100000 in
def kc11 : Key := ⟨1, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  2631925760, 102748364490562202501⟩
set_option maxRecDepth 100000 in
def kc04 : Key := ⟨0, [
  2912434552, 2919546822, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427, 144080111914,
  146810328207, 144080111914, 146810328207, 145768633427, 240377462822, 245530579681, 240377462822, 438427768444, 426444952235, 438427768444],
  220016410624, 15513711765989732909056⟩
set_option maxRecDepth 100000 in
def kc03 : Key := ⟨0, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15011903659, 15296368624,
  15011903659, 15296368624, 15187833022, 22087839849, 22561350213, 22087839849, 34888972629, 33935410430, 34888972629],
  18102616064, 1667585664263343466086⟩
set_option maxRecDepth 100000 in
def kc02 : Key := ⟨0, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068, 2029610695, 2073120685, 2029610695, 2776376176, 2700494109, 2776376176],
  1392508928, 201069510403434112614⟩
set_option maxRecDepth 100000 in
def kc01 : Key := ⟨0, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  163997287, 28832260987208029175⟩
set_option maxRecDepth 100000 in
def keys : List Key := [ka20, ka10, ka11, ka02, ka01, kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01]
set_option maxRecDepth 100000 in
def n0 : List (ℤ × ℕ) := [
  (-950, 8740), (7790, 9050), (16840, 10364), (27204, 12631), (39835, 15793), (55628, 16497), (72125, 16814), (88939, 17008), (105947, 17008),
  (121069, 15122), (133333, 12264), (144201, 10868), (154685, 10596), (165281, 10951), (176232, 12182), (188414, 14315), (202729, 17055),
  (219784, 17411), (237195, 17849), (255044, 17849), (272366, 17322), (287963, 15597), (302459, 14496), (316905, 14591)]
set_option maxRecDepth 100000 in
def n1 : List (ℤ × ℕ) := [
  (331496, 15214), (346710, 16698), (363408, 18181), (381589, 20103), (401692, 20426), (422118, 20426), (440244, 18126), (456886, 16642),
  (473286, 16763), (490049, 17013), (507062, 17891), (524953, 19752), (544705, 21074), (565779, 21074), (584689, 18910), (601743, 17054),
  (617995, 16439), (634434, 17086), (651520, 18115), (669635, 19346), (688981, 19346), (707985, 19004), (725568, 17583), (742227, 16659)]
set_option maxRecDepth 100000 in
def n2 : List (ℤ × ℕ) := [
  (758886, 16659), (775249, 16363), (791116, 15867), (806925, 15962), (822887, 16740), (839627, 17979), (857606, 17979), (875371, 17765),
  (891601, 16230), (905534, 13933), (917138, 11604), (926568, 9430), (934938, 8370), (943016, 8237), (951253, 8791), (960044, 10261), (970305, 12125),
  (982430, 12125), (991694, 9264), (998547, 6853), (1003625, 5078), (1007736, 4111), (1011322, 3635), (1014957, 3660)]
set_option maxRecDepth 100000 in
def n3 : List (ℤ × ℕ) := [
  (1018617, 4269), (1022886, 5462), (1028348, 7359), (1035707, 10171), (1045878, 12135), (1058013, 12135), (1067180, 9167), (1074002, 6822),
  (1079112, 5110), (1083130, 4018), (1086462, 3332), (1089327, 2865), (1092051, 2775), (1094826, 2775), (1097165, 3382), (1100547, 4169),
  (1104716, 5310), (1110026, 6842), (1116868, 8804), (1125672, 11244), (1136916, 14219), (1151135, 14219), (1162728, 11593), (1172417, 9689)]
set_option maxRecDepth 100000 in
def n4 : List (ℤ × ℕ) := [
  (1181491, 9175), (1190666, 9401), (1200067, 10579), (1210646, 12523), (1223169, 12523), (1235435, 12266), (1246035, 10600), (1255938, 9903),
  (1265574, 9708), (1275282, 10226), (1285508, 11434), (1296942, 13358), (1310300, 15934), (1326234, 15934), (1341473, 15272), (1356745, 15403),
  (1372148, 15560), (1387708, 15560), (1401137, 13429), (1414119, 13145), (1427264, 13805), (1441069, 15422), (1456491, 17157), (1473648, 18808)]
set_option maxRecDepth 100000 in
def n5 : List (ℤ × ℕ) := [
  (1492456, 18808), (1509893, 17437), (1525504, 15611), (1540681, 15448), (1556129, 16101), (1572230, 17492), (1589722, 17492), (1607114, 17392),
  (1623834, 16720), (1640333, 16562), (1656895, 16564), (1673459, 17116), (1690575, 17967), (1708542, 17967), (1725357, 16815), (1741010, 15653),
  (1756422, 15425), (1771847, 16400), (1788247, 18141), (1806388, 18482), (1824870, 18482), (1841237, 16367), (1856001, 14764), (1869288, 13287)]
set_option maxRecDepth 100000 in
def n6 : List (ℤ × ℕ) := [
  (1882022, 13083), (1895105, 13953), (1909058, 16007), (1925065, 16007), (1940123, 15222), (1955345, 15899), (1971244, 15899), (1986154, 14910),
  (1999013, 12859), (2010135, 11122), (2019996, 9861), (2029439, 9599), (2039038, 9888), (2048926, 10857), (2059783, 12427), (2072210, 12427),
  (2084190, 11980), (2094436, 10246), (2103653, 9217), (2112627, 9015), (2121642, 9761), (2131403, 11462), (2142865, 14160), (2157025, 14160)]
set_option maxRecDepth 100000 in
def n7 : List (ℤ × ℕ) := [
  (2168173, 11148), (2176729, 8556), (2183455, 6726), (2188677, 5222), (2192694, 4017), (2195192, 2633), (2197825, 2633), (2200072, 2247),
  (2202149, 2091), (2204240, 2158), (2206398, 2476), (2208874, 3051), (2211925, 3928), (2215853, 5190), (2221043, 6962), (2228005, 9415),
  (2237420, 12739), (2250159, 12739), (2259344, 9185), (2265968, 6624), (2270898, 4930), (2274593, 3695), (2277535, 2942), (2280080, 2587)]
set_option maxRecDepth 100000 in
def n8 : List (ℤ × ℕ) := [
  (2282667, 2621), (2285288, 3068), (2288356, 3917), (2292273, 5238), (2297511, 7154), (2304665, 9817), (2314482, 10626), (2325108, 10626),
  (2334830, 9722), (2343091, 8261), (2350875, 7983), (2358858, 8314), (2367172, 9485), (2376657, 11460), (2388117, 14174), (2402291, 16652),
  (2418943, 17596), (2436539, 18164), (2454703, 18164), (2471038, 16335), (2486722, 15873), (2502595, 16191), (2518786, 16293), (2535079, 16315)]
set_option maxRecDepth 100000 in
def n9 : List (ℤ × ℕ) := [
  (2551394, 16569), (2567963, 17572), (2585535, 19167), (2604702, 19167), (2623652, 18950), (2641337, 17685), (2658428, 17091), (2674524, 16365),
  (2690889, 17054), (2707943, 18986), (2726929, 21165), (2748094, 21165), (2767877, 19783), (2785496, 17619), (2802434, 16938), (2818924, 16761),
  (2835685, 16803), (2852488, 18040), (2870528, 20271), (2890799, 20271), (2910545, 19746), (2928520, 17975), (2945251, 16731), (2960170, 14919)]
set_option maxRecDepth 100000 in
def n10 : List (ℤ × ℕ) := [
  (2974643, 14610), (2989253, 14772), (3004025, 15733), (3019758, 17302), (3037060, 17475), (3054535, 17806), (3072341, 17806), (3089607, 17266),
  (3104037, 14430), (3116226, 12189), (3127243, 11017), (3137684, 10613), (3148297, 10998), (3159295, 12383), (3171678, 14834), (3186512, 16691),
  (3203203, 16691), (3219891, 16731), (3236622, 16731), (3252358, 15736), (3265142, 12784), (3275726, 10584), (3284914, 9188), (3293072, 8740)]
set_option maxRecDepth 100000 in
def n11 : List (ℤ × ℕ) := [
  (3301812, 8740)]
set_option maxRecDepth 100000 in
theorem ok0 : ∀ n ∈ n0, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n0.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok1 : ∀ n ∈ n1, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n1.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok2 : ∀ n ∈ n2, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n2.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok3 : ∀ n ∈ n3, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n3.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok4 : ∀ n ∈ n4, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n4.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok5 : ∀ n ∈ n5, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n5.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok6 : ∀ n ∈ n6, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n6.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok7 : ∀ n ∈ n7, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n7.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok8 : ∀ n ∈ n8, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n8.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok9 : ∀ n ∈ n9, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n9.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok10 : ∀ n ∈ n10, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n10.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok11 : ∀ n ∈ n11, nodeOK tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n11.all (nodeOK tableA keys) = true)
set_option maxRecDepth 100000 in
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4 ++ (n5 ++ (n6 ++ (n7 ++ (n8 ++ (n9 ++ (n10 ++ (n11)))))))))))
set_option maxRecDepth 100000 in
theorem ok : ∀ n ∈ nodes, nodeOK tableA keys n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact ok0 n hn
  · exact ok1 n hn
  · exact ok2 n hn
  · exact ok3 n hn
  · exact ok4 n hn
  · exact ok5 n hn
  · exact ok6 n hn
  · exact ok7 n hn
  · exact ok8 n hn
  · exact ok9 n hn
  · exact ok10 n hn
  · exact ok11 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem rows : ∀ r ∈ tableA, RowOK r ∧ RowN r := by decide +kernel
end E99Hoop.Sound.Bounds.A
namespace E99Hoop.Sound
open Bounds in
set_option maxRecDepth 100000 in
theorem stepBounds_A : StepBounds (tableA.map IntWave.toCoef) constA := by
  refine stepBounds_of_check A.spans_nodes A.rows A.ok 35593114 9149459 (by decide +kernel) (by decide +kernel)
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [A.kc40, A.kc31, A.kc22, A.kc21, A.kc13, A.kc12, A.kc11, A.kc04, A.kc03, A.kc02, A.kc01, A.ka20, A.ka10, A.ka11, A.ka02, A.ka01, constA]
end E99Hoop.Sound
end

section -- E99Hoop.Sound.BoundsR
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds.R
set_option maxRecDepth 100000 in
def ka20 : Key := ⟨2, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  7272923136, 230584300921369395200⟩
set_option maxRecDepth 100000 in
def ka10 : Key := ⟨1, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  817306738, 15845753159316504838⟩
set_option maxRecDepth 100000 in
def ka11 : Key := ⟨1, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094, 182583026, 182583026, 182583026, 210828719, 210828719, 210828719],
  2942304256, 108466855153412163502⟩
set_option maxRecDepth 100000 in
def ka02 : Key := ⟨0, [
  220779325, 220779325, 220779325, 662337964, 662337964, 662337964, 883117284, 883117284, 883117284, 1545455246, 1545455246, 1545455246, 1545455246,
  1545455246, 1545455246, 1987013878, 1987013878, 1987013878, 2649351856, 2649351856, 2649351856],
  1665138688, 163991554815277913866⟩
set_option maxRecDepth 100000 in
def ka01 : Key := ⟨0, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094, 182583026, 182583026, 182583026, 210828719, 210828719, 210828719],
  194615706, 25954568911709339123⟩
set_option maxRecDepth 100000 in
def kc40 : Key := ⟨4, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738, 17178729,
  17136880, 17504253, 17136880, 17581607, 17101079, 17581607],
  74540919029760, 63973308447624725004288⟩
set_option maxRecDepth 100000 in
def kc31 : Key := ⟨3, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  19339025580032, 25880781935414500917248⟩
set_option maxRecDepth 100000 in
def kc22 : Key := ⟨2, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747, 1593749541,
  1564110747, 1582441068, 2029610695, 2073120685, 2029610695, 2776376176, 2700494109, 2776376176],
  1149121855488, 14646714794525383983104⟩
set_option maxRecDepth 100000 in
def kc21 : Key := ⟨2, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  94548000768, 1711857850040246389964⟩
set_option maxRecDepth 100000 in
def kc13 : Key := ⟨1, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624, 15011903659,
  15296368624, 15011903659, 15187833022, 22087839849, 22561350213, 22087839849, 34888972629, 33935410430, 34888972629],
  464884072448, 8374821809464136433664⟩
set_option maxRecDepth 100000 in
def kc12 : Key := ⟨1, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747, 1593749541,
  1564110747, 1582441068, 2029610695, 2073120685, 2029610695, 2776376176, 2700494109, 2776376176],
  38249955328, 905735134019138984345⟩
set_option maxRecDepth 100000 in
def kc11 : Key := ⟨1, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  2942304256, 110311529560783118663⟩
set_option maxRecDepth 100000 in
def kc04 : Key := ⟨0, [
  2912434552, 2919546822, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427, 146810328207,
  144080111914, 146810328207, 144080111914, 145768633427, 240377462822, 245530579681, 240377462822, 438427768444, 426444952235, 438427768444],
  263091912704, 11234067140889116934144⟩
set_option maxRecDepth 100000 in
def kc03 : Key := ⟨0, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624, 15011903659,
  15296368624, 15011903659, 15187833022, 22087839849, 22561350213, 22087839849, 34888972629, 33935410430, 34888972629],
  21646802944, 1272825341085959061504⟩
set_option maxRecDepth 100000 in
def kc02 : Key := ⟨0, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747, 1593749541,
  1564110747, 1582441068, 2029610695, 2073120685, 2029610695, 2776376176, 2700494109, 2776376176],
  1665138688, 166389631544860155576⟩
set_option maxRecDepth 100000 in
def kc01 : Key := ⟨0, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697, 186497168, 190495221, 186497168, 220936993, 214898490, 220936993],
  194615706, 26212823328741272846⟩
set_option maxRecDepth 100000 in
def keys : List Key := [ka20, ka10, ka11, ka02, ka01, kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01]
set_option maxRecDepth 100000 in
def n0 : List (ℤ × ℕ) := [
  (-950, 2206), (1256, 2234), (3490, 2555), (6045, 3166), (9211, 4110), (13321, 5469), (18790, 7353), (26143, 9845), (35988, 12957), (48945, 12957),
  (60012, 11067), (67883, 7871), (73670, 5787), (77962, 4292), (81354, 3392), (84293, 3008), (87301, 3037), (90338, 3472), (93810, 4352),
  (98162, 5697), (103859, 7527), (111386, 10041), (121427, 11208), (132635, 12894)]
set_option maxRecDepth 100000 in
def n1 : List (ℤ × ℕ) := [
  (145529, 12894), (157246, 11717), (168461, 11349), (179810, 11526), (191336, 12063), (203399, 13194), (216593, 15111), (231704, 17027),
  (248731, 17027), (264731, 16292), (281023, 16915), (297938, 16915), (314550, 16612), (329943, 15393), (345091, 15496), (360587, 15871),
  (376458, 17199), (393657, 19534), (413191, 20772), (433963, 20772), (453847, 19884), (472683, 18836), (491173, 18670), (509843, 19272)]
set_option maxRecDepth 100000 in
def n2 : List (ℤ × ℕ) := [
  (529115, 19692), (548807, 19692), (567407, 18990), (586397, 19211), (605608, 19211), (624497, 19148), (643645, 20110), (663755, 20110),
  (683623, 19868), (701837, 18214), (719126, 17289), (736022, 17283), (753305, 17659), (770964, 17659), (788360, 17760), (806120, 18820),
  (824940, 18820), (843274, 18334), (860872, 17598), (877176, 16304), (892350, 15174), (906305, 13955), (919044, 12739), (931086, 12368)]
set_option maxRecDepth 100000 in
def n3 : List (ℤ × ℕ) := [
  (943454, 12703), (956157, 14097), (970254, 14097), (983389, 13135), (993575, 10186), (1001986, 8411), (1009473, 7613), (1017086, 7982),
  (1025068, 9532), (1034600, 12240), (1046840, 12610), (1059450, 12610), (1069713, 10263), (1078443, 8730), (1086427, 7984), (1094389, 7994),
  (1102383, 8526), (1110909, 9746), (1120655, 11383), (1132038, 13570), (1145608, 13570), (1157225, 11617), (1166644, 9419), (1174824, 8180)]
set_option maxRecDepth 100000 in
def n4 : List (ℤ × ℕ) := [
  (1182547, 7818), (1190365, 8301), (1198666, 9810), (1208476, 12284), (1220760, 13958), (1234718, 13958), (1248194, 13605), (1261799, 13781),
  (1275580, 14307), (1289887, 14660), (1304547, 14922), (1319469, 15188), (1334657, 15802), (1350459, 17049), (1367508, 18651), (1386159, 18761),
  (1404920, 18761), (1422990, 18070), (1440529, 17539), (1457966, 17656), (1475622, 17807), (1493429, 18954), (1512383, 19807), (1532190, 19807)]
set_option maxRecDepth 100000 in
def n5 : List (ℤ × ℕ) := [
  (1551134, 18944), (1569539, 18609), (1588148, 18623), (1606771, 19078), (1625849, 20603), (1646452, 20603), (1666885, 20433), (1685831, 18946),
  (1704408, 18577), (1722471, 18581), (1741052, 18878), (1759930, 19965), (1779895, 19965), (1798628, 18733), (1816078, 17450), (1833418, 17620),
  (1851038, 17850), (1868888, 18535), (1887423, 19117), (1906540, 19117), (1924717, 18177), (1941831, 17114), (1957497, 15666), (1972429, 14932)]
set_option maxRecDepth 100000 in
def n6 : List (ℤ × ℕ) := [
  (1987173, 14744), (2001632, 14459), (2015860, 14228), (2029301, 13441), (2042724, 13425), (2056149, 13941), (2070090, 13941), (2082891, 12801),
  (2092958, 10067), (2101120, 8162), (2108448, 7378), (2115826, 7387), (2123213, 8195), (2131408, 10024), (2141432, 13087), (2154519, 13087),
  (2166694, 12175), (2177120, 10426), (2185921, 8801), (2193704, 7783), (2201250, 7638), (2208888, 7959), (2216847, 8879), (2225726, 10497)]
set_option maxRecDepth 100000 in
def n7 : List (ℤ × ℕ) := [
  (2236223, 12875), (2249098, 12875), (2260479, 11381), (2269285, 8806), (2276539, 7254), (2283322, 6913), (2290235, 7521), (2297756, 9179),
  (2306935, 11878), (2318813, 14251), (2333064, 14251), (2345707, 12643), (2357908, 12221), (2370129, 12341), (2382470, 13270), (2395740, 14622),
  (2410362, 15945), (2426307, 17361), (2443668, 18279), (2461947, 19203), (2481150, 19203), (2498739, 17589), (2516170, 17671), (2533841, 17671)]
set_option maxRecDepth 100000 in
def n8 : List (ℤ × ℕ) := [
  (2550694, 16853), (2567458, 17243), (2584701, 17777), (2602478, 19216), (2621694, 19772), (2641466, 19772), (2660607, 19141), (2679570, 19080),
  (2698650, 19080), (2717073, 18889), (2735962, 19273), (2755235, 19273), (2774484, 19249), (2792976, 18492), (2811251, 18662), (2829913, 19471),
  (2849384, 20631), (2870015, 20631), (2890449, 20434), (2908576, 18127), (2924807, 16231), (2940257, 15450), (2955377, 15406), (2970783, 15946)]
set_option maxRecDepth 100000 in
def n9 : List (ℤ × ℕ) := [
  (2986729, 17777), (3004506, 17777), (3020415, 16295), (3036710, 16592), (3053302, 16592), (3069268, 15966), (3083372, 14104), (3095912, 12540),
  (3107383, 11471), (3118475, 11317), (3129792, 11413), (3141205, 12261), (3153466, 13117), (3166583, 13117), (3177867, 11284), (3186442, 8575),
  (3192864, 6422), (3197714, 4850), (3201518, 3804), (3204622, 3104), (3207368, 2774), (3210142, 2806), (3212948, 3269), (3216217, 4199)]
set_option maxRecDepth 100000 in
def n10 : List (ℤ × ℕ) := [
  (3220416, 5702), (3226118, 7971), (3234089, 11291), (3245380, 12542), (3257922, 12542), (3267811, 9889), (3275103, 7292), (3280575, 5472),
  (3284655, 4080), (3287834, 3179), (3290361, 2527), (3292597, 2236), (3293295, 2204), (3295499, 2204)]
set_option maxRecDepth 100000 in
theorem ok0 : ∀ n ∈ n0, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n0.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok1 : ∀ n ∈ n1, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n1.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok2 : ∀ n ∈ n2, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n2.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok3 : ∀ n ∈ n3, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n3.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok4 : ∀ n ∈ n4, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n4.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok5 : ∀ n ∈ n5, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n5.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok6 : ∀ n ∈ n6, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n6.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok7 : ∀ n ∈ n7, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n7.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok8 : ∀ n ∈ n8, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n8.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok9 : ∀ n ∈ n9, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n9.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
theorem ok10 : ∀ n ∈ n10, nodeOK tableR keys n = true := List.all_eq_true.1 (by decide +kernel : n10.all (nodeOK tableR keys) = true)
set_option maxRecDepth 100000 in
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4 ++ (n5 ++ (n6 ++ (n7 ++ (n8 ++ (n9 ++ (n10))))))))))
set_option maxRecDepth 100000 in
theorem ok : ∀ n ∈ nodes, nodeOK tableR keys n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact ok0 n hn
  · exact ok1 n hn
  · exact ok2 n hn
  · exact ok3 n hn
  · exact ok4 n hn
  · exact ok5 n hn
  · exact ok6 n hn
  · exact ok7 n hn
  · exact ok8 n hn
  · exact ok9 n hn
  · exact ok10 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem rows : ∀ r ∈ tableR, RowOK r ∧ RowN r := by decide +kernel
end E99Hoop.Sound.Bounds.R
namespace E99Hoop.Sound
open Bounds in
set_option maxRecDepth 100000 in
theorem stepBounds_R : StepBounds (tableR.map IntWave.toCoef) constR := by
  refine stepBounds_of_check R.spans_nodes R.rows R.ok 35543880 9221566 (by decide +kernel) (by decide +kernel)
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [R.kc40, R.kc31, R.kc22, R.kc21, R.kc13, R.kc12, R.kc11, R.kc04, R.kc03, R.kc02, R.kc01, R.ka20, R.ka10, R.ka11, R.ka02, R.ka01, constR]
end E99Hoop.Sound
end

section -- E99Hoop.Slim.S02.CircF
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
noncomputable section
structure CP where
  F0 : Nat
  b0 : Nat
  m0 : Nat
  s : Nat
  bc : Nat
  a : Nat
  t : Nat
  F : Nat
  sm : Nat
variable (Q : Par) (k : CP)
def cotD (co si y : Nat) : Nat :=
  (fun A B S : Nat => Nat.sub (Nat.add (Nat.pow 2 k.bc) (Nat.div (Nat.shiftLeft (Nat.sub A S) k.s) (Nat.sub B S))) (Nat.div (Nat.shiftLeft (Nat.sub S A) k.s) (Nat.sub B S)))
    (digN k.F0 co y) (digN k.F0 si y) (Nat.pow 2 k.s)
def baseD (co si N x : Nat) : List Nat :=
  [cotD k co si (Nat.mod (Nat.mul 3 x) N), digN k.F0 co (Nat.mod (Nat.mul 6 x) N), digN k.F0 si (Nat.mod (Nat.mul 6 x) N), digN k.F0 co (Nat.mod (Nat.mul 12 x) N),
    digN k.F0 si (Nat.mod (Nat.mul 12 x) N), digN k.F0 co (Nat.mod (Nat.mul 18 x) N), digN k.F0 si (Nat.mod (Nat.mul 18 x) N)]
def biases : List Nat := [Nat.pow 2 k.bc, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s]
def baseR (co si N mm h r : Nat) : List Pr :=
  (fun l : List (List Nat) => zipL (fun (i β : Nat) => (fun x : Nat => Pr.mk x (Nat.sub (Nat.mul (Nat.mul 2 β) (rep Q.F h)) x)) (catL Q.F (mapL (fun b : List Nat => nthL 0 b i) l)))
      (iota 0 7) (biases k)) (mapL (fun i : Nat => baseD k co si N (Nat.add r (Nat.mul mm i))) (iota 0 h))
def coefs (f : ℤ × ℤ → ℤ) (w : IntWave) : List ℤ :=
  [Int.mul 3 (f w.c), f (w.α.getD 0 (0, 0)), f (w.β.getD 0 (0, 0)), f (w.α.getD 1 (0, 0)), f (w.β.getD 1 (0, 0)), f (w.α.getD 2 (0, 0)), f (w.β.getD 2 (0, 0))]
def comb (C : List ℤ) (R : List Pr) : Nat := sumL (zipL (fun (z : ℤ) (x : Pr) => Nat.add (Nat.mul (Int.toNat z) x.re) (Nat.mul (Int.toNat (Int.neg z)) x.im)) C R)
def biasS (C : List ℤ) (B : List Nat) : Nat := sumL (zipL (fun (z : ℤ) (β : Nat) => Nat.mul (Int.natAbs z) β) C B)
def kk (w : IntWave) : Nat := Nat.mul (Sound.Bounds.KI (Int.natAbs w.p)) (Sound.Bounds.KI (Int.natAbs w.q))
def mu (w : IntWave) : Nat := Nat.div (Nat.mul (Nat.pow 2 k.a) 506306251562500) (kk w)
def rowG (h : Nat) (R : List Pr) (C : List ℤ) (μ : Nat) : Nat :=
  Nat.mul (rep (Nat.mul h Q.F) 6) (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul μ (comb C R)) (Nat.mul (Nat.add (Nat.pow 2 (Nat.add (Nat.add Q.sm 2) k.t)) (Nat.pow 2 (Nat.sub k.t 1))) (rep Q.F h)))
    (Nat.mul (Nat.mul μ (biasS C (biases k))) (rep Q.F h))) k.t) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.add Q.sm 3)) 1) (rep Q.F h)))
def sgE (e : Pr) : Pr :=
  Pr.mk (Nat.add e.re (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul 47 Q.F) Q.c)) (Nat.mul (Nat.mul 3 (Nat.pow 2 Q.se)) (rep (Nat.mul 47 Q.F) Q.c))))
    (Nat.add e.im (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul 47 Q.F) Q.c)) (Nat.mul (Nat.pow 2 (Nat.add Q.se 1)) (rep (Nat.mul 47 Q.F) Q.c))))
def cuts (G : Pr) (e : List Pr) : List Pr := mapL (cutX Q.con) (prodC Q.con G (mapL (sgE Q) e))
def join (l : List Nat) : Nat := catL (Nat.mul k.F Q.c) (mapL (fun y : Nat => Nat.mod y (Nat.sub (Nat.pow 2 (Nat.sub (Nat.mul 48 Q.F) k.F)) 1)) l)
def poleN (w : IntWave) (z : Nat) : Nat :=
  (fun D : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 z) 506306251562500) (Nat.mul 7952612221854180428156873215033002147388781540663 (Nat.pow 2 k.sm))) D) (Nat.mul 2 D))
    (Nat.mul (Nat.mul 3 (kk w)) (Nat.pow 2 180))
def jas (w : IntWave) : List ℤ :=
  [Int.sub (Int.mul 2 w.q) w.p, Int.sub w.q (Int.mul 2 w.p), Int.sub (Int.neg w.p) w.q, Int.sub w.p (Int.mul 2 w.q), Int.sub (Int.mul 2 w.p) w.q, Int.add w.p w.q]
def poleR (h : Nat) (w : IntWave) (x : ℤ) : Nat :=
  catL (Nat.mul k.F h) (mapL (fun j : ℤ => (fun z : ℤ => Nat.sub (Nat.add (Nat.pow 2 k.sm) (poleN k w (Int.toNat z))) (poleN k w (Int.toNat (Int.neg z)))) (Int.mul x j)) (jas w))
def rowO (h r : Nat) (w : IntWave) (x : ℤ) (l : List Nat) : Nat :=
  @Nat.rec (fun _ => Nat)
    (Nat.sub (Nat.add (join Q k l) (poleR k h w x)) (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))
      (Nat.mul (Nat.pow 2 k.sm) (rep (Nat.mul k.F h) 6))))
    (fun _ _ => Nat.sub (join Q k l) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))) r
def waveF (h r : Nat) (R : List Pr) (w : IntWave) (e : List Pr) : Pr :=
  (fun l : List Pr => Pr.mk (rowO Q k h r w w.c.1 (mapL Pr.re l)) (rowO Q k h r w w.c.2 (mapL Pr.im l)))
    (cuts Q (Pr.mk (rowG Q k h R (coefs (fun z : ℤ × ℤ => z.2) w) (mu k w)) (rowG Q k h R (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) (mu k w))) e)
def wavesI (gs : List (List IntWave)) : List (List PairCert.Wave) := mapL (mapL (fun w : IntWave => PairCert.Wave.mk (Int.natAbs w.q) (decide (0 ≤ w.q)))) gs
def offF (f : Nat) : Off :=
  (fun w : Cs => (fun g : Nat → Nat => Off.mk f (g w.c) (g w.s))
    (fun v : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.pow 2 (Nat.add Q.su 1)) 7952612221854180428156873215033002147388781540663) v) (Nat.mul 3 (Nat.pow 2 320))) (Nat.mul 6 (Nat.pow 2 320)))) (csU f)
def classF (G : Glob) (gs : List (List IntWave)) (co si N mm h r : Nat) : List (List Pr) :=
  (fun (R : List Pr) (o : Off) =>
    zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveF Q k h r R) g e) gs
      (eTable Q.con G.groups (mapL (powers Q.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks Q.con G.sinT G.cosT o.x1 o.x2))))
    (baseR Q k co si N mm h r) (offF Q (Nat.mul r (Nat.pow 2 (Nat.sub 20 Q.L))))
def circF (G : Glob) (gs : List (List IntWave)) : Circ :=
  (fun (q : Pr) (N n : Nat) => (fun co si : Nat => mapL (classF Q k G gs co si N (Nat.div N n) (Nat.div n 6)) (iota 0 (Nat.div N n)))
      (rowC k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im) (rowSn k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im))
    (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0) (Nat.mul 12 (Nat.pow 2 Q.L)) (Nat.mul Q.c Q.nc)
def coefF (su f : Nat) : Nat := Nat.div (Nat.add (Nat.pow 2 su) (Nat.div f 2)) f
def facsF (j M x : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → Nat → List Nat) (fun _ _ => List.nil) (fun _ ih j x => List.cons x (ih (Nat.add j 2) (Nat.mul (Nat.mul x (Nat.succ j)) (Nat.add j 2)))) M j x
def globF (P : Par) (J b m M : Nat) (tr : Trig) (groups : List (List PairCert.Wave)) : Glob :=
  (fun (q : Pr) (r : Nat) (c s : List Nat) =>
      Glob.mk (rowSn P.F (Nat.pow 2 P.su) (Nat.mul b m) q.re q.im) (rowC P.F (Nat.pow 2 P.su) (Nat.mul b m) q.re q.im) (takeL c M) (takeL s M)
        (Nat.mul (Nat.add (nthL 0 c M) (Nat.pow 2 (Nat.add P.su 1))) r) (Nat.mul (Nat.add (nthL 0 s M) (Nat.pow 2 (Nat.add P.su 1))) r)
        (Nat.mul (Nat.mul 3 (Nat.pow 2 P.su)) r) (Nat.mul (Nat.pow 2 (Nat.add P.su 1)) r) tr groups)
    (quarter P.F (Nat.pow 2 P.su) J b m) (rep P.F P.c) (mapL (coefF P.su) (facsF 0 (Nat.succ M) 1)) (mapL (coefF P.su) (facsF 1 (Nat.succ M) 1))
end
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S04.B15A
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04
namespace Num_.A15
def ka20 : Key := ⟨2, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  4875878400, 175686790558009769590⟩
def ka10 : Key := ⟨1, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217],
  534540744, 14443800609714578915⟩
def ka11 : Key := ⟨1, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  1924346676, 93119164084085816557⟩
def ka02 : Key := ⟨0, [
  220779325, 220779325, 220779325, 662337964, 662337964, 662337964, 883117284, 883117284, 883117284, 1545455246, 1545455246, 1545455246, 1545455246,
  1545455246, 1545455246],
  1045849703, 142537991457553705336⟩
def ka01 : Key := ⟨0, [
  60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  137803858, 23814746599159031136⟩
def kc40 : Key := ⟨4, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 16979738, 17301492, 16979738, 17301492, 17178729],
  62914796978176, 42888679971374707507200⟩
def kc31 : Key := ⟨3, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  14427986329600, 16926732362035884562841⟩
def kc22 : Key := ⟨2, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068],
  770388787200, 9199391269558953390899⟩
def kc21 : Key := ⟨2, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  63386419200, 1212135553083454636687⟩
def kc13 : Key := ⟨1, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15011903659, 15296368624,
  15011903659, 15296368624, 15187833022],
  304046774682, 5668684453850945211596⟩
def kc12 : Key := ⟨1, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068],
  25016506778, 700791807360225865891⟩
def kc11 : Key := ⟨1, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  1924346676, 94742477562572257099⟩
def kc04 : Key := ⟨0, [
  2912434552, 2919546822, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427, 144080111914,
  146810328207, 144080111914, 146810328207, 145768633427],
  165244252980, 7885983091510833315840⟩
def kc03 : Key := ⟨0, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15011903659, 15296368624,
  15011903659, 15296368624, 15187833022],
  13596046132, 1011066042680020524072⟩
def kc02 : Key := ⟨0, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068],
  1045849703, 144843834466767399288⟩
def kc01 : Key := ⟨0, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  137803858, 24109894504338383962⟩
def keys : List Key := [ka20, ka10, ka11, ka02, ka01, kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01]
def n0 : List (ℤ × ℕ) := [
  (-950, 9265), (8315, 9530), (17845, 9688), (27533, 10041), (37574, 10515), (48089, 10772), (58861, 10998), (69859, 11391), (81250, 11996),
  (93246, 12906), (106152, 14220), (120372, 14220), (133950, 13578), (146204, 12254), (157387, 11183), (167442, 10055), (176743, 9301), (185591, 8848),
  (194350, 8987), (203337, 9245), (212582, 9768), (222350, 10673), (233023, 12015), (245038, 13471)]
def n1 : List (ℤ × ℕ) := [
  (258509, 15397), (273906, 15875), (289781, 15875), (303621, 13840), (316285, 12664), (327976, 11691), (338652, 10676), (349293, 10653),
  (359946, 10933), (370879, 11888), (382767, 13451), (396218, 15017), (411235, 16288), (427523, 16288), (442241, 14718), (455978, 13737),
  (468923, 13199), (482122, 13411), (495533, 13553), (509086, 14270), (523356, 15638), (538994, 15638), (554008, 15014), (568945, 14937)]
def n2 : List (ℤ × ℕ) := [
  (583074, 14129), (596140, 13066), (609069, 12930), (621999, 13381), (635380, 14542), (649922, 15703), (665625, 15703), (681071, 15446),
  (695084, 14013), (707680, 12596), (719762, 12082), (731138, 11376), (742447, 11538), (753985, 11786), (765771, 12518), (778289, 13793),
  (792082, 15211), (807293, 15486), (822779, 15486), (837229, 14450), (850970, 13741), (864168, 13198), (875822, 11654), (886176, 10354)]
def n3 : List (ℤ × ℕ) := [
  (895302, 9126), (903655, 8353), (911719, 8123), (919842, 8151), (927993, 8596), (936589, 9317), (945906, 10249), (956155, 10249), (965745, 9590),
  (973217, 7472), (979040, 5823), (983744, 4704), (987747, 4003), (991290, 3543), (994756, 3501), (998257, 3787), (1002044, 4410), (1006454, 5386),
  (1011840, 6761), (1018601, 8610), (1027211, 10705), (1037916, 10705), (1046746, 8830), (1054138, 7392)]
def n4 : List (ℤ × ℕ) := [
  (1060283, 6145), (1065387, 5104), (1069633, 4246), (1073296, 3663), (1076386, 3090), (1079129, 2743), (1081707, 2578), (1084145, 2507),
  (1086652, 2574), (1089226, 2799), (1092025, 3184), (1095209, 3184), (1097119, 4128), (1101247, 5019), (1106266, 6173), (1112439, 7622),
  (1120061, 9360), (1129421, 11245), (1140666, 12654), (1153320, 12763), (1166083, 12851), (1178934, 13086), (1192020, 13086), (1205020, 13000)]
def n5 : List (ℤ × ℕ) := [
  (1216655, 11635), (1227794, 11210), (1239004, 11453), (1250457, 12429), (1262886, 13894), (1276780, 15481), (1292261, 16481), (1308742, 16481),
  (1324390, 15648), (1339332, 14942), (1353925, 14593), (1368174, 14338), (1382512, 15058), (1397570, 16430), (1414000, 17136), (1431136, 17136),
  (1447488, 16352), (1462896, 15408), (1477933, 15037), (1492569, 15012), (1507581, 15845), (1523426, 16324), (1539750, 16324), (1555704, 15954)]
def n6 : List (ℤ × ℕ) := [
  (1571268, 15564), (1586086, 14818), (1600896, 15072), (1615968, 15151), (1631119, 15183), (1646302, 15183), (1661228, 14926), (1676016, 14788),
  (1690661, 15081), (1705742, 15193), (1720935, 15695), (1736630, 16018), (1752648, 16380), (1769028, 16380), (1784903, 15875), (1799927, 15024),
  (1814539, 15024), (1829563, 15433), (1844996, 16259), (1861255, 17291), (1878546, 17291), (1894697, 16151), (1909842, 15145), (1924130, 14347)]
def n7 : List (ℤ × ℕ) := [
  (1938477, 14572), (1953049, 14989), (1968038, 15748), (1983786, 16083), (1999869, 16083), (2015436, 15567), (2029299, 13863), (2041790, 12491),
  (2053286, 11496), (2064117, 11118), (2075235, 11571), (2086806, 12789), (2099595, 12789), (2112377, 12782), (2124756, 12663), (2137419, 12820),
  (2150239, 12820), (2161662, 11423), (2171400, 9738), (2179379, 7979), (2185701, 6322), (2190830, 5129), (2195109, 4279), (2198568, 3459)]
def n8 : List (ℤ × ℕ) := [
  (2201394, 2826), (2203817, 2423), (2205936, 2119), (2207847, 1911), (2209700, 1893), (2211593, 1931), (2213524, 2085), (2215609, 2353),
  (2217962, 2740), (2220702, 3259), (2223961, 3928), (2227889, 4768), (2232657, 5804), (2238461, 7067), (2245528, 8584), (2254112, 10372),
  (2264484, 10372), (2273270, 8786), (2280100, 6830), (2285413, 5313), (2289694, 4281), (2293056, 3362), (2295846, 2790), (2298320, 2474)]
def n9 : List (ℤ × ℕ) := [
  (2300708, 2425), (2303133, 2566), (2305699, 2958), (2308657, 3618), (2312275, 4595), (2316870, 5967), (2322837, 7811), (2330648, 10190),
  (2340838, 10190), (2350615, 9777), (2359359, 8744), (2367579, 8220), (2375411, 7927), (2383338, 7947), (2391285, 8441), (2399726, 9364),
  (2409090, 10628), (2419718, 12120), (2431838, 13607), (2445445, 14020), (2459465, 14694), (2474159, 15553), (2489712, 15553), (2504558, 14846)]
def n10 : List (ℤ × ℕ) := [
  (2517781, 13223), (2529735, 11954), (2541311, 11576), (2552580, 11395), (2563975, 11538), (2575513, 12000), (2587513, 12820), (2600333, 14313),
  (2614646, 15940), (2630586, 15940), (2645913, 15327), (2660102, 14189), (2673212, 13110), (2685670, 12832), (2698502, 13243), (2711745, 14252),
  (2725997, 14943), (2740940, 15354), (2756294, 15458), (2771752, 15458), (2785934, 14182), (2799283, 13349), (2812407, 13124), (2825385, 13169)]
def n11 : List (ℤ × ℕ) := [
  (2838554, 13734), (2852288, 15030), (2867318, 16113), (2883431, 16113), (2898222, 14791), (2911464, 13242), (2922990, 11526), (2933863, 10873),
  (2944492, 10666), (2955158, 10972), (2966130, 11709), (2977839, 12812), (2990651, 14314), (3004965, 16171), (3021136, 16171), (3036159, 15023),
  (3049297, 13138), (3061190, 11893), (3071824, 10634), (3081586, 9762), (3090819, 9233), (3099846, 9055), (3108901, 9103), (3118004, 9497)]
def n12 : List (ℤ × ℕ) := [
  (3127501, 10312), (3137813, 11498), (3149311, 12785), (3162096, 13986), (3176082, 13986), (3189759, 13677), (3202146, 12387), (3213813, 11667),
  (3225051, 11238), (3235764, 10713), (3246464, 10700), (3256963, 10499), (3266897, 9934), (3276382, 9485), (3285814, 9432), (3293295, 9265),
  (3302560, 9265)]
set_option maxRecDepth 100000 in
theorem ok0 : ∀ n ∈ n0, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n0.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok1 : ∀ n ∈ n1, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n1.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok2 : ∀ n ∈ n2, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n2.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok3 : ∀ n ∈ n3, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n3.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok4 : ∀ n ∈ n4, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n4.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok5 : ∀ n ∈ n5, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n5.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok6 : ∀ n ∈ n6, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n6.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok7 : ∀ n ∈ n7, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n7.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok8 : ∀ n ∈ n8, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n8.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok9 : ∀ n ∈ n9, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n9.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok10 : ∀ n ∈ n10, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n10.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok11 : ∀ n ∈ n11, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n11.all (nodeOK W15b198.tableA keys) = true)
set_option maxRecDepth 100000 in
theorem ok12 : ∀ n ∈ n12, nodeOK W15b198.tableA keys n = true := List.all_eq_true.1 (by decide +kernel : n12.all (nodeOK W15b198.tableA keys) = true)
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4 ++ (n5 ++ (n6 ++ (n7 ++ (n8 ++ (n9 ++ (n10 ++ (n11 ++ (n12))))))))))))
theorem ok : ∀ n ∈ nodes, nodeOK W15b198.tableA keys n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact ok0 n hn
  · exact ok1 n hn
  · exact ok2 n hn
  · exact ok3 n hn
  · exact ok4 n hn
  · exact ok5 n hn
  · exact ok6 n hn
  · exact ok7 n hn
  · exact ok8 n hn
  · exact ok9 n hn
  · exact ok10 n hn
  · exact ok11 n hn
  · exact ok12 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem rows : ∀ r ∈ W15b198.tableA, RowOK r ∧ RowN r := by decide +kernel
set_option maxRecDepth 100000 in
theorem bounds : StepBounds (W15b198.tableA.map IntWave.toCoef) constA15 := by
  refine stepBounds_of_check spans_nodes rows ok 30000113 6879800 (by decide +kernel) (by decide +kernel)
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01, ka20, ka10, ka11, ka02, ka01, constA15]
end Num_.A15
theorem stepBounds_A15 : StepBounds (W15b198.tableA.map IntWave.toCoef) constA15 := Num_.A15.bounds
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.B15R
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04
namespace Num_.R15
def IsSum (r a b : IntWave) : Prop :=
  (a.p = r.p ∧ a.q = r.q ∧ b.p = r.p ∧ b.q = r.q) ∧ (r.α.length = 3 ∧ a.α.length = 3 ∧ b.α.length = 3) ∧
    (r.c.1 = a.c.1 + b.c.1 ∧ r.c.2 = a.c.2 + b.c.2) ∧
    (∀ j < 3, (r.α.getD j (0, 0)).1 = (a.α.getD j (0, 0)).1 + (b.α.getD j (0, 0)).1 ∧
      (r.α.getD j (0, 0)).2 = (a.α.getD j (0, 0)).2 + (b.α.getD j (0, 0)).2) ∧
    ∀ j < 3, (r.β.getD j (0, 0)).1 = (a.β.getD j (0, 0)).1 + (b.β.getD j (0, 0)).1 ∧
      (r.β.getD j (0, 0)).2 = (a.β.getD j (0, 0)).2 + (b.β.getD j (0, 0)).2
theorem coef20_sum {x y z : ℤ × ℤ} (h1 : x.1 = y.1 + z.1) (h2 : x.2 = y.2 + z.2) : coef20 x = coef20 y + coef20 z := by
  apply Complex.ext
  · simp only [coef20, Complex.add_re]
    rw [h1]
    push_cast
    ring
  · simp only [coef20, Complex.add_im]
    rw [h2]
    push_cast
    ring
variable {r a b : IntWave}
theorem IsSum.k_eq (h : IsSum r a b) : a.toCoef.k = r.toCoef.k ∧ b.toCoef.k = r.toCoef.k := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
  constructor
  · simp only [WaveCoef.k, IntWave.toCoef, h1, h2]
  · simp only [WaveCoef.k, IntWave.toCoef, h3, h4]
theorem IsSum.trigU_eq (h : IsSum r a b) (u : R2d) : r.toCoef.trigU u = a.toCoef.trigU u + b.toCoef.trigU u := by
  obtain ⟨-, ⟨l0, l1, l2⟩, -, hα, hβ⟩ := h
  simp only [WaveCoef.trigU, IntWave.toCoef]
  rw [l0, l1, l2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [coef20_sum (hα j hj').1 (hα j hj').2, coef20_sum (hβ j hj').1 (hβ j hj').2]
  ring
theorem IsSum.wt_eq (h : IsSum r a b) (t : ℝ) : wt r.toCoef t = wt a.toCoef t + wt b.toCoef t := by
  have hc : r.toCoef.c = a.toCoef.c + b.toCoef.c := coef20_sum h.2.2.1.1 h.2.2.1.2
  simp only [wt, WaveCoef.W]
  rw [h.trigU_eq, h.k_eq.1, h.k_eq.2, hc]
  ring
theorem IsSum.iter (h : IsSum r a b) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt r.toCoef) t = iteratedDeriv j (wt a.toCoef) t + iteratedDeriv j (wt b.toCoef) t := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, h.wt_eq]
  | succ j ih =>
    have h1 := (hasDerivAt_wt a.toCoef j t).add (hasDerivAt_wt b.toCoef j t)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt r.toCoef) = fun x : ℝ => iteratedDeriv j (wt a.toCoef) x + iteratedDeriv j (wt b.toCoef) x from funext ih]
    exact h1.deriv
theorem derivSum_split (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum ((l ++ r :: l').map IntWave.toCoef) j i t ≤ derivSum ((l ++ a :: b :: l').map IntWave.toCoef) j i t := by
  have hp := Real.pi_pos
  have h1 : (π * ‖r.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt r.toCoef) t‖ ≤ (π * ‖a.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt a.toCoef) t‖ +
      (π * ‖b.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt b.toCoef) t‖ := by
    rw [h.k_eq.1, h.k_eq.2, h.iter, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith
theorem derivSum_split_changed (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum (((l ++ r :: l').map IntWave.toCoef).map changed) j i t ≤ derivSum (((l ++ a :: b :: l').map IntWave.toCoef).map changed) j i t := by
  have hp := Real.pi_pos
  have ea : kerB a.toCoef.p.natAbs * kerB a.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.1, h.1.2.1]
  have eb : kerB b.toCoef.p.natAbs * kerB b.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.2.2.1, h.1.2.2.2]
  have h1 : (π * ‖(changed r.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed r.toCoef)) t‖ ≤
      (π * ‖(changed a.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed a.toCoef)) t‖ +
      (π * ‖(changed b.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed b.toCoef)) t‖ := by
    rw [k_changed, k_changed, k_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, ea, eb, h.k_eq.1, h.k_eq.2, h.iter, add_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith
theorem stepBounds_split (l l' : List IntWave) (h : IsSum r a b) {C : StepConst} (hC : StepBounds ((l ++ a :: b :: l').map IntWave.toCoef) C) :
    StepBounds ((l ++ r :: l').map IntWave.toCoef) C := by
  have d := derivSum_split l l' h
  have d' := derivSum_split_changed l l' h
  exact ⟨fun t => (d _ _ t).trans (hC.h20 t), fun t => (d _ _ t).trans (hC.h10 t), fun t => (d _ _ t).trans (hC.h11 t), fun t => (d _ _ t).trans (hC.h02 t),
    fun t => (d _ _ t).trans (hC.h01 t), fun t => (d' _ _ t).trans (hC.k40 t), fun t => (d' _ _ t).trans (hC.k31 t), fun t => (d' _ _ t).trans (hC.k22 t),
    fun t => (d' _ _ t).trans (hC.k21 t), fun t => (d' _ _ t).trans (hC.k13 t), fun t => (d' _ _ t).trans (hC.k12 t), fun t => (d' _ _ t).trans (hC.k11 t),
    fun t => (d' _ _ t).trans (hC.k04 t), fun t => (d' _ _ t).trans (hC.k03 t), fun t => (d' _ _ t).trans (hC.k02 t), fun t => (d' _ _ t).trans (hC.k01 t)⟩
def pre : List IntWave := [
  ⟨-1, 0, (19184, 8197), [(-4814, -1702), (-743, -465), (137, -282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩,
  ⟨1, 1, (19184, 8197), [(4814, 1702), (743, 465), (-137, 282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩]
def wR : IntWave := ⟨0, 1, (25488, -16762), [(0, 0), (0, 0), (0, 0)], [(-36615, 5921), (-15103, 3120), (-5299, -1496)]⟩
def wA : IntWave := ⟨0, 1, (12744, -8381), [(0, 0), (0, 0), (0, 0)], [(-18308, 2960), (-7552, 1560), (-2650, -748)]⟩
def wB : IntWave := ⟨0, 1, (12744, -8381), [(0, 0), (0, 0), (0, 0)], [(-18307, 2961), (-7551, 1560), (-2649, -748)]⟩
def post : List IntWave := [
  ⟨-2, -1, (0, 787), [(4969, 0), (991, 0), (-960, 0)], [(0, -5432), (0, -2369), (0, -1085)]⟩,
  ⟨-1, 1, (2457, 1343), [(-6, -2834), (1375, 349), (381, -72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨1, 2, (2457, 1343), [(6, 2834), (-1375, -349), (-381, 72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨-2, 0, (1326, 250), [(-584, 536), (-639, 205), (-194, -198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨2, 2, (1326, 250), [(584, -536), (639, -205), (194, 198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨0, 2, (720, -1226), [(0, 0), (0, 0), (0, 0)], [(-9835, -6968), (596, -3653), (319, -554)]⟩,
  ⟨-3, -1, (-186, 72), [(-1587, 269), (1281, 29), (527, 279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨3, 2, (-186, 72), [(1587, -269), (-1281, -29), (-527, -279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨-2, 1, (79, 596), [(185, -285), (136, 215), (-40, 649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨2, 3, (79, 596), [(-185, 285), (-136, -215), (40, -649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨-1, 2, (644, 508), [(694, 664), (-640, 355), (97, -181)], [(2021, -2626), (701, -405), (-4, 383)]⟩,
  ⟨1, 3, (644, 508), [(-694, -664), (640, -355), (-97, 181)], [(2021, -2626), (701, -405), (-4, 383)]⟩]
def tabS : List IntWave := pre ++ wA :: wB :: post
theorem tab_eq : W15b198.tableR = pre ++ wR :: post := rfl
theorem isSum : IsSum wR wA wB := by unfold IsSum; decide
def ka20 : Key := ⟨2, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217],
  5364514816, 213059894051345321164⟩
def ka10 : Key := ⟨1, [
  16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217, 16777217,
  16777217],
  522773391, 16177794552643276767⟩
def ka11 : Key := ⟨1, [
  60861010, 60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  1881984205, 90259918752660836057⟩
def ka02 : Key := ⟨0, [
  220779325, 220779325, 220779325, 220779325, 662337964, 662337964, 662337964, 883117284, 883117284, 883117284, 1545455246, 1545455246, 1545455246,
  1545455246, 1545455246, 1545455246],
  859412890, 122965995995347871072⟩
def ka01 : Key := ⟨0, [
  60861010, 60861010, 60861010, 60861010, 105414360, 105414360, 105414360, 121722018, 121722018, 121722018, 161023094, 161023094, 161023094, 161023094,
  161023094, 161023094],
  134490358, 22043859168082914181⟩
def kc40 : Key := ⟨4, [
  16818187, 16859258, 16818187, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738,
  17178729],
  57823528484864, 47186771340549033033728⟩
def kc31 : Key := ⟨3, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  12550970277888, 16554108131746951620198⟩
def kc22 : Key := ⟨2, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  847593340928, 7559475721406174252236⟩
def kc21 : Key := ⟨2, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  69738692608, 1182989697446993545134⟩
def kc13 : Key := ⟨1, [
  802854642, 804815242, 802854642, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624,
  15011903659, 15296368624, 15011903659, 15187833022],
  297353504359, 4410616508023953791385⟩
def kc12 : Key := ⟨1, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  24465794663, 595829833580818517196⟩
def kc11 : Key := ⟨1, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  1881984205, 91256042932641151844⟩
def kc04 : Key := ⟨0, [
  2912434552, 2919546822, 2912434552, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427,
  146810328207, 144080111914, 146810328207, 144080111914, 145768633427],
  135787236557, 6137231753323167822643⟩
def kc03 : Key := ⟨0, [
  802854642, 804815242, 802854642, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624,
  15011903659, 15296368624, 15011903659, 15187833022],
  11172367565, 817744164787544423137⟩
def kc02 : Key := ⟨0, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  859412890, 124275714824581249236⟩
def kc01 : Key := ⟨0, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  134490358, 22228326608820009697⟩
def keys : List Key := [ka20, ka10, ka11, ka02, ka01, kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01]
def n0 : List (ℤ × ℕ) := [
  (-950, 2029), (1079, 2037), (3116, 2093), (5209, 2268), (7477, 2536), (10013, 2865), (12878, 3253), (16131, 3761), (19892, 4495), (24387, 5557),
  (29944, 7045), (36989, 9050), (46039, 11655), (57694, 13606), (71300, 13606), (81830, 10530), (89701, 7871), (95704, 6003), (100439, 4735),
  (104210, 3771), (107416, 3206), (110405, 3076), (113481, 3276), (116757, 3872)]
def n1 : List (ℤ × ℕ) := [
  (120629, 4886), (125515, 6397), (131912, 8529), (140441, 11431), (151872, 11431), (162360, 10488), (171354, 8994), (179539, 8185), (187361, 8040),
  (195401, 8467), (203868, 9576), (213444, 11352), (224796, 13770), (238566, 16634), (255200, 17915), (273115, 18446), (291561, 18446),
  (309931, 18370), (327426, 17495), (344012, 16928), (360940, 17572), (378512, 19263), (397775, 19563), (417338, 19563)]
def n2 : List (ℤ × ℕ) := [
  (436286, 18948), (455153, 18867), (474016, 19045), (493061, 19526), (512587, 21116), (533703, 21218), (554921, 21218), (574376, 19455),
  (592864, 18928), (611792, 19370), (631162, 20555), (651717, 21977), (673694, 21977), (695565, 21871), (715272, 19707), (733433, 18161),
  (751285, 18119), (769404, 18489), (787893, 19362), (807255, 20661), (827916, 21096), (849012, 21096), (867202, 18190), (882443, 15241)]
def n3 : List (ℤ × ℕ) := [
  (895896, 13453), (908441, 12799), (921240, 13099), (934339, 14706), (949045, 16001), (965046, 16001), (979307, 14600), (993907, 14997),
  (1008904, 17189), (1026093, 17189), (1041397, 15304), (1055268, 13871), (1068339, 13146), (1081485, 13229), (1094714, 13229), (1107706, 13303),
  (1121009, 13310), (1134319, 14036), (1148355, 15757), (1164112, 16816), (1180928, 16816), (1194601, 13673), (1206469, 12218), (1218687, 12294)]
def n4 : List (ℤ × ℕ) := [
  (1230981, 14246), (1245227, 14246), (1259426, 14199), (1271938, 12512), (1284073, 12235), (1296308, 12729), (1309037, 14298), (1323335, 16776),
  (1340111, 19403), (1359514, 19434), (1378948, 19796), (1398744, 19796), (1417111, 18367), (1435153, 18248), (1453401, 18408), (1471809, 19371),
  (1491180, 21243), (1512423, 21243), (1533340, 20917), (1552260, 18920), (1570403, 18266), (1588669, 18706), (1607375, 20375), (1627750, 21241)]
def n5 : List (ℤ × ℕ) := [
  (1648991, 21509), (1670500, 21509), (1690171, 19671), (1708450, 18279), (1726456, 18312), (1744768, 19526), (1764294, 21736), (1786030, 21736),
  (1806846, 20816), (1825887, 19041), (1843873, 17986), (1861660, 18236), (1879896, 18716), (1898612, 19259), (1917871, 19681), (1937552, 19681),
  (1956533, 18981), (1972882, 16349), (1986520, 13638), (1998945, 12425), (2010772, 12159), (2022931, 12883), (2035814, 14672), (2050486, 14672)]
def n6 : List (ℤ × ℕ) := [
  (2063958, 13472), (2075916, 11958), (2087613, 12002), (2099615, 13650), (2113265, 16795), (2130060, 16795), (2145369, 15309), (2159317, 13948),
  (2172489, 13172), (2185331, 13224), (2198555, 13224), (2211488, 12933), (2224306, 13083), (2237389, 13709), (2251098, 15362), (2266460, 16961),
  (2283421, 16961), (2298418, 14997), (2312615, 14416), (2327031, 15678), (2342709, 15678), (2357728, 15019), (2370628, 12900), (2383090, 12690)]
def n7 : List (ℤ × ℕ) := [
  (2395780, 13416), (2409196, 15206), (2424402, 17795), (2442197, 20748), (2462945, 21070), (2484015, 21070), (2503116, 19101), (2521560, 18444),
  (2539530, 18170), (2557700, 18238), (2575938, 19545), (2595483, 21859), (2617342, 21986), (2639328, 21986), (2659559, 20231), (2678521, 18962),
  (2696915, 18893), (2715808, 19369), (2735177, 20876), (2756053, 21261), (2777314, 21261), (2796930, 19616), (2815518, 19032), (2834550, 19250)]
def n8 : List (ℤ × ℕ) := [
  (2853800, 19411), (2873211, 19913), (2893124, 19913), (2912136, 19012), (2929480, 17344), (2946250, 16897), (2963147, 17362), (2980509, 18368),
  (2998877, 18368), (3016875, 18247), (3035122, 18247), (3052212, 17090), (3066109, 13897), (3077747, 11638), (3087647, 9900), (3096177, 8530),
  (3104070, 8015), (3112085, 8072), (3120157, 8822), (3128979, 10225), (3139204, 11917), (3151121, 11917), (3159824, 8703), (3166536, 6712)]
def n9 : List (ℤ × ℕ) := [
  (3171593, 5057), (3175523, 3930), (3178634, 3111), (3181283, 2649), (3183848, 2588), (3186436, 2795), (3189231, 3330), (3192561, 4214),
  (3196775, 5510), (3202285, 7309), (3209594, 9719), (3219313, 12806), (3232119, 12806), (3244693, 12574), (3254271, 9578), (3261762, 7491),
  (3267610, 5848), (3272368, 4758), (3276300, 3932), (3279645, 3345), (3282592, 2947), (3285255, 2663), (3287611, 2356), (3289710, 2099)]
def n10 : List (ℤ × ℕ) := [
  (3291738, 2028), (3293283, 2029), (3295312, 2029)]
set_option maxRecDepth 100000 in
theorem ok0 : ∀ n ∈ n0, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n0.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok1 : ∀ n ∈ n1, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n1.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok2 : ∀ n ∈ n2, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n2.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok3 : ∀ n ∈ n3, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n3.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok4 : ∀ n ∈ n4, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n4.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok5 : ∀ n ∈ n5, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n5.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok6 : ∀ n ∈ n6, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n6.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok7 : ∀ n ∈ n7, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n7.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok8 : ∀ n ∈ n8, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n8.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok9 : ∀ n ∈ n9, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n9.all (nodeOK tabS keys) = true)
set_option maxRecDepth 100000 in
theorem ok10 : ∀ n ∈ n10, nodeOK tabS keys n = true := List.all_eq_true.1 (by decide +kernel : n10.all (nodeOK tabS keys) = true)
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4 ++ (n5 ++ (n6 ++ (n7 ++ (n8 ++ (n9 ++ (n10))))))))))
theorem ok : ∀ n ∈ nodes, nodeOK tabS keys n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact ok0 n hn
  · exact ok1 n hn
  · exact ok2 n hn
  · exact ok3 n hn
  · exact ok4 n hn
  · exact ok5 n hn
  · exact ok6 n hn
  · exact ok7 n hn
  · exact ok8 n hn
  · exact ok9 n hn
  · exact ok10 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem rows : ∀ r ∈ tabS, RowOK r ∧ RowN r := by decide +kernel
set_option maxRecDepth 100000 in
theorem bounds : StepBounds (tabS.map IntWave.toCoef) constR15 := by
  refine stepBounds_of_check spans_nodes rows ok 27572407 5984769 (by decide +kernel) (by decide +kernel)
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [kc40, kc31, kc22, kc21, kc13, kc12, kc11, kc04, kc03, kc02, kc01, ka20, ka10, ka11, ka02, ka01, constR15]
end Num_.R15
theorem stepBounds_R15 : StepBounds (W15b198.tableR.map IntWave.toCoef) constR15 := by
  rw [Num_.R15.tab_eq]
  exact Num_.R15.stepBounds_split _ _ Num_.R15.isSum Num_.R15.bounds
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.FB
open E99Hoop.Sound.Bounds
namespace E99Hoop.Slim.S04.FB_
noncomputable section
def letN {β : Type} (x : ℕ) (f : ℕ → β) : β := @Nat.rec (fun _ => (ℕ → β) → β) (fun g => g 0) (fun k _ g => g (Nat.succ k)) x f
theorem letN_eq {β : Type} (x : ℕ) (f : ℕ → β) : letN x f = f x := by cases x <;> rfl
def letZ {β : Type} (x : ℤ) (f : ℤ → β) : β :=
  @Int.rec (fun _ => (ℤ → β) → β) (fun n g => letN n fun n : ℕ => g (Int.ofNat n)) (fun n g => letN n fun n : ℕ => g (Int.negSucc n)) x f
theorem letZ_eq {β : Type} (x : ℤ) (f : ℤ → β) : letZ x f = f x := by
  cases x with
  | ofNat n => exact letN_eq n fun n : ℕ => f (Int.ofNat n)
  | negSucc n => exact letN_eq n fun n : ℕ => f (Int.negSucc n)
def sn (m k : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) (Int.ofNat (Nat.sub m k)) (fun j _ => Int.negSucc j) (Nat.sub k m)
theorem sn_eq (m k : ℕ) : sn m k = Int.subNatNat m k := by
  have h : ∀ j : ℕ, k - m = j → sn m k = Int.subNatNat m k := by
    intro j hj
    have h1 : sn m k = @Nat.rec (fun _ => ℤ) (Int.ofNat (m - k)) (fun j _ => Int.negSucc j) (k - m) := rfl
    rw [h1, Int.subNatNat, hj]
    cases j <;> rfl
  exact h _ rfl
def nz (k : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) (Int.ofNat 0) (fun j _ => Int.negSucc j) k
theorem nz_eq (k : ℕ) : nz k = Int.negOfNat k := by cases k <;> rfl
def zadd (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.add m n)) (fun n => sn m (Nat.succ n)) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => sn n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a b
theorem zadd_eq (a b : ℤ) : zadd a b = a + b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact sn_eq m (Nat.succ n)
  | negSucc m => cases b with
    | ofNat n => exact sn_eq n (Nat.succ m)
    | negSucc n => rfl
def zneg (a : ℤ) : ℤ := @Int.rec (fun _ => ℤ) (fun n => nz n) (fun n => Int.ofNat (Nat.succ n)) a
theorem zneg_eq (a : ℤ) : zneg a = -a := by
  cases a with
  | ofNat n => exact nz_eq n
  | negSucc n => rfl
def zsub (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => sn m n) (fun n => Int.ofNat (Nat.add m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.negSucc (Nat.add m n)) (fun n => sn n m) b) a b
theorem zsub_eq (a b : ℤ) : zsub a b = a - b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n =>
      refine (sn_eq m n).trans ?_
      rw [Int.subNatNat_eq_coe]
      rfl
    | negSucc n => rfl
  | negSucc m => cases b with
    | ofNat n =>
      have h : zsub (Int.negSucc m) (Int.ofNat n) = Int.negSucc (m + n) := rfl
      rw [h, Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]
      push_cast
      ring
    | negSucc n =>
      refine (sn_eq n m).trans ?_
      rw [Int.subNatNat_eq_coe, Int.negSucc_eq, Int.negSucc_eq]
      ring
def zmul (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.mul m n)) (fun n => nz (Nat.mul m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => nz (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a b
theorem zmul_eq (a b : ℤ) : zmul a b = a * b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact nz_eq _
  | negSucc m => cases b with
    | ofNat n => exact nz_eq _
    | negSucc n => rfl
def zml (c : ℕ) (b : ℤ) : ℤ := @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.mul c n)) (fun n => nz (Nat.mul c (Nat.succ n))) b
theorem zml_eq (c : ℕ) (b : ℤ) : zml c b = Int.ofNat c * b := by
  cases b with
  | ofNat n => rfl
  | negSucc n => exact nz_eq _
def nsh (k : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) (Int.ofNat 0) (fun j _ => Int.negSucc (Nat.shiftRight j 80)) k
theorem nsh_eq (k : ℕ) : nsh k = Int.shiftRight (Int.negOfNat k) 80 := by cases k <;> rfl
def zmu (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftRight (Nat.mul m n) 80)) (fun n => nsh (Nat.mul m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => nsh (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.shiftRight (Nat.mul (Nat.succ m) (Nat.succ n)) 80)) b) a b
theorem zmu_eq (a b : ℤ) : zmu a b = mu a b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact nsh_eq _
  | negSucc m => cases b with
    | ofNat n => exact nsh_eq _
    | negSucc n => rfl
def zdiv (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.div m n)) (fun n => nz (Nat.div m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => @Nat.rec (fun _ => ℤ) (Int.ofNat 0) (fun j _ => Int.negSucc (Nat.div m (Nat.succ j))) n)
      (fun n => Int.ofNat (Nat.succ (Nat.div m (Nat.succ n)))) b) a b
theorem zdiv_eq (a b : ℤ) : zdiv a b = Int.ediv a b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact nz_eq _
  | negSucc m => cases b with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl
def zdv (a b : ℤ) : ℤ := zdiv (zml 1208925819614629174706176 a) b
theorem zdv_eq (a b : ℤ) : zdv a b = dv a b := by
  rw [zdv, zdiv_eq, zml_eq, mul_comm]
  rfl
def zabs (a : ℤ) : ℕ := @Int.rec (fun _ => ℕ) (fun n => n) (fun n => Nat.succ n) a
theorem zabs_eq (a : ℤ) : zabs a = Int.natAbs a := by cases a <;> rfl
theorem mu_zero (Y : ℤ) : mu Y 0 = 0 := by
  have h : Int.mul Y 0 = 0 := Int.mul_zero Y
  rw [mu, h]
  rfl
def expGo (Y : ℤ) (m : ℕ) : ℕ → ℤ → ℤ → ℤ → (ℤ → ℤ → Bool) → Bool :=
  @Nat.rec (fun _ => ℕ → ℤ → ℤ → ℤ → (ℤ → ℤ → Bool) → Bool) (fun _ _ c d K => K c d)
    (fun _ ih k a c d K => letN (Nat.succ k) fun k₁ : ℕ => letZ (zdiv (zmu Y a) (Int.ofNat k₁)) fun b : ℤ => letN (Nat.succ k₁) fun k₂ : ℕ =>
      letZ (zneg (zdiv (zmu Y b) (Int.ofNat k₂))) fun a' : ℤ => letZ (zadd c a) fun c' : ℤ => letZ (zadd d b) fun d' : ℤ => ih k₂ a' c' d' K) m
theorem expGo_succ (Y : ℤ) (m k : ℕ) (a c d : ℤ) (K : ℤ → ℤ → Bool) : expGo Y (m + 1) k a c d K =
    letN (Nat.succ k) fun k₁ : ℕ => letZ (zdiv (zmu Y a) (Int.ofNat k₁)) fun b : ℤ => letN (Nat.succ k₁) fun k₂ : ℕ =>
      letZ (zneg (zdiv (zmu Y b) (Int.ofNat k₂))) fun a' : ℤ => letZ (zadd c a) fun c' : ℤ => letZ (zadd d b) fun d' : ℤ => expGo Y m k₂ a' c' d' K := rfl
theorem expN_succ (Y : ℤ) (k : ℕ) : expN Y (k + 1) =
    (⟨-(Int.ediv (mu Y (expN Y k).1.im) (Int.ofNat (Nat.succ k))), Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k))⟩,
      ⟨(expN Y k).2.re + (expN Y k).1.re, (expN Y k).2.im + (expN Y k).1.im⟩) := rfl
theorem ediv_zero' (b : ℤ) : Int.ediv 0 b = 0 := Int.zero_ediv b
theorem expGo_eq (Y : ℤ) (K : ℤ → ℤ → Bool) (m : ℕ) : ∀ k : ℕ, (expN Y k).1.im = 0 →
    expGo Y m k (expN Y k).1.re (expN Y k).2.re (expN Y k).2.im K = K (expN Y (k + 2 * m)).2.re (expN Y (k + 2 * m)).2.im := by
  induction m with
  | zero => exact fun k _ => rfl
  | succ m ih =>
    intro k hk
    have r1 : (expN Y (k + 1)).1.re = 0 := by
      rw [expN_succ]
      simp only [hk, mu_zero, ediv_zero', neg_zero]
    have i1 : (expN Y (k + 1)).1.im = Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k)) := rfl
    have i2 : (expN Y (k + 1 + 1)).1.im = 0 := by
      rw [expN_succ]
      simp only [r1, mu_zero, ediv_zero']
    have r2 : (expN Y (k + 1 + 1)).1.re =
        -(Int.ediv (mu Y (Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k)))) (Int.ofNat (Nat.succ (Nat.succ k)))) := rfl
    have c2 : (expN Y (k + 1 + 1)).2.re = (expN Y k).2.re + (expN Y k).1.re := by
      have h : (expN Y (k + 1 + 1)).2.re = (expN Y k).2.re + (expN Y k).1.re + (expN Y (k + 1)).1.re := rfl
      rw [h, r1, add_zero]
    have d2 : (expN Y (k + 1 + 1)).2.im = (expN Y k).2.im + Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k)) := by
      have h : (expN Y (k + 1 + 1)).2.im = (expN Y k).2.im + (expN Y k).1.im + (expN Y (k + 1)).1.im := rfl
      rw [h, hk, add_zero, i1]
    have h2 := ih (k + 1 + 1) i2
    rw [r2, c2, d2] at h2
    rw [show k + 2 * (m + 1) = k + 1 + 1 + 2 * m by ring, ← h2, expGo_succ]
    simp only [letN_eq, letZ_eq, zneg_eq, zdiv_eq, zmu_eq, zadd_eq]
def expF (Y : ℤ) (K : ℤ → ℤ → Bool) : Bool := expGo Y 20 0 (Int.ofNat 1208925819614629174706176) (Int.ofNat 0) (Int.ofNat 0) K
theorem expF_eq (Y : ℤ) (K : ℤ → ℤ → Bool) : expF Y K = K (expI Y).re (expI Y).im := by
  have h := expGo_eq Y K 20 0 rfl
  rw [show 0 + 2 * 20 = 40 from rfl] at h
  exact h
def cmF (a b c d : ℤ) (K : ℤ → ℤ → Bool) : Bool :=
  letZ (zsub (zmu a c) (zmu b d)) fun x : ℤ => letZ (zadd (zmu a d) (zmu b c)) fun y : ℤ => K x y
theorem cmF_eq (u v : CI) (K : ℤ → ℤ → Bool) : cmF u.re u.im v.re v.im K = K (CI.mul u v).re (CI.mul u v).im := by
  simp only [cmF, letZ_eq, zsub_eq, zadd_eq, zmu_eq]
  rfl
def powF (a b : ℤ) (K : List CI → Bool) : Bool :=
  cmF a b a b fun a2 b2 : ℤ => cmF a b a2 b2 fun a3 b3 : ℤ => cmF a2 b2 a2 b2 fun a4 b4 : ℤ =>
    K [⟨Int.ofNat 1208925819614629174706176, Int.ofNat 0⟩, ⟨a, b⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩]
theorem powF_eq (u : CI) (K : List CI → Bool) : powF u.re u.im K = K (powL u) := by
  rw [powF, cmF_eq, cmF_eq, cmF_eq]
  rfl
def mkF (T : ℤ) (K : Node → Bool) : Bool :=
  expF (zmul T (Int.ofNat 1152921504606846976)) fun a b : ℤ => cmF a b a b fun a2 b2 : ℤ => cmF a b a2 b2 fun a3 b3 : ℤ =>
    cmF a3 b3 a3 b3 fun a6 b6 : ℤ => cmF a6 b6 a6 b6 fun a12 b12 : ℤ => cmF a6 b6 a12 b12 fun a18 b18 : ℤ =>
      letZ (zmu (Int.ofNat 3797952473636338580790842) (Int.ofNat 697973647384795113131132)) fun ps : ℤ =>
        letZ (zmu (Int.ofNat 3797952473636338580790842) a) fun A : ℤ => letZ (zmu ps b) fun B : ℤ =>
          letZ (zmu (Int.ofNat 3797952473636338580790842) b) fun A' : ℤ => letZ (zmu ps a) fun B' : ℤ =>
            expF (zsub A B) fun u v : ℤ => powF u v fun U : List CI => expF (zml 2 B) fun u v : ℤ => powF u v fun V : List CI =>
              K ⟨A, B, A', B', U, V, ⟨a3, b3⟩, ⟨a6, b6⟩, ⟨a12, b12⟩, ⟨a18, b18⟩⟩
theorem mkF_eq (T : ℤ) (K : Node → Bool) : mkF T K = K (mkNode T) := by
  have h1 : zmul T (Int.ofNat 1152921504606846976) = T * 1152921504606846976 := zmul_eq _ _
  rw [mkF, h1, expF_eq, cmF_eq, cmF_eq, cmF_eq, cmF_eq, cmF_eq]
  simp only [letZ_eq, zmu_eq, zsub_eq, zml_eq, expF_eq, powF_eq]
  rfl
structure FW where
  p : ℤ
  q : ℤ
  c1 : ℤ
  c2 : ℤ
  a1 : ℤ
  a1' : ℤ
  a2 : ℤ
  a2' : ℤ
  a3 : ℤ
  a3' : ℤ
  b1 : ℤ
  b1' : ℤ
  b2 : ℤ
  b2' : ℤ
  b3 : ℤ
  b3' : ℤ
def FW.toWave (r : FW) : IntWave := ⟨r.p, r.q, (r.c1, r.c2), [(r.a1, r.a1'), (r.a2, r.a2'), (r.a3, r.a3')], [(r.b1, r.b1'), (r.b2, r.b2'), (r.b3, r.b3')]⟩
def onCI (c : CI) (K : ℤ → ℤ → Bool) : Bool := @CI.rec (fun _ => Bool) (fun x y => K x y) c
theorem onCI_eq (c : CI) (K : ℤ → ℤ → Bool) : onCI c K = K c.re c.im := by cases c; rfl
def nthC (l : List CI) (n : ℕ) : CI :=
  @List.rec CI (fun _ => ℕ → CI) (fun _ => CI.one) (fun a _ ih n => @Nat.rec (fun _ => CI) a (fun k _ => ih k) n) l n
theorem nthC_eq (l : List CI) : ∀ n : ℕ, nthC l n = l.getD n CI.one := by
  induction l with
  | nil => exact fun n => rfl
  | cons a l ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact ih n
def pickF (l : List CI) (p : ℤ) (K : ℤ → ℤ → Bool) : Bool :=
  @Int.rec (fun _ => Bool) (fun n => onCI (nthC l n) K) (fun n => onCI (nthC l (Nat.succ n)) fun x y : ℤ => letZ (zneg y) fun y : ℤ => K x y) p
theorem pickF_eq (l : List CI) (p : ℤ) (K : ℤ → ℤ → Bool) : pickF l p K = K (pick l p).re (pick l p).im := by
  cases p with
  | ofNat n =>
    have h : pickF l (Int.ofNat n) K = onCI (nthC l n) K := rfl
    rw [h, onCI_eq, nthC_eq]
    rfl
  | negSucc n =>
    have h : pickF l (Int.negSucc n) K = onCI (nthC l (Nat.succ n)) fun x y : ℤ => letZ (zneg y) fun y : ℤ => K x y := rfl
    rw [h, onCI_eq, nthC_eq, letZ_eq, zneg_eq]
    rfl
def sinF (f a c s : ℤ) (K : ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  letZ (zmu a a) fun a2 : ℤ => letZ (zmu a c) fun s1 : ℤ => letZ (zneg (zadd (zmu a2 s) (zmu f c))) fun s2 : ℤ =>
    letZ (zsub (zml 3 (zmu (zmu a f) s)) (zmu (zadd (zmu a2 a) a) c)) fun s3 : ℤ =>
      letZ (zadd (zmu (zsub (zadd (zmu a2 a2) (zml 4 a2)) (zml 3 (zmu f f))) s) (zmu (zadd (zml 6 (zmu a2 f)) f) c)) fun s4 : ℤ => K s1 s2 s3 s4
theorem sinF_eq (f a c s : ℤ) (K : ℤ → ℤ → ℤ → ℤ → Bool) :
    sinF f a c s K = K (sinJ f a c s).s1 (sinJ f a c s).s2 (sinJ f a c s).s3 (sinJ f a c s).s4 := by
  simp only [sinF, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq, zneg_eq]
  rfl
def polF (c3 s3 S0 S1 S2 S3 S4 : ℤ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  letZ (zmu c3 S0) fun C0 : ℤ => letZ (zmu c3 S1) fun C1 : ℤ => letZ (zmu c3 S2) fun C2 : ℤ => letZ (zmu s3 S0) fun D0 : ℤ => letZ (zmu s3 S1) fun D1 : ℤ =>
  letZ (zml 3 C0) fun N0 : ℤ => letZ (zdv N0 s3) fun P0 : ℤ => letZ (zmu c3 P0) fun G0 : ℤ =>
  letZ (zsub (zml 3 (zsub C1 (zml 3 D0))) (zml 3 G0)) fun N1 : ℤ => letZ (zdv N1 s3) fun P1 : ℤ => letZ (zmu c3 P1) fun G1 : ℤ =>
  letZ (zsub (zml 3 (zsub (zsub C2 (zml 6 D1)) (zml 9 C0))) (zsub (zml 6 G1) (zml 9 N0))) fun N2 : ℤ => letZ (zdv N2 s3) fun P2 : ℤ =>
  letZ (zsub (zml 3 (zadd (zsub (zsub (zmu c3 S3) (zml 9 (zmu s3 S2))) (zml 27 C1)) (zml 27 D0)))
    (zsub (zsub (zml 9 (zmu c3 P2)) (zml 27 N1)) (zml 27 G0))) fun N3 : ℤ => letZ (zdv N3 s3) fun P3 : ℤ =>
  letZ (zdv (zsub (zml 3 (zadd (zadd (zsub (zsub (zmu c3 S4) (zml 12 (zmu s3 S3))) (zml 54 C2)) (zml 108 D1)) (zml 81 C0)))
    (zadd (zsub (zsub (zml 12 (zmu c3 P3)) (zml 54 N2)) (zml 108 G1)) (zml 81 N0))) s3) fun P4 : ℤ => K P0 P1 P2 P3 P4
theorem polF_eq (c3 s3 : ℤ) (S : SJ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : polF c3 s3 S.s0 S.s1 S.s2 S.s3 S.s4 K =
    K (polJ c3 s3 S).s0 (polJ c3 s3 S).s1 (polJ c3 s3 S).s2 (polJ c3 s3 S).s3 (polJ c3 s3 S).s4 := by
  simp only [polF, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq, zdv_eq]
  rfl
def partF (x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  letZ (zadd (zmul a1 x6) (zmul b1 y6)) fun X1 : ℤ => letZ (zsub (zmul b1 x6) (zmul a1 y6)) fun Y1 : ℤ =>
  letZ (zadd (zmul a2 x12) (zmul b2 y12)) fun X2 : ℤ => letZ (zsub (zmul b2 x12) (zmul a2 y12)) fun Y2 : ℤ =>
  letZ (zadd (zmul a3 x18) (zmul b3 y18)) fun X3 : ℤ => letZ (zsub (zmul b3 x18) (zmul a3 y18)) fun Y3 : ℤ =>
  letZ (zadd (zadd X1 X2) X3) fun T0 : ℤ => letZ (zadd (zadd (zml 6 Y1) (zml 12 Y2)) (zml 18 Y3)) fun T1 : ℤ =>
  letZ (zneg (zadd (zadd (zml 36 X1) (zml 144 X2)) (zml 324 X3))) fun T2 : ℤ =>
  letZ (zneg (zadd (zadd (zml 216 Y1) (zml 1728 Y2)) (zml 5832 Y3))) fun T3 : ℤ =>
  letZ (zadd (zadd (zml 1296 X1) (zml 20736 X2)) (zml 104976 X3)) fun T4 : ℤ =>
    K (zadd (zmul c P0) (zmu T0 S0))
      (zadd (zadd (zmul c P1) (zmu T1 S0)) (zmu T0 S1))
      (zadd (zadd (zadd (zmul c P2) (zmu T2 S0)) (zml 2 (zmu T1 S1))) (zmu T0 S2))
      (zadd (zadd (zadd (zadd (zmul c P3) (zmu T3 S0)) (zml 3 (zmu T2 S1))) (zml 3 (zmu T1 S2))) (zmu T0 S3))
      (zadd (zadd (zadd (zadd (zadd (zmul c P4) (zmu T4 S0)) (zml 4 (zmu T3 S1))) (zml 6 (zmu T2 S2))) (zml 4 (zmu T1 S3))) (zmu T0 S4))
theorem partF_eq (nd : Node) (S P : SJ) (c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) :
    partF nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im S.s0 S.s1 S.s2 S.s3 S.s4 P.s0 P.s1 P.s2 P.s3 P.s4 c a1 a2 a3 b1 b2 b3 K =
      K (partJ nd S P c a1 a2 a3 b1 b2 b3).s0 (partJ nd S P c a1 a2 a3 b1 b2 b3).s1 (partJ nd S P c a1 a2 a3 b1 b2 b3).s2
        (partJ nd S P c a1 a2 a3 b1 b2 b3).s3 (partJ nd S P c a1 a2 a3 b1 b2 b3).s4 := by
  simp only [partF, letZ_eq, zsub_eq, zadd_eq, zmul_eq, zmu_eq, zml_eq, zneg_eq]
  rfl
def lgS (X b c : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) c (Nat.add c b) (Nat.ble (Nat.pow 2 (Nat.add c b)) X)
def lgF (X : ℕ) (K : ℕ → Bool) : Bool :=
  letN (lgS X 128 0) fun c : ℕ => letN (lgS X 64 c) fun c : ℕ => letN (lgS X 32 c) fun c : ℕ => letN (lgS X 16 c) fun c : ℕ =>
  letN (lgS X 8 c) fun c : ℕ => letN (lgS X 4 c) fun c : ℕ => letN (lgS X 2 c) fun c : ℕ => letN (lgS X 1 c) fun c : ℕ =>
    K (@Bool.rec (fun _ => ℕ) (Nat.log2 X) (@Bool.rec (fun _ => ℕ) (Nat.log2 X) c (Nat.ble (Nat.succ X) (Nat.pow 2 (Nat.succ c)))) (Nat.ble (Nat.pow 2 c) X))
theorem lg_check (X c : ℕ) : @Bool.rec (fun _ => ℕ) (Nat.log2 X) (@Bool.rec (fun _ => ℕ) (Nat.log2 X) c
    (Nat.ble (Nat.succ X) (Nat.pow 2 (Nat.succ c)))) (Nat.ble (Nat.pow 2 c) X) = Nat.log2 X := by
  cases h1 : Nat.ble (Nat.pow 2 c) X with
  | false => rfl
  | true => cases h2 : Nat.ble (Nat.succ X) (Nat.pow 2 (Nat.succ c)) with
    | false => rfl
    | true =>
      have k1 : 2 ^ c ≤ X := Nat.le_of_ble_eq_true h1
      have k2 : X < 2 ^ (c + 1) := Nat.le_of_ble_eq_true h2
      have h0 : X ≠ 0 := by
        have : 0 < 2 ^ c := by positivity
        omega
      exact ((Nat.log2_eq_iff h0).2 ⟨k1, k2⟩).symm
theorem lgF_eq (X : ℕ) (K : ℕ → Bool) : lgF X K = K (Nat.log2 X) := by
  simp only [lgF, letN_eq]
  rw [lg_check]
def modF (δ : ℕ) (x y : ℤ) (K : ℕ → Bool) : Bool :=
  letN (Nat.add (Nat.div (zabs x) 1152921504606846976) δ) fun a : ℕ => letN (Nat.add (Nat.div (zabs y) 1152921504606846976) δ) fun b : ℕ =>
  letN (Nat.add (Nat.mul a a) (Nat.mul b b)) fun X : ℕ => lgF X fun L : ℕ => letN (Nat.pow 2 (Nat.add (Nat.div L 2) 1)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => K a
theorem modF_eq (δ : ℕ) (x y : ℤ) (K : ℕ → Bool) : modF δ x y K = K (modB δ x y) := by
  simp only [modF, letN_eq, zabs_eq, lgF_eq]
  rfl
def waveF (nd : Node) (r : FW) (K : B5 → Bool) : Bool :=
  pickF nd.U r.p fun u v : ℤ => pickF nd.V r.q fun x y : ℤ => cmF u v x y fun c s : ℤ =>
  letZ (zsub (zml 2 r.q) r.p) fun h : ℤ =>
  letZ (zadd (zmul r.p nd.A) (zmul h nd.B)) fun f : ℤ => letZ (zsub (zmul h nd.B') (zmul r.p nd.A')) fun a : ℤ =>
  sinF f a c s fun S1 S2 S3 S4 : ℤ => polF nd.z3.re nd.z3.im s S1 S2 S3 S4 fun P0 P1 P2 P3 P4 : ℤ =>
  partF nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3
    fun u0 u1 u2 u3 u4 : ℤ =>
  partF nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3'
    fun v0 v1 v2 v3 v4 : ℤ =>
  modF 4 u0 v0 fun n0 : ℕ => modF 4 u1 v1 fun n1 : ℕ => modF 512 u2 v2 fun n2 : ℕ => modF 2097152 u3 v3 fun n3 : ℕ =>
  modF 8589934592 u4 v4 fun n4 : ℕ => K ⟨n0, n1, n2, n3, n4⟩
theorem waveF_eq (nd : Node) (r : FW) (K : B5 → Bool) : waveF nd r K = K (waveJ nd r.toWave) := by
  have h2 : zml 2 r.q = 2 * r.q := zml_eq _ _
  rw [waveF, pickF_eq, pickF_eq, cmF_eq]
  simp only [letZ_eq, zsub_eq, zadd_eq, zmul_eq, h2]
  rw [sinF_eq]
  refine (polF_eq nd.z3.re nd.z3.im (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) _).trans ?_
  refine (partF_eq nd (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) (polJ nd.z3.re nd.z3.im _) _ _ _ _ _ _ _ _).trans ?_
  refine (partF_eq nd (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) (polJ nd.z3.re nd.z3.im _) _ _ _ _ _ _ _ _).trans ?_
  rw [modF_eq, modF_eq, modF_eq, modF_eq, modF_eq]
  rfl
def esF (nd : Node) (T : List FW) : (List B5 → Bool) → Bool :=
  @List.rec FW (fun _ => (List B5 → Bool) → Bool) (fun K => K List.nil) (fun r _ ih K => ih fun l : List B5 => waveF nd r fun b : B5 => K (List.cons b l)) T
theorem esF_eq (nd : Node) (T : List FW) : ∀ K : List B5 → Bool, esF nd T K = K (T.map fun r : FW => waveJ nd r.toWave) := by
  induction T with
  | nil => exact fun K => rfl
  | cons r T ih =>
    intro K
    have h : esF nd (r :: T) K = esF nd T fun l : List B5 => waveF nd r fun b : B5 => K (b :: l) := rfl
    rw [h, ih, waveF_eq]
    rfl
def getF (j : ℕ) (b : B5) : ℕ :=
  @Nat.rec (fun _ => ℕ) b.n0 (fun j _ => @Nat.rec (fun _ => ℕ) b.n1 (fun j _ => @Nat.rec (fun _ => ℕ) b.n2 (fun j _ => @Nat.rec (fun _ => ℕ) b.n3
    (fun _ _ => b.n4) j) j) j) j
theorem getF_eq (j : ℕ) (b : B5) : getF j b = b.get j := by
  rcases j with _ | _ | _ | _ | j <;> rfl
def dotF (j : ℕ) (W : List ℕ) (es : List B5) : ℕ :=
  @List.rec ℕ (fun _ => List B5 → ℕ) (fun _ => 0)
    (fun w _ ih bs => @List.rec B5 (fun _ => ℕ) 0 (fun b bs _ => Nat.add (Nat.mul w (getF j b)) (ih bs)) bs) W es
theorem dotF_eq (j : ℕ) (W : List ℕ) : ∀ es : List B5, dotF j W es = dotJ j W es := by
  induction W with
  | nil => exact fun es => by simp only [dotJ]; rfl
  | cons w W ih =>
    intro es
    cases es with
    | nil => simp only [dotJ]; rfl
    | cons b es =>
      have h : dotF j (w :: W) (b :: es) = Nat.add (Nat.mul w (getF j b)) (dotF j W es) := rfl
      rw [h, ih, getF_eq]
      simp only [dotJ]
def andF (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
theorem andF_eq (a b : Bool) : andF a b = (a && b) := by cases a <;> rfl
def keysF (keys : List Key) (e : ℕ) (es : List B5) : Bool :=
  @List.rec Key (fun _ => Bool) true (fun κ _ ih => andF (Nat.ble (Nat.add (dotF κ.j κ.W es) (Nat.mul e κ.M)) κ.C) ih) keys
theorem keysF_eq (keys : List Key) (e : ℕ) (es : List B5) :
    keysF keys e es = keys.all fun κ : Key => Nat.ble (Nat.add (dotJ κ.j κ.W es) (Nat.mul e κ.M)) κ.C := by
  induction keys with
  | nil => rfl
  | cons κ keys ih =>
    have h : keysF (κ :: keys) e es = andF (Nat.ble (Nat.add (dotF κ.j κ.W es) (Nat.mul e κ.M)) κ.C) (keysF keys e es) := rfl
    rw [h, ih, andF_eq, dotF_eq, List.all_cons]
def nodeF (T : List FW) (keys : List Key) (n : ℤ × ℕ) : Bool :=
  mkF n.1 fun nd : Node => andF (Nat.ble 3022314549036572936766 (zabs nd.z3.im))
    (letN (Nat.mul n.2 n.2) fun e : ℕ => esF nd T fun es : List B5 => keysF keys e es)
theorem nodeF_eq (T : List FW) (keys : List Key) (n : ℤ × ℕ) : nodeF T keys n = nodeOK (T.map FW.toWave) keys n := by
  rw [nodeF, mkF_eq, andF_eq, letN_eq, esF_eq, keysF_eq, zabs_eq, nodeOK, List.map_map]
  rfl
def allF (T : List FW) (keys : List Key) (l : List (ℤ × ℕ)) : Bool :=
  @List.rec (ℤ × ℕ) (fun _ => Bool) true (fun n _ ih => andF (nodeF T keys n) ih) l
theorem allF_ok {T : List FW} {keys : List Key} {l : List (ℤ × ℕ)} (h : allF T keys l = true) : ∀ n ∈ l, nodeOK (T.map FW.toWave) keys n = true := by
  induction l with
  | nil => exact fun n hn => absurd hn (List.not_mem_nil)
  | cons a l ih =>
    have h1 : allF T keys (a :: l) = andF (nodeF T keys a) (allF T keys l) := rfl
    rw [h1, andF_eq, Bool.and_eq_true, nodeF_eq] at h
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact h.1
    · exact ih h.2 n hn
end
end E99Hoop.Slim.S04.FB_
end
