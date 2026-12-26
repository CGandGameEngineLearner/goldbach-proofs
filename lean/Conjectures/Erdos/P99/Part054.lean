import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part040
import Conjectures.Erdos.P99.Part046
import Conjectures.Erdos.P99.Part051
import Conjectures.Erdos.P99.Part052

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

section -- E99Hoop.Slim.S08.LevTab
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
open E99Hoop.Slim.S03.PackW (divmod_unique)
namespace LTab
theorem and_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [andB]
def go (w : ℕ) (l : List ℕ) : Bool → ℕ → List ℕ :=
  @List.rec Nat (fun _ => Bool → Nat → List Nat) (fun b a => @Bool.rec (fun _ => List Nat) List.nil [a] b)
    (fun x _ ih b a => @Bool.rec (fun _ => List Nat) (ih true x) (List.cons (Nat.add a (Nat.shiftLeft x w)) (ih false 0)) b) l
theorem go_eq (w : ℕ) (l : List ℕ) :
    (catL (2 * w) (go w l false 0) = catL w l ∧ (go w l false 0).length = (l.length + 1) / 2) ∧
      ∀ a : ℕ, catL (2 * w) (go w l true a) = a + catL w l * 2 ^ w ∧ (go w l true a).length = l.length / 2 + 1 := by
  induction l with
  | nil =>
    refine ⟨⟨rfl, rfl⟩, fun a => ⟨?_, rfl⟩⟩
    show catL (2 * w) [a] = _
    rw [catL_cons, catL_nil, catL_nil, zero_mul, zero_mul]
  | cons x l ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    refine ⟨⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩
    · show catL (2 * w) (go w l true x) = _
      rw [(h3 x).1, catL_cons]
    · show (go w l true x).length = _
      rw [(h3 x).2, List.length_cons]
      omega
    · show catL (2 * w) ((a + x <<< w) :: go w l false 0) = _
      rw [catL_cons, h1, catL_cons, Nat.shiftLeft_eq, two_mul, pow_add]
      ring
    · show ((a + x <<< w) :: go w l false 0).length = _
      rw [List.length_cons, h2, List.length_cons]
theorem catP_eq (k : ℕ) : ∀ (w : ℕ) (l : List ℕ), l.length ≤ 2 ^ k → catP k w l = catL w l := by
  induction k with
  | zero =>
    intro w l hl
    match l, hl with
    | [], _ => rfl
    | [a], _ =>
      show a = _
      rw [catL_cons, catL_nil, zero_mul, add_zero]
    | _ :: _ :: _, hl => simp at hl
  | succ k ih =>
    intro w l hl
    have h := (go_eq w l).1
    show catP k (2 * w) (go w l false 0) = _
    rw [ih _ _ (by rw [h.2]; rw [pow_succ] at hl; omega), h.1]
variable {F N x : ℕ} {f : ℕ → ℤ}
theorem cut {s m : ℕ} (hF : 0 < F) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F) (hs : s + m ≤ F) :
    IsPack F N ((x >>> s) &&& ((2 ^ m - 1) * rep F N)) (fun i => f i / 2 ^ s % 2 ^ m) := by
  have hmF : 2 ^ m ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have hc : (((2 ^ m - 1 : ℕ) : ℤ)) < 2 ^ F := by
    have : 2 ^ m - 1 < 2 ^ F := by omega
    exact_mod_cast this
  have e : (x >>> s) &&& ((2 ^ m - 1) * rep F N) = ∑ i ∈ Finset.range N, ((f i).toNat / 2 ^ s % 2 ^ m) * 2 ^ (F * i) := by
    refine Nat.eq_of_testBit_eq fun b => ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h.testBit hF h0 h1, (const_pack hF N (2 ^ m - 1)).testBit hF (fun _ _ => Int.natCast_nonneg _) (fun _ _ => hc),
      natsum_bit hF (fun i => (f i).toNat / 2 ^ s % 2 ^ m) N (fun i _ => (Nat.mod_lt _ hp).trans_le hmF) b, Int.toNat_natCast, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hb : b % F < m
    · obtain ⟨e1, e2⟩ := divmod_unique (n := F) (D := s + b) (q := b / F) (j := s + b % F) (by omega) (by have := Nat.div_add_mod b F; omega)
      rw [e1, e2, add_comm s (b % F)]
      by_cases hN : b / F < N <;> simp [hb, hN]
    · simp [hb]
  rw [e]
  refine (natsum_pack F N _).congr fun i hi => ?_
  push_cast
  rw [Int.toNat_of_nonneg (h0 i hi)]
theorem and_shift (x s M : ℕ) : ((x >>> s) &&& M) <<< s = x &&& (M <<< s) := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hb : s ≤ b
  · simp [hb, Nat.add_sub_cancel' hb]
  · simp [hb]
theorem top_hi {s : ℕ} (hs : s < F) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F)
    (ht : x &&& ((2 ^ F - 2 ^ s) * rep F N) = 2 ^ (F - 1) * rep F N) : ∀ i < N, 2 ^ (F - 1) ≤ f i ∧ f i < 2 ^ (F - 1) + 2 ^ s := by
  have hF : 0 < F := by omega
  have hy := h.mask hF h0 h1 (s := s) (m := F - s) (by omega) fun i hi => by rw [Nat.add_sub_cancel' hs.le]; exact h1 i hi
  have q1 : 2 ^ (F - s) * 2 ^ s = 2 ^ F := by rw [← pow_add, Nat.sub_add_cancel hs.le]
  have q2 : 2 ^ (F - 1 - s) * 2 ^ s = 2 ^ (F - 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have e : (x >>> s) &&& ((2 ^ (F - s) - 1) * rep F N) = 2 ^ (F - 1 - s) * rep F N := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) ?_
    rw [← Nat.shiftLeft_eq, and_shift, Nat.shiftLeft_eq, mul_right_comm, Nat.sub_mul, q1, one_mul, ht, mul_right_comm, q2]
  rw [e] at hy
  have hp : (0 : ℤ) < 2 ^ s := by positivity
  have hc : (((2 ^ (F - 1 - s) : ℕ) : ℤ)) < 2 ^ F := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
  intro i hi
  have h2 := (hy.digit (fun i hi => Int.ediv_nonneg (h0 i hi) hp.le) (fun i hi => (Int.ediv_le_self _ (h0 i hi)).trans_lt (h1 i hi)) hi).symm.trans
    ((const_pack hF N (2 ^ (F - 1 - s))).digit (fun _ _ => Int.natCast_nonneg _) (fun _ _ => hc) hi)
  have h3 := Int.emod_add_mul_ediv (f i) (2 ^ s)
  have h4 := Int.emod_nonneg (f i) hp.ne'
  have h5 := Int.emod_lt_of_pos (f i) hp
  have q3 : (2 : ℤ) ^ s * ((2 ^ (F - 1 - s) : ℕ) : ℤ) = 2 ^ (F - 1) := by
    rw [mul_comm]
    exact_mod_cast q2
  rw [h2, q3] at h3
  constructor <;> linarith
theorem half {h m2 : ℕ} {w : ℕ → ℤ} (hh : 8 ≤ h) (hF : F = 2 * h) (hm : m2 ≤ h + 2) (hx : IsPack F N x fun D => w D + 2 ^ (F - 1))
    (hw : ∀ D < N, -2 ^ (F - 1) ≤ w D ∧ w D < 2 ^ (F - 1)) (ht : x &&& ((2 ^ F - 2 ^ (m2 + h - 3)) * rep F N) = 2 ^ (F - 1) * rep F N) :
    (∀ D < N, 0 ≤ w D ∧ w D / 2 ^ m2 < 2 ^ (h - 3)) ∧ IsPack F N ((x >>> m2) &&& ((2 ^ (h - 3) - 1) * rep F N)) (fun D => w D / 2 ^ m2) := by
  have q : (2 : ℤ) ^ F = 2 ^ (F - 1) + 2 ^ (F - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have h0 : ∀ D < N, 0 ≤ w D + 2 ^ (F - 1) := fun D hD => by linarith [(hw D hD).1]
  have h1 : ∀ D < N, w D + 2 ^ (F - 1) < 2 ^ F := fun D hD => by linarith [(hw D hD).2]
  have hp : (0 : ℤ) < 2 ^ m2 := by positivity
  have h2 : ∀ D < N, 0 ≤ w D ∧ w D / 2 ^ m2 < 2 ^ (h - 3) := fun D hD => by
    obtain ⟨a, b⟩ := top_hi (by omega) hx h0 h1 ht D hD
    refine ⟨by linarith, Int.ediv_lt_of_lt_mul hp ?_⟩
    rw [← pow_add, show h - 3 + m2 = m2 + h - 3 by omega]
    linarith
  refine ⟨h2, (cut (by omega) hx h0 h1 (by omega)).congr fun D hD => ?_⟩
  have e : (2 : ℤ) ^ (F - 1) = 2 ^ m2 * (2 ^ (h - 3) * 2 ^ (F - 1 - m2 - (h - 3))) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [e, Int.add_mul_ediv_left _ _ hp.ne', Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg (h2 D hD).1 hp.le) (h2 D hD).2
end LTab
open LTab
theorem tabStmt (hX : XStmt) : TabStmt := by
  intro P groups l Z a θ ac z hP hG hT hB hZ ha
  obtain ⟨h, hh⟩ := hB.F_even
  have hF16 := hB.F_lo
  have hh2 : P.F / 2 = h := by omega
  have hm2 : l.m2 ≤ h + 2 := by have := hB.m2; omega
  have hR : 0 < P.n + l.ext := Nat.add_pos_left hP.n_pos _
  have hta : l.tt * a ≤ 2 ^ (P.F - 3) := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hT.tt_pos).1 ha
  have hK : 2 ^ (l.m2 + h - 5) ≤ 2 ^ (P.F - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, he0⟩ : ∃ e0, e0 = 5 * 2 ^ (P.F - 3) + 2 ^ (l.m2 + h - 5) := ⟨_, rfl⟩
  have he : Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 (cB P l θ ac).h) 5)) = e0 := by
    rw [he0, ← hh2]
    rfl
  rw [he]
  show allL _ _ = true → _
  have z1 := Nat.zero_le (2 ^ (l.m2 + h - 5))
  have z2 := Nat.zero_le (2 ^ (P.F - 3))
  obtain ⟨hV, hlen, hp⟩ := hX P groups l Z a l.ext e0 z hP hG hT hT.ext (by rw [he0]; linarith) (by rw [he0]; linarith) hta hZ
  generalize posL (cT P l (kwOf groups) l.ext) (dT P l groups l.ext e0) Z a = ts at hlen hp
  intro hall
  rw [allL_eq, List.all_eq_true] at hall
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = 2 * l.H * (P.n + l.ext) := ⟨_, rfl⟩
  have c1 : (cB P l θ ac).hi = (2 ^ P.F - 2 ^ (l.m2 + h - 3)) * rep P.F n2 := by
    rw [hn2, ← hh2, ← repS_eq]
    rfl
  have c2 : (cB P l θ ac).lo = (2 ^ (h - 3) - 1) * rep P.F n2 := by
    rw [hn2, ← hh2, ← repS_eq]
    rfl
  have c3 : (cT P l (kwOf groups) l.ext).top = 2 ^ (P.F - 1) * rep P.F n2 := by
    rw [hn2, ← repS_eq]
    rfl
  have c4 : (cB P l θ ac).h = h := hh2
  have c5 : (cB P l θ ac).bl = P.F * n2 := by
    rw [hn2, mul_comm (2 * l.H), ← mul_assoc]
    rfl
  have c6 : (cB P l θ ac).m2 = l.m2 := rfl
  let w (x D : ℕ) : ℤ := Vz l groups z x (D / (P.n + l.ext)) (D % (P.n + l.ext) % P.n) + l.tt * a + 2 ^ (l.m2 + h - 5)
  have q8 : (2 : ℤ) ^ (P.F - 1) = 8 * 2 ^ (P.F - 4) := by
    rw [show P.F - 1 = 3 + (P.F - 4) by omega, pow_add]
    norm_num
  have q4 : (2 : ℤ) ^ (P.F - 3) = 2 * 2 ^ (P.F - 4) := by
    rw [show P.F - 3 = 1 + (P.F - 4) by omega, pow_add]
    norm_num
  have hta' : (l.tt : ℤ) * a ≤ 2 ^ (P.F - 3) := by exact_mod_cast hta
  have hta0 : (0 : ℤ) ≤ (l.tt : ℤ) * a := by positivity
  have hK' : (2 : ℤ) ^ (l.m2 + h - 5) ≤ 2 ^ (P.F - 3) := by exact_mod_cast hK
  have hK0 : (0 : ℤ) < 2 ^ (l.m2 + h - 5) := by positivity
  have hq : (0 : ℤ) < 2 ^ (P.F - 4) := by positivity
  have hw : ∀ x < 2 * l.H, ∀ D < n2, -2 ^ (P.F - 1) ≤ w x D ∧ w x D < 2 ^ (P.F - 1) := fun x hx D hD => by
    have hy : D / (P.n + l.ext) < 2 * l.H := (Nat.div_lt_iff_lt_mul hR).2 (hn2 ▸ hD)
    have h1 := abs_le.1 (hV x hx _ hy (D % (P.n + l.ext) % P.n) (Nat.mod_lt _ hP.n_pos))
    simp only [w]
    constructor <;> linarith [h1.1, h1.2]
  have he0' : ∀ v : ℤ, v + l.tt * a + e0 - 2 ^ (P.F - 3) = v + l.tt * a + 2 ^ (l.m2 + h - 5) + 2 ^ (P.F - 1) := fun v => by
    rw [he0]
    push_cast
    linarith
  have hb : ∀ x < l.H, ((∀ D < n2, 0 ≤ w x D ∧ w x D / 2 ^ l.m2 < 2 ^ (h - 3)) ∧ ∀ D < n2, 0 ≤ w (x + l.H) D ∧ w (x + l.H) D / 2 ^ l.m2 < 2 ^ (h - 3)) ∧
      IsPack P.F n2 (blkN (cB P l θ ac) (ts.getD x (0, 0))) (fun D => w x D / 2 ^ l.m2 + 2 ^ h * (w (x + l.H) D / 2 ^ l.m2)) := by
    intro x hx
    have hxl : x < ts.length := hlen ▸ hx
    have hm : ts.getD x (0, 0) ∈ ts := by
      rw [List.getD_eq_getElem _ _ hxl]
      exact List.getElem_mem hxl
    obtain ⟨t1, t2⟩ := and_iff.1 (hall _ hm)
    have t1 := Nat.eq_of_beq_eq_true t1
    have t2 := Nat.eq_of_beq_eq_true t2
    rw [c1, c3] at t1 t2
    obtain ⟨p1, p2⟩ := hp x hx
    rw [← hn2] at p1 p2
    obtain ⟨a1, a2⟩ := half (by omega) hh hm2 (p1.congr fun D _ => he0' _) (hw x (by omega)) t1
    obtain ⟨b1, b2⟩ := half (by omega) hh hm2 (p2.congr fun D _ => he0' _) (hw (x + l.H) (by omega)) t2
    refine ⟨⟨a1, b1⟩, ?_⟩
    have e : blkN (cB P l θ ac) (ts.getD x (0, 0)) = (((ts.getD x (0, 0)).1 >>> l.m2) &&& ((2 ^ (h - 3) - 1) * rep P.F n2)) +
        2 ^ h * (((ts.getD x (0, 0)).2 >>> l.m2) &&& ((2 ^ (h - 3) - 1) * rep P.F n2)) := by
      rw [mul_comm (2 ^ h), ← Nat.shiftLeft_eq, ← c2, ← c4, ← c6]
      rfl
    rw [e]
    exact (a2.add (b2.smul (2 ^ h))).congr fun D _ => by push_cast; rfl
  let f (x y r : ℕ) : ℤ := (Vz l groups z x y (r % P.n) + l.tt * a + 2 ^ (l.m2 + h - 5)) / 2 ^ l.m2
  have hcat : catP (cT P l (kwOf groups) l.ext).ld (cB P l θ ac).bl (mapL (blkN (cB P l θ ac)) ts) = catL (P.F * n2) (ts.map (blkN (cB P l θ ac))) := by
    rw [mapL_eq, c5]
    refine catP_eq _ _ _ ?_
    rw [List.length_map, hlen]
    exact le_trans (by omega) hT.ld
  have hn0 : 0 < n2 := by
    rw [hn2]
    exact Nat.mul_pos (Nat.mul_pos two_pos hT.H_pos) hR
  have hall' : IsPack P.F (n2 * (ts.map (blkN (cB P l θ ac))).length) (catL (P.F * n2) (ts.map (blkN (cB P l θ ac))))
      (fun D => f (D / n2) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)) + 2 ^ h * f (D / n2 + l.H) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext))) := by
    refine catL_pack _ fun x hx => ?_
    rw [List.length_map] at hx
    have e : (ts.map (blkN (cB P l θ ac))).getD x 0 = blkN (cB P l θ ac) (ts.getD x (0, 0)) := by
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getD_eq_getElem _ _ hx]
    rw [e]
    refine (hb x (hlen ▸ hx)).2.congr fun t ht => ?_
    obtain ⟨d1, -⟩ := divmod_unique ht (rfl : n2 * x + t = n2 * x + t)
    have hy : t / (P.n + l.ext) < 2 * l.H := (Nat.div_lt_iff_lt_mul hR).2 (hn2 ▸ ht)
    obtain ⟨d2, d3⟩ := divmod_unique (n := P.n + l.ext) (D := n2 * x + t) (q := 2 * l.H * x + t / (P.n + l.ext)) (j := t % (P.n + l.ext)) (Nat.mod_lt _ hR) (by
      have := Nat.div_add_mod t (P.n + l.ext)
      calc n2 * x + t = n2 * x + ((P.n + l.ext) * (t / (P.n + l.ext)) + t % (P.n + l.ext)) := by rw [this]
        _ = _ := by rw [hn2]; ring)
    have d4 : (2 * l.H * x + t / (P.n + l.ext)) % (2 * l.H) = t / (P.n + l.ext) := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    simp only [d1, d2, d3, d4]
    rfl
  rw [hcat]
  rw [List.length_map, hlen, mul_comm n2] at hall'
  refine ⟨f, fun x y r => f (x + l.H) y r, ?_, ?_⟩
  · rw [hh2, ← hn2]
    exact hall'
  · intro x hx y hy r hr
    rw [hh2]
    have hD : (P.n + l.ext) * y + r < n2 := by
      rw [hn2]
      calc (P.n + l.ext) * y + r < (P.n + l.ext) * (y + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ (P.n + l.ext) * (2 * l.H) := Nat.mul_le_mul_left _ hy
        _ = _ := mul_comm _ _
    obtain ⟨d1, d2⟩ := divmod_unique hr (rfl : (P.n + l.ext) * y + r = (P.n + l.ext) * y + r)
    obtain ⟨⟨a1, a2⟩, -⟩ := hb x hx
    have a1 := a1 _ hD
    have a2 := a2 _ hD
    simp only [w, d1, d2] at a1 a2
    have hp2 : (0 : ℤ) < 2 ^ l.m2 := by positivity
    have fl (v : ℤ) : v < 2 ^ l.m2 * (v / 2 ^ l.m2 + 1) := by
      have h1 := Int.emod_add_mul_ediv v (2 ^ l.m2)
      have h2 := Int.emod_lt_of_pos v hp2
      linarith
    exact ⟨⟨Int.ediv_nonneg a1.1 hp2.le, a1.2, Int.ediv_nonneg a2.1 hp2.le, a2.2⟩, fl _, fl _⟩
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S08.LevTrip
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
namespace Trip
theorem bit_top {m x : ℕ} (hx : x < 2 ^ (m + 1)) : x.testBit m = decide (2 ^ m ≤ x) := by
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [pow_succ] at hx
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : 2 ^ m ≤ x
  · have e : x / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e]
    simp [h]
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [h]
theorem bit_lo {m a b : ℕ} (ha : a < 2 ^ (m + 1)) : (a + 2 ^ (m + 1) * b).testBit m = decide (2 ^ m ≤ a) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add b ha, if_pos (Nat.lt_succ_self m), bit_top ha]
theorem bit_hi {m a b : ℕ} (ha : a < 2 ^ (m + 1)) (hb : b < 2 ^ (m + 1)) : (a + 2 ^ (m + 1) * b).testBit (m + 1 + m) = decide (2 ^ m ≤ b) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add b ha, if_neg (by omega), Nat.add_sub_cancel_left, bit_top hb]
theorem lane {p a b : ℤ} (a0 : 0 ≤ a) (a1 : a < p) (b0 : 0 ≤ b) (b1 : b < p) : 0 ≤ a + p * b ∧ a + p * b < p * p := by
  have h1 : 0 ≤ p * b := mul_nonneg (by linarith) b0
  have h2 : p * b ≤ p * (p - 1) := mul_le_mul_of_nonneg_left (by omega) (by linarith)
  constructor
  · linarith
  · linarith [mul_sub p p 1, mul_one p]
theorem core {w m B n R M C s τ₁ τ₂ τ₃ : ℕ} {f₁ g₁ f₂ g₂ f₃ g₃ : ℕ → ℤ} (hw : w = 2 * (m + 1)) (hB : 2 ^ m = 4 * B) (hR : 0 < R) (hnR : n ≤ R) (hC : C ≤ 2 ^ m + 2)
    (p₁ : IsPack w (M * R) τ₁ (fun D => f₁ D + 2 ^ (m + 1) * g₁ D)) (b₁ : ∀ D < M * R, 0 ≤ f₁ D ∧ f₁ D < B ∧ 0 ≤ g₁ D ∧ g₁ D < B)
    (p₂ : IsPack w (M * R) τ₂ (fun D => f₂ D + 2 ^ (m + 1) * g₂ D)) (b₂ : ∀ D < M * R, 0 ≤ f₂ D ∧ f₂ D < B ∧ 0 ≤ g₂ D ∧ g₂ D < B)
    (p₃ : IsPack w (M * R) τ₃ (fun D => f₃ D + 2 ^ (m + 1) * g₃ D)) (b₃ : ∀ D < M * R, 0 ≤ f₃ D ∧ f₃ D < B ∧ 0 ≤ g₃ D ∧ g₃ D < B)
    (ht : (τ₁ + C * (2 ^ (m + 1) + 1) * rep w (M * R) + τ₂ + τ₃ >>> (w * s)) &&&
      (((2 ^ (w * n) - 1) * rep (w * R) M) &&& (2 ^ m * (2 ^ (m + 1) + 1) * rep w (M * R))) = 0)
    {D : ℕ} (hD : D + s < M * R) (hr : D % R < n) :
    f₁ D + f₂ D + f₃ (D + s) + C < 2 ^ m ∧ g₁ D + g₂ D + g₃ (D + s) + C < 2 ^ m := by
  have hw0 : 0 < w := by omega
  have hBz : (2 : ℤ) ^ m = 4 * B := by exact_mod_cast hB
  have hHz : (2 : ℤ) ^ (m + 1) = 8 * B := by rw [pow_succ, hBz]; ring
  have hWz : (2 : ℤ) ^ w = 2 ^ (m + 1) * 2 ^ (m + 1) := by rw [hw, two_mul, pow_add]
  have hCz : (C : ℤ) ≤ 4 * B + 2 := by rw [hB] at hC; exact_mod_cast hC
  have small : ∀ a b : ℤ, 0 ≤ a → a < B → 0 ≤ b → b < B → 0 ≤ a + 2 ^ (m + 1) * b ∧ a + 2 ^ (m + 1) * b < 2 ^ w := fun a b a0 a1 b0 b1 => by
    rw [hWz]
    exact lane a0 (by rw [hHz]; linarith) b0 (by rw [hHz]; linarith)
  have q₃ := p₃.dropz (fun i hi => (small _ _ (b₃ i hi).1 (b₃ i hi).2.1 (b₃ i hi).2.2.1 (b₃ i hi).2.2.2).1)
    (fun i hi => (small _ _ (b₃ i hi).1 (b₃ i hi).2.1 (b₃ i hi).2.2.1 (b₃ i hi).2.2.2).2) s
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, F = fun i => f₁ i + f₂ i + (if s + i < M * R then f₃ (s + i) else 0) + C := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℤ, G = fun i => g₁ i + g₂ i + (if s + i < M * R then g₃ (s + i) else 0) + C := ⟨_, rfl⟩
  have p := (((p₁.add (const_pack hw0 (M * R) (C * (2 ^ (m + 1) + 1)))).add p₂).add q₃).congr (g := fun i => F i + 2 ^ (m + 1) * G i) fun i _ => by
    rw [hF, hG]
    push_cast
    split_ifs <;> ring
  have bd : ∀ i < M * R, (0 ≤ F i ∧ F i < 2 ^ (m + 1)) ∧ 0 ≤ G i ∧ G i < 2 ^ (m + 1) := fun i hi => by
    have h1 := b₁ i hi
    have h2 := b₂ i hi
    have h3 := b₃ (s + i)
    rw [hF, hG, hHz]
    beta_reduce
    split_ifs with hc
    · have h3 := h3 hc
      omega
    · omega
  have m1 := PackW.lowm_pack (K := M) hw0 hR hnR
  have m2 := const_pack hw0 (M * R) (2 ^ m * (2 ^ (m + 1) + 1))
  have hD0 : D < M * R := by omega
  obtain ⟨⟨F0, F1⟩, G0, G1⟩ := bd D hD0
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le F0
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le G0
  have ha1 : a < 2 ^ (m + 1) := by rw [ha] at F1; exact_mod_cast F1
  have hb1 : b < 2 ^ (m + 1) := by rw [hb] at G1; exact_mod_cast G1
  have hd : (F D + 2 ^ (m + 1) * G D).toNat = a + 2 ^ (m + 1) * b := by
    rw [ha, hb, show (a : ℤ) + 2 ^ (m + 1) * (b : ℤ) = ((a + 2 ^ (m + 1) * b : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hcm : 2 ^ m * (2 ^ (m + 1) + 1) = 2 ^ m + 2 ^ (m + 1) * 2 ^ m := by ring
  have hmm : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
  have tst : ∀ t < w, (2 ^ m * (2 ^ (m + 1) + 1)).testBit t = true → (a + 2 ^ (m + 1) * b).testBit t = false := fun t htw hc => by
    obtain ⟨e1, e2⟩ := PackW.divmod_unique (n := w) (D := w * D + t) (q := D) (j := t) htw rfl
    have e := congrArg (fun z : ℕ => z.testBit (w * D + t)) ht
    simp only [Nat.testBit_and, Nat.zero_testBit] at e
    rw [p.testBit hw0 (fun i hi => (lane (bd i hi).1.1 (bd i hi).1.2 (bd i hi).2.1 (bd i hi).2.2).1)
        (fun i hi => by rw [hWz]; exact (lane (bd i hi).1.1 (bd i hi).1.2 (bd i hi).2.1 (bd i hi).2.2).2),
      m1.testBit hw0 (fun i _ => by split_ifs <;> [linarith [one_le_pow₀ (M₀ := ℤ) (a := 2) (n := w) (by norm_num)]; exact le_rfl])
        (fun i _ => by split_ifs <;> [linarith; positivity]),
      m2.testBit hw0 (fun i _ => Int.natCast_nonneg _) (fun i _ => by
        have h1 : (0 : ℤ) < 2 ^ m := by positivity
        rw [hWz]
        push_cast
        rw [pow_succ]
        nlinarith), e1, e2] at e
    rw [if_pos hr, hd, PackW.toNat_ones, Int.toNat_natCast, hc, Nat.testBit_two_pow_sub_one, decide_eq_true hD0, decide_eq_true htw] at e
    simpa using e
  have t1 := tst m (by omega) (by rw [hcm, bit_lo hmm]; simp)
  have t2 := tst (m + 1 + m) (by omega) (by rw [hcm, bit_hi hmm hmm]; simp)
  rw [bit_lo ha1, decide_eq_false_iff_not, not_le] at t1
  rw [bit_hi ha1 hb1, decide_eq_false_iff_not, not_le] at t2
  have r1 : F D < 2 ^ m := by rw [ha]; exact_mod_cast t1
  have r2 : G D < 2 ^ m := by rw [hb]; exact_mod_cast t2
  rw [hF] at r1
  rw [hG] at r2
  beta_reduce at r1 r2
  rw [if_pos (by omega), Nat.add_comm s D] at r1 r2
  exact ⟨r1, r2⟩
def pl (H R x y r : ℕ) : ℕ := x * (2 * H * R) + (y * R + r)
theorem pl_spec {H R x y r : ℕ} (hx : x < H) (hy : y < 2 * H) (hr : r < R) :
    pl H R x y r < 2 * H * H * R ∧ pl H R x y r / (2 * H * R) = x ∧ pl H R x y r / R % (2 * H) = y ∧ pl H R x y r % R = r := by
  have h1 : y * R + r < 2 * H * R := by
    calc y * R + r < (y + 1) * R := by rw [Nat.succ_mul]; omega
      _ ≤ 2 * H * R := Nat.mul_le_mul_right R hy
  obtain ⟨a1, -⟩ := PackW.divmod_unique (n := 2 * H * R) (D := pl H R x y r) (q := x) (j := y * R + r) h1 (by unfold pl; ring)
  obtain ⟨a2, a3⟩ := PackW.divmod_unique (n := R) (D := pl H R x y r) (q := 2 * H * x + y) (j := r) hr (by unfold pl; ring)
  refine ⟨?_, a1, ?_, a3⟩
  · have h2 : (x + 1) * (2 * H * R) = x * (2 * H * R) + 2 * H * R := Nat.succ_mul _ _
    calc pl H R x y r < (x + 1) * (2 * H * R) := by unfold pl; omega
      _ ≤ H * (2 * H * R) := Nat.mul_le_mul_right _ hx
      _ = 2 * H * H * R := by ring
  · rw [a2, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
theorem flat {P : Par} {l : LP} {groups : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ} {a τ m B : ℕ} (hm : P.F / 2 = m + 1) (hB : 2 ^ (m + 1 - 3) = B)
    (hR : 0 < P.n + l.ext) (hH : 0 < l.H) (h : TabHolds P l groups z a τ) :
    ∃ f g : ℕ → ℤ, IsPack P.F (2 * l.H * l.H * (P.n + l.ext)) τ (fun D => f D + 2 ^ (m + 1) * g D) ∧
      (∀ D < 2 * l.H * l.H * (P.n + l.ext), 0 ≤ f D ∧ f D < B ∧ 0 ≤ g D ∧ g D < B) ∧
      ∀ x < l.H, ∀ y < 2 * l.H, ∀ r < P.n + l.ext,
        Vz l groups z x y (r % P.n) + l.tt * a + 2 ^ (l.m2 + (m + 1) - 5) < 2 ^ l.m2 * (f (pl l.H (P.n + l.ext) x y r) + 1) ∧
        Vz l groups z (x + l.H) y (r % P.n) + l.tt * a + 2 ^ (l.m2 + (m + 1) - 5) < 2 ^ l.m2 * (g (pl l.H (P.n + l.ext) x y r) + 1) := by
  obtain ⟨f, g, hp, hb⟩ := h
  rw [hm] at hp hb
  have hBz : (2 : ℤ) ^ (m + 1 - 3) = B := by exact_mod_cast hB
  refine ⟨fun D => f (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)),
    fun D => g (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)), ?_, fun D hD => ?_, fun x hx y hy r hr => ?_⟩
  · rw [show 2 * l.H * l.H * (P.n + l.ext) = l.H * (2 * l.H * (P.n + l.ext)) by ring]
    exact hp
  · have hx : D / (2 * l.H * (P.n + l.ext)) < l.H := Nat.div_lt_of_lt_mul (by rw [show 2 * l.H * (P.n + l.ext) * l.H = 2 * l.H * l.H * (P.n + l.ext) by ring]; exact hD)
    obtain ⟨⟨c1, c2, c3, c4⟩, -⟩ := hb _ hx _ (Nat.mod_lt (D / (P.n + l.ext)) (show 0 < 2 * l.H by omega)) _ (Nat.mod_lt D hR)
    rw [hBz] at c2 c4
    exact ⟨c1, c2, c3, c4⟩
  · obtain ⟨-, e1, e2, e3⟩ := pl_spec hx hy hr
    beta_reduce
    rw [e1, e2, e3]
    exact (hb x hx y hy r hr).2
theorem shZ_eq (P : Par) (l : LP) (θ ac x s : ℕ) : shZ (cB P l θ ac) x s = x >>> (P.F * s) := by
  cases s with
  | zero => rfl
  | succ s => rfl
theorem cst_eq (P : Par) (l : LP) (θ ac : ℕ) : (cB P l θ ac).cst =
    (2 ^ (P.F / 2 - 1) + 2 - (θ + 3 * 2 ^ (l.m2 + P.F / 2 - 5) - l.tt * ac) / 2 ^ l.m2) * (2 ^ (P.F / 2) + 1) * rep P.F (2 * l.H * l.H * (P.n + l.ext)) :=
  congrArg (fun z : ℕ => (2 ^ (P.F / 2 - 1) + 2 - (θ + 3 * 2 ^ (l.m2 + P.F / 2 - 5) - l.tt * ac) / 2 ^ l.m2) * (2 ^ (P.F / 2) + 1) * z) (repS_eq P.F _)
theorem tp2_eq (P : Par) (l : LP) (θ ac : ℕ) : (cB P l θ ac).tp2 =
    ((2 ^ (P.F * P.n) - 1) * rep (P.F * (P.n + l.ext)) (2 * l.H * l.H)) &&& (2 ^ (P.F / 2 - 1) * (2 ^ (P.F / 2) + 1) * rep P.F (2 * l.H * l.H * (P.n + l.ext))) := by
  show (repS (P.F * (P.n + l.ext)) (2 * l.H * l.H) <<< (P.F * P.n) - repS (P.F * (P.n + l.ext)) (2 * l.H * l.H)) &&&
    (2 ^ (P.F / 2 - 1) * (2 ^ (P.F / 2) + 1) * repS P.F (2 * l.H * l.H * (P.n + l.ext))) = _
  rw [repS_eq, repS_eq, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (rep (P.F * (P.n + l.ext)) (2 * l.H * l.H)) (2 ^ (P.F * P.n))]
theorem last {Q θ K t p : ℕ} {f₁ f₂ f₃ v₁ v₂ v₃ : ℤ} (hQ : 0 < Q) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃)
    (h : f₁ + f₂ + f₃ + ((p + 2 - (θ + 3 * K - t) / Q : ℕ) : ℤ) < p) (e₁ : v₁ + K < Q * (f₁ + 1)) (e₂ : v₂ + K < Q * (f₂ + 1)) (e₃ : v₃ + K < Q * (f₃ + 1)) :
    v₁ + v₂ + v₃ + t ≤ θ := by
  have hq := Nat.mul_div_le (θ + 3 * K - t) Q
  generalize (θ + 3 * K - t) / Q = q at h hq
  have h3 : f₁ + f₂ + f₃ + 3 ≤ q := by omega
  have h4 : (Q : ℤ) * (f₁ + f₂ + f₃ + 3) ≤ Q * q := mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg Q)
  have h5 : 0 < Q * q := Nat.mul_pos hQ (by omega)
  have h6 : Q * q + t ≤ θ + 3 * K := by omega
  have h7 : (Q : ℤ) * q + t ≤ θ + 3 * K := by exact_mod_cast h6
  linarith
end Trip
open Trip
theorem tripStmt : TripStmt := by
  unfold TripStmt
  intro P groups l z₁ z₂ z₃ a₁ a₂ a₃ τ₁ τ₂ τ₃ s θ ac hG hT hB T₁ T₂ T₃ hs h x y j hx hy hj
  obtain ⟨k, hk⟩ := hB.F_even
  have hF := hB.F_lo
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : P.F / 2 = m + 1 := by omega
  obtain ⟨B, hBm⟩ : ∃ B, 2 ^ (m + 1 - 3) = B := ⟨_, rfl⟩
  have hB4 : 2 ^ m = 4 * B := by
    rw [← hBm, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hR : 0 < P.n + l.ext := by have := hG.n_pos; omega
  obtain ⟨f₁, g₁, p₁, b₁, v₁⟩ := flat hm hBm hR hT.H_pos T₁
  obtain ⟨f₂, g₂, p₂, b₂, v₂⟩ := flat hm hBm hR hT.H_pos T₂
  obtain ⟨f₃, g₃, p₃, b₃, v₃⟩ := flat hm hBm hR hT.H_pos T₃
  have ht : (τ₁ + (cB P l θ ac).cst + τ₂ + shZ (cB P l θ ac) τ₃ s) &&& (cB P l θ ac).tp2 = 0 := Nat.eq_of_beq_eq_true h
  rw [cst_eq, tp2_eq, shZ_eq, hm, Nat.add_sub_cancel] at ht
  have main : ∀ x < l.H, (Vz l groups z₁ x y j + Vz l groups z₂ x y j + Vz l groups z₃ x y ((j + s) % P.n) + l.tt * (a₁ + a₂ + a₃ + ac) ≤ θ) ∧
      Vz l groups z₁ (x + l.H) y j + Vz l groups z₂ (x + l.H) y j + Vz l groups z₃ (x + l.H) y ((j + s) % P.n) + l.tt * (a₁ + a₂ + a₃ + ac) ≤ θ := by
    intro x hx
    have hj1 : j < P.n + l.ext := by omega
    have hj2 : j + s < P.n + l.ext := by omega
    obtain ⟨d1, -, -, d2⟩ := pl_spec hx hy hj1
    obtain ⟨d3, -⟩ := pl_spec hx hy hj2
    have e : pl l.H (P.n + l.ext) x y (j + s) = pl l.H (P.n + l.ext) x y j + s := by unfold pl; omega
    have w₁ := v₁ x hx y hy j hj1
    have w₂ := v₂ x hx y hy j hj1
    have w₃ := v₃ x hx y hy (j + s) hj2
    have c₁ := b₁ _ d1
    have c₂ := b₂ _ d1
    have c₃ := b₃ _ d3
    rw [Nat.mod_eq_of_lt hj] at w₁ w₂
    rw [e] at w₃ c₃ d3
    obtain ⟨r1, r2⟩ := core (n := P.n) hk hB4 hR (Nat.le_add_right _ _) (Nat.sub_le _ _) p₁ b₁ p₂ b₂ p₃ b₃ ht d3 (by rw [d2]; exact hj)
    have k1 := last (Q := 2 ^ l.m2) (K := 2 ^ (l.m2 + (m + 1) - 5)) (p := 2 ^ m) (Nat.two_pow_pos _) c₁.1 c₂.1 c₃.1 (by push_cast at r1 ⊢; exact r1)
      (by push_cast; exact w₁.1) (by push_cast; exact w₂.1) (by push_cast; exact w₃.1)
    have k2 := last (Q := 2 ^ l.m2) (K := 2 ^ (l.m2 + (m + 1) - 5)) (p := 2 ^ m) (Nat.two_pow_pos _) c₁.2.2.1 c₂.2.2.1 c₃.2.2.1 (by push_cast at r2 ⊢; exact r2)
      (by push_cast; exact w₁.2) (by push_cast; exact w₂.2) (by push_cast; exact w₃.2)
    push_cast at k1 k2 ⊢
    exact ⟨by linarith, by linarith⟩
  by_cases hc : x < l.H
  · exact (main x hc).1
  · have := (main (x - l.H) (by omega)).2
    rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hc)] at this
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S18.Link
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S18
open E99Hoop.PairCert hiding lenL
open E99Hoop.Sound E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev
noncomputable section
namespace Lnk
theorem sideVal_int (ws : List WaveCoef) (m : R2d) (t B : ℝ) (k : ℤ) : sideVal ws m (t + k * (2 * π)) B = sideVal ws m t B := by
  have st : ∀ (x : ℝ) (y : R2d), stepU ws (x + k * (2 * π)) y = stepU ws x y := fun x y => by rw [stepU, stepU, e_add_int_two_pi]
  simp only [sideVal, show t + k * (2 * π) + B = t + B + k * (2 * π) by ring, show t + k * (2 * π) - B = t - B + k * (2 * π) by ring, st, e_add_int_two_pi]
theorem gs_int (ws : List WaveCoef) (O : R2d) (R u v : ℝ) (k : ℤ) : S04.Gs ws O R (u + k * (2 * π)) (v + k * (2 * π)) = S04.Gs ws O R u v := by
  rw [S04.Gs, S04.Gs, show v + k * (2 * π) - (u + k * (2 * π)) = v - u by ring, show (u + k * (2 * π) + (v + k * (2 * π))) / 2 = (u + v) / 2 + k * (2 * π) by ring,
    e_add_int_two_pi, show (u + v) / 2 + k * (2 * π) + π / 2 = (u + v) / 2 + π / 2 + k * (2 * π) by ring, sideVal_int]
def val (ws : List WaveCoef) (O : R2d) (R : ℝ) (n u A : ℕ) (t : ℤ) : ℝ := S04.Gs ws O R (2 * π / n * t + ang u) (2 * π / n * t + ang u + 2 * ang A)
theorem turn {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {p r u : ℕ} (h : (p + r * st) % 12582912 = u % 12582912) :
    ∃ k : ℤ, 2 * π / (n : ℝ) * (r : ℝ) + ang p = ang u + k * (2 * π) := by
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 (show Nat.ModEq 12582912 (p + r * st) u from h)
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  have e1 : (n : ℝ) * (st : ℝ) = 12582912 := by exact_mod_cast hst
  have e2 : (u : ℝ) - ((p : ℝ) + (r : ℝ) * (st : ℝ)) = 12582912 * (k : ℝ) := by exact_mod_cast hk
  have e4 : 2 * π / (n : ℝ) * (r : ℝ) = π / 6 * ((r : ℝ) * (st : ℝ) / 2 ^ 20) := by
    rw [div_mul_eq_mul_div, div_eq_iff hn']
    linear_combination (-(π * (r : ℝ) / (6 * 2 ^ 20))) * e1
  refine ⟨-k, ?_⟩
  rw [e4, ang, ang]
  push_cast
  linear_combination (-(π / (6 * 2 ^ 20))) * e2
theorem isSd_val (ws : List WaveCoef) (O : R2d) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {sds : List Sd} {i r u A : ℕ}
    (h : isSd st sds i r u A = true) (t : ℤ) : sdG ws O R n (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩) (t + (r : ℤ)) = val ws O R n u A t := by
  unfold isSd at h
  rw [nthL_eq] at h
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  have h1' : (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩).A = A := Nat.eq_of_beq_eq_true h1
  obtain ⟨k, hk⟩ := turn hn hst (p := (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩).p1) (r := r) (u := u) (Nat.eq_of_beq_eq_true h2)
  have e : 2 * π / (n : ℝ) * ((t + (r : ℤ) : ℤ) : ℝ) + ang (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩).p1 = 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) := by
    push_cast
    linear_combination hk
  rw [sdG, val, h1', e, show 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) + 2 * ang A = 2 * π / (n : ℝ) * (t : ℝ) + ang u + 2 * ang A + k * (2 * π) by ring, gs_int]
theorem val_shift (ws : List WaveCoef) (O : R2d) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {p s u : ℕ} (h : p + s * st = u) (A : ℕ) (t : ℤ) :
    val ws O R n p A (t + (s : ℤ)) = val ws O R n u A t := by
  obtain ⟨k, hk⟩ := turn hn hst (p := p) (r := s) (u := u) (by rw [h])
  have e : 2 * π / (n : ℝ) * ((t + (s : ℤ) : ℤ) : ℝ) + ang p = 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) := by
    push_cast
    linear_combination hk
  rw [val, val, e, show 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) + 2 * ang A = 2 * π / (n : ℝ) * (t : ℝ) + ang u + 2 * ang A + k * (2 * π) by ring, gs_int]
def sz (b : Bool) (v : ℕ) : ℝ := if b then -(v : ℝ) else v
def rs (l : List (ℕ × Bool × ℕ)) (F : ℕ → ℝ) : ℝ := (l.map fun t : ℕ × Bool × ℕ => sz t.2.1 t.2.2 * F t.1).sum
theorem rs_nil (F : ℕ → ℝ) : rs [] F = 0 := rfl
theorem rs_cons (t : ℕ × Bool × ℕ) (l : List (ℕ × Bool × ℕ)) (F : ℕ → ℝ) : rs (t :: l) F = sz t.2.1 t.2.2 * F t.1 + rs l F := by
  rw [rs, List.map_cons, List.sum_cons, rs]
theorem rs_add (l : List (ℕ × Bool × ℕ)) (F G : ℕ → ℝ) : rs l (fun j => F j + G j) = rs l F + rs l G := by
  induction l with
  | nil => simp only [rs_nil, add_zero]
  | cons t l ih =>
    rw [rs_cons, rs_cons, rs_cons, ih]
    ring
theorem rs_mul (l : List (ℕ × Bool × ℕ)) (F : ℕ → ℝ) (c : ℝ) : rs l (fun j => F j * c) = rs l F * c := by
  induction l with
  | nil => simp only [rs_nil, zero_mul]
  | cons t l ih =>
    rw [rs_cons, rs_cons, ih]
    ring
theorem rs_congr {l : List (ℕ × Bool × ℕ)} {F G : ℕ → ℝ} (h : ∀ t ∈ l, F t.1 = G t.1) : rs l F = rs l G := by
  rw [rs, rs, List.map_congr_left fun t ht => by rw [h t ht]]
def toRow (r : RowN) : S04.Row := ⟨r.D, r.l.map fun t : ℕ × Bool × ℕ => ((t.1 : ℤ), if t.2.1 then -(t.2.2 : ℤ) else (t.2.2 : ℤ))⟩
theorem app_row (r : RowN) (f : ℤ → ℝ) : (toRow r).app f = rs r.l (fun j => f (j : ℤ)) / (r.D : ℝ) := by
  have e : ((r.l.map fun t : ℕ × Bool × ℕ => ((t.1 : ℤ), if t.2.1 then -(t.2.2 : ℤ) else (t.2.2 : ℤ))).map fun p : ℤ × ℤ => (p.2 : ℝ) * f p.1) =
      r.l.map fun t : ℕ × Bool × ℕ => sz t.2.1 t.2.2 * f (t.1 : ℤ) := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    show ((if t.2.1 then -(t.2.2 : ℤ) else (t.2.2 : ℤ) : ℤ) : ℝ) * f (t.1 : ℤ) = _
    rw [sz]
    split_ifs <;> push_cast <;> rfl
  rw [S04.Row.app, rs]
  show ((r.l.map _).map _).sum / _ = _
  rw [e]
  rfl
def bal (l : List (ℕ × Bool × ℕ)) : ℕ → ℕ → Bool :=
  @List.rec (Prod Nat (Prod Bool Nat)) (fun _ => Nat → Nat → Bool) (fun a b => Nat.beq a b)
    (fun t _ ih a b => @Bool.rec (fun _ => Bool) (ih (Nat.add a t.2.2) b) (ih a (Nat.add b t.2.2)) t.2.1) l
theorem bal_sum : ∀ (l : List (ℕ × Bool × ℕ)) (a b : ℕ), bal l a b = true → (a : ℝ) + rs l (fun _ => 1) = b := by
  intro l
  induction l with
  | nil =>
    intro a b h
    have h' : a = b := Nat.eq_of_beq_eq_true h
    rw [h', rs_nil, add_zero]
  | cons t l ih =>
    obtain ⟨i, s, v⟩ := t
    intro a b h
    cases s with
    | false =>
      have k := ih (a + v) b h
      push_cast at k
      rw [rs_cons, ← k]
      simp only [sz, Bool.false_eq_true, if_false]
      ring
    | true =>
      have k := ih a (b + v) h
      push_cast at k
      rw [rs_cons]
      simp only [sz, if_true]
      linear_combination k
theorem rowOK_sum {r : RowN} (h : rowOK r = true) : 0 < (r.D : ℝ) ∧ ∀ c : ℝ, rs r.l (fun _ => c) = r.D * c := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  have h1' : 1 ≤ r.D := Nat.le_of_ble_eq_true h1
  have k := bal_sum r.l 0 r.D h2
  rw [Nat.cast_zero, zero_add] at k
  refine ⟨by exact_mod_cast h1', fun c => ?_⟩
  have e := rs_mul r.l (fun _ => 1) c
  simp only [one_mul] at e
  rw [e, k]
theorem eq_of_eqB {a b : Bool} (h : eqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem recR_cons (f : ℕ → ℤ → ℝ) (τ : Tm) (r : List Tm) (t : ℤ) : recR f (τ :: r) t = (τ.z : ℝ) * f τ.i (t + τ.r) + recR f r t := by
  rw [recR, List.map_cons, List.sum_cons, recR]
theorem recR_ct (F : ℕ → ℤ → ℝ) (r : List Tm) (t : ℤ) : recR (fun i => ctR (F i)) r t = ctR (recR F r) t := by
  induction r with
  | nil => simp [recR, ctR]
  | cons τ r ih =>
    rw [recR_cons, ih]
    simp only [ctR, recR_cons]
    rw [show t + (τ.r : ℤ) - 1 = t - 1 + τ.r by ring, show t + (τ.r : ℤ) + 1 = t + 1 + τ.r by ring]
    ring
theorem z_eq {τ : Tm} {b : Bool} {w v : ℕ} (h1 : eqB τ.ng b = true) (h2 : Nat.beq τ.w (Nat.mul w v) = true) : (τ.z : ℝ) = w * sz b v := by
  have h2' : τ.w = w * v := Nat.eq_of_beq_eq_true h2
  rw [Tm.z, eq_of_eqB h1, h2', sz]
  split_ifs <;> push_cast <;> ring
section Sides
variable (ws : List WaveCoef) (O : R2d) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) (sds : List Sd)
def sdf (n : ℕ) (i : ℕ) : ℤ → ℝ := sdG ws O R n (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩)
include hn hst in
theorem lnk1_sum {w : ℕ} {u A : ℕ → ℕ} : ∀ {r : List Tm} {l : List (ℕ × Bool × ℕ)}, lnk1 st sds w u A r l = true →
    ∀ t : ℤ, recR (sdf ws O R sds n) r t = w * rs l fun k => val ws O R n (u k) (A k) t := by
  intro r
  induction r with
  | nil =>
    intro l h t
    cases l with
    | nil => simp [recR, rs_nil]
    | cons e l => exact absurd h Bool.false_ne_true
  | cons τ r ih =>
    intro l h t
    cases l with
    | nil => exact absurd h Bool.false_ne_true
    | cons e l =>
      have h' : andB (andB (andB (eqB τ.ng e.2.1) (Nat.beq τ.w (Nat.mul w e.2.2))) (isSd st sds τ.i τ.r (u e.1) (A e.1))) (lnk1 st sds w u A r l) = true := h
      obtain ⟨h1, h2⟩ := andB_iff.1 h'
      obtain ⟨h3, h4⟩ := andB_iff.1 h1
      obtain ⟨h5, h6⟩ := andB_iff.1 h3
      rw [recR_cons, rs_cons, ih h2 t, z_eq h5 h6, sdf, isSd_val ws O R hn hst h4 t]
      ring
include hn hst in
theorem lnk2_sum {w al g s : ℕ} : ∀ {r : List Tm} {l : List ((ℕ × ℕ) × (Bool × ℕ))}, lnk2 st al g sds w s r l = true →
    (∀ e ∈ l, 2 * al + (e.1.1 + e.1.2) * g ≤ 6291456) ∧ ∀ t : ℤ, recR (sdf ws O R sds n) r (t + (s : ℤ)) =
      w * (l.map fun e : (ℕ × ℕ) × (Bool × ℕ) => sz e.2.1 e.2.2 * val ws O R n (posP al g e.1.2) (arcV al g (e.1.1 + e.1.2)) t).sum := by
  intro r
  induction r with
  | nil =>
    intro l h
    cases l with
    | nil => exact ⟨fun e he => absurd he List.not_mem_nil, fun t => by simp [recR]⟩
    | cons e l => exact absurd h Bool.false_ne_true
  | cons τ r ih =>
    intro l h
    cases l with
    | nil => exact absurd h Bool.false_ne_true
    | cons e l =>
      have h' : andB (andB (andB (eqB τ.ng e.2.1) (Nat.beq τ.w (Nat.mul w e.2.2))) (andB (Nat.ble (Nat.add (Nat.mul 2 al) (Nat.mul (Nat.add e.1.1 e.1.2) g)) 6291456)
          (isSd st sds τ.i (Nat.add τ.r s) (posP al g e.1.2) (arcV al g (Nat.add e.1.1 e.1.2))))) (lnk2 st al g sds w s r l) = true := h
      obtain ⟨h1, h2⟩ := andB_iff.1 h'
      obtain ⟨h3, h4⟩ := andB_iff.1 h1
      obtain ⟨h5, h6⟩ := andB_iff.1 h3
      obtain ⟨h7, h8⟩ := andB_iff.1 h4
      obtain ⟨i1, i2⟩ := ih h2
      refine ⟨fun e' he' => ?_, fun t => ?_⟩
      · rcases List.mem_cons.1 he' with rfl | hm
        · exact Nat.le_of_ble_eq_true h7
        · exact i1 e' hm
      · have h9 : sdG ws O R n (sds.getD τ.i ⟨0, 0, 0, 0, 0, 0⟩) (t + ((Nat.add τ.r s : ℕ) : ℤ)) = val ws O R n (posP al g e.1.2) (arcV al g (e.1.1 + e.1.2)) t :=
          isSd_val ws O R hn hst h8 t
        have h10 : t + (s : ℤ) + (τ.r : ℤ) = t + ((Nat.add τ.r s : ℕ) : ℤ) := by
          show t + (s : ℤ) + (τ.r : ℤ) = t + ((τ.r + s : ℕ) : ℤ)
          push_cast
          ring
        rw [recR_cons, i2 t, z_eq h5 h6, sdf, h10, h9, List.map_cons, List.sum_cons]
        show _ = (w : ℝ) * (sz e.2.1 e.2.2 * val ws O R n (posP al g e.1.2) (arcV al g (e.1.1 + e.1.2)) t + _)
        ring
end Sides
def bx (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b (@Bool.rec (fun _ => Bool) true false b) a
theorem sz_bx (a b : Bool) (x y : ℕ) : sz (bx a b) (x * y) = sz a x * sz b y := by
  cases a <;> cases b <;> simp [sz, bx]
theorem flat_eq {α : Type} (l : List (List α)) : flatL l = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show appL a (flatL l) = _
    rw [ih, appL_eq, List.flatten_cons]
theorem prodN_eq (r s : RowN) : prodN r s = (r.l.map fun t : ℕ × Bool × ℕ => s.l.map fun u : ℕ × Bool × ℕ => ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2))).flatten := by
  rw [prodN, flat_eq, mapL_eq]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [mapL_eq]
  rfl
theorem prod_sum (G : ℕ → ℕ → ℝ) (m : List (ℕ × Bool × ℕ)) : ∀ l : List (ℕ × Bool × ℕ),
    ((l.map fun t : ℕ × Bool × ℕ => m.map fun u : ℕ × Bool × ℕ => ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2))).flatten.map
      fun e : (ℕ × ℕ) × (Bool × ℕ) => sz e.2.1 e.2.2 * G e.1.1 e.1.2).sum = rs l fun j => rs m fun k => G j k := by
  intro l
  induction l with
  | nil => rfl
  | cons t l ih =>
    have e : ((m.map fun u : ℕ × Bool × ℕ => ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2))).map fun e : (ℕ × ℕ) × (Bool × ℕ) => sz e.2.1 e.2.2 * G e.1.1 e.1.2).sum =
        sz t.2.1 t.2.2 * rs m fun k => G t.1 k := by
      clear ih
      induction m with
      | nil => simp [rs_nil]
      | cons u m ih' =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih', rs_cons]
        show sz (bx t.2.1 u.2.1) (t.2.2 * u.2.2) * G t.1 u.1 + _ = _
        rw [sz_bx]
        ring
    rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih, e, rs_cons]
structure VOK (ws : List WaveCoef) (O : R2d) (R : ℝ) (n : ℕ) (sds : List Sd) (al g Dc s w : ℕ) (r : List Tm) (ρ σ : RowN) : Prop where
  den : w * (ρ.D * σ.D) = Dc
  arc : ∀ t ∈ ρ.l, ∀ u ∈ σ.l, 2 * al + (t.1 + u.1) * g ≤ 6291456
  sum : ∀ t : ℤ, recR (sdf ws O R sds n) r (t + (s : ℤ)) = w * rs ρ.l fun j => rs σ.l fun k => val ws O R n (posP al g k) (arcV al g (j + k)) t
theorem lnkV_ok (ws : List WaveCoef) (O : R2d) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {sds : List Sd} {al g Dc s : ℕ} {r : List Tm} {ρ σ : RowN}
    (h : lnkV st al g Dc sds s r ρ σ = true) : VOK ws O R n sds al g Dc s (Dc / (ρ.D * σ.D)) r ρ σ := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := lnk2_sum ws O R hn hst sds h2
  refine ⟨Nat.eq_of_beq_eq_true h1, fun t ht u hu => ?_, fun t => ?_⟩
  · refine h3 ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2)) ?_
    rw [prodN_eq]
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, List.mem_map.2 ⟨u, hu, rfl⟩⟩
  · rw [h4 t, prodN_eq, prod_sum fun j k => val ws O R n (posP al g k) (arcV al g (j + k)) t]
    rfl
theorem rs_ctl (i : ℕ) (F : ℕ → ℝ) : rs (ctlN i).l F = -F (i - 1) + 8 * F i - F (i + 1) := by
  show rs [(i - 1, true, 1), (i, false, 8), (i + 1, true, 1)] F = _
  rw [rs_cons, rs_cons, rs_cons, rs_nil]
  simp only [sz, if_true, Bool.false_eq_true, if_false]
  push_cast
  ring
theorem shared (ws : List WaveCoef) (O : R2d) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {sds : List Sd} {al g Dc s w c ks j k : ℕ} {r : List Tm}
    (h : VOK ws O R n sds al g Dc 0 w r (ctlN c) (ctlN ks)) (hc : 1 ≤ c) (hks : 1 ≤ ks) (hj : 1 ≤ j) (hk : ks ≤ k) (hs : j + k = c + ks)
    (ht : s * st = 2 * g * (k - ks)) : VOK ws O R n sds al g Dc s w r (ctlN j) (ctlN k) := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left] at ht
  have hcj : c = j + δ := by omega
  subst hcj
  have key : ∀ (a b a' b' : ℕ) (t : ℤ), a + b = a' + b' → b' = b + δ →
      val ws O R n (posP al g b) (arcV al g (a + b)) (t + (s : ℤ)) = val ws O R n (posP al g b') (arcV al g (a' + b')) t := by
    intro a b a' b' t e1 e2
    rw [e1]
    refine val_shift ws O R hn hst ?_ _ t
    show 2 * (al + b * g) + s * st = 2 * (al + b' * g)
    rw [ht, e2]
    ring
  refine ⟨h.den, fun t ht' u hu => ?_, fun t => ?_⟩
  ·
    have e : ∀ x ∈ (ctlN j).l, x.1 = j - 1 ∨ x.1 = j ∨ x.1 = j + 1 := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl rfl
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx List.not_mem_nil
    have e' : ∀ x ∈ (ctlN (ks + δ)).l, x.1 = ks + δ - 1 ∨ x.1 = ks + δ ∨ x.1 = ks + δ + 1 := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl rfl
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx List.not_mem_nil
    have top := h.arc (j + δ + 1, true, 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (ks + 1, true, 1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have le : t.1 + u.1 ≤ j + δ + 1 + (ks + 1) := by
      rcases e t ht' with a | a | a <;> rcases e' u hu with b | b | b <;> omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right g le) _).trans top
  · have h1 := h.sum (t + (s : ℤ))
    rw [Nat.cast_zero, add_zero] at h1
    rw [h1]
    simp only [rs_ctl]
    rw [key (j + δ - 1) (ks - 1) (j - 1) (ks + δ - 1) t (by omega) (by omega), key (j + δ - 1) ks (j - 1) (ks + δ) t (by omega) (by omega),
      key (j + δ - 1) (ks + 1) (j - 1) (ks + δ + 1) t (by omega) (by omega), key (j + δ) (ks - 1) j (ks + δ - 1) t (by omega) (by omega),
      key (j + δ) ks j (ks + δ) t (by omega) (by omega), key (j + δ) (ks + 1) j (ks + δ + 1) t (by omega) (by omega),
      key (j + δ + 1) (ks - 1) (j + 1) (ks + δ - 1) t (by omega) (by omega), key (j + δ + 1) ks (j + 1) (ks + δ) t (by omega) (by omega),
      key (j + δ + 1) (ks + 1) (j + 1) (ks + δ + 1) t (by omega) (by omega)]
theorem ctl_ctR (f : ℤ → ℝ) (t : ℤ) : (S04.Row.ctl t).app f = ctR f t := by
  simp only [S04.Row.app, S04.Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ctR]
  push_cast
  ring
theorem ang_cast (x : ℕ) : ang x = π / 6 * ((x : ℝ) / 2 ^ 20) := rfl
theorem fI_eq (ws : List WaveCoef) (O : R2d) {a g n j k : ℕ} (h : 2 * (1048576 + a) + (j + k) * g ≤ 6291456) (t : ℤ) :
    S04.fI ws O (π / 6 + ang a) 0 n g t (j : ℤ) (k : ℤ) = val ws O (circR (π / 6 + ang a)) n 0 (arcP (1048576 + a) g k) t +
      val ws O (circR (π / 6 + ang a)) n (posP (1048576 + a) g k) (arcV (1048576 + a) g (j + k)) t +
      val ws O (circR (π / 6 + ang a)) n (posM (1048576 + a) g j) (arcP (1048576 + a) g j) t := by
  have hj : 2 * (1048576 + a + j * g) ≤ 12582912 := by
    have h1 : (j + k) * g = j * g + k * g := Nat.add_mul j k g
    omega
  have c1 : ((arcP (1048576 + a) g k : ℕ) : ℝ) = 1048576 + a + k * g := by
    show ((1048576 + a + k * g : ℕ) : ℝ) = _
    push_cast
    ring
  have c1' : ((arcP (1048576 + a) g j : ℕ) : ℝ) = 1048576 + a + j * g := by
    show ((1048576 + a + j * g : ℕ) : ℝ) = _
    push_cast
    ring
  have c2 : ((posP (1048576 + a) g k : ℕ) : ℝ) = 2 * (1048576 + a + k * g) := by
    show ((2 * (1048576 + a + k * g) : ℕ) : ℝ) = _
    push_cast
    ring
  have c3 : ((arcV (1048576 + a) g (j + k) : ℕ) : ℝ) = 6291456 - (2 * (1048576 + a) + (j + k) * g) := by
    show ((6291456 - (2 * (1048576 + a) + (j + k) * g) : ℕ) : ℝ) = _
    rw [Nat.cast_sub h]
    push_cast
    ring
  have c4 : ((posM (1048576 + a) g j : ℕ) : ℝ) = 12582912 - 2 * (1048576 + a + j * g) := by
    show ((12582912 - 2 * (1048576 + a + j * g) : ℕ) : ℝ) = _
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [S04.fI, S04.fL, val, val, val]
  set τ : ℝ := 2 * π / (n : ℝ) * (t : ℝ)
  have p1 : (0 : ℝ) + τ = τ + ang 0 := by rw [ang_cast]; push_cast; ring
  have p2 : (0 : ℝ) + τ + 2 * (π / 6 + ang a) + 2 * ang g * ((k : ℤ) : ℝ) = τ + ang 0 + 2 * ang (arcP (1048576 + a) g k) := by
    rw [ang_cast 0, ang_cast (arcP _ _ _), c1, ang_cast a, ang_cast g]
    push_cast
    ring
  have p3 : (0 : ℝ) + τ + 2 * (π / 6 + ang a) + 2 * ang g * ((k : ℤ) : ℝ) = τ + ang (posP (1048576 + a) g k) := by
    rw [ang_cast (posP _ _ _), c2, ang_cast a, ang_cast g]
    push_cast
    ring
  have p4 : (0 : ℝ) + τ - 2 * (π / 6 + ang a) - 2 * ang g * ((j : ℤ) : ℝ) + 2 * π = τ + ang (posP (1048576 + a) g k) + 2 * ang (arcV (1048576 + a) g (j + k)) := by
    rw [ang_cast (posP _ _ _), ang_cast (arcV _ _ _), c2, c3, ang_cast a, ang_cast g]
    push_cast
    ring
  have p5 : τ + ang (posM (1048576 + a) g j) = (0 : ℝ) + τ - 2 * (π / 6 + ang a) - 2 * ang g * ((j : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (2 * π) := by
    rw [ang_cast (posM _ _ _), c4, ang_cast a, ang_cast g]
    push_cast
    ring
  have p6 : τ + ang (posM (1048576 + a) g j) + 2 * ang (arcP (1048576 + a) g j) = (0 : ℝ) + τ + ((1 : ℤ) : ℝ) * (2 * π) := by
    rw [ang_cast (posM _ _ _), ang_cast (arcP _ _ _), c4, c1']
    push_cast
    ring
  rw [p6, p5, gs_int, ← p4, ← p3, ← p2, ← p1]
theorem star (ws : List WaveCoef) (O : R2d) {a g n Dc s w w₁ w₂ : ℕ} {sds : List Sd} {rP rM rV : List Tm} {ρ σ : RowN} (hρ : rowOK ρ = true) (hσ : rowOK σ = true)
    (e₁ : w₁ * σ.D = Dc) (e₂ : w₂ * ρ.D = Dc)
    (hP : ∀ t : ℤ, recR (sdf ws O (circR (π / 6 + ang a)) sds n) rP t = w₁ * rs σ.l fun k => val ws O (circR (π / 6 + ang a)) n 0 (arcP (1048576 + a) g k) t)
    (hM : ∀ t : ℤ, recR (sdf ws O (circR (π / 6 + ang a)) sds n) rM t =
      w₂ * rs ρ.l fun j => val ws O (circR (π / 6 + ang a)) n (posM (1048576 + a) g j) (arcP (1048576 + a) g j) t)
    (hV : VOK ws O (circR (π / 6 + ang a)) n sds (1048576 + a) g Dc s w rV ρ σ) (t : ℤ) :
    (Dc : ℝ) * S04.testVal ws O (π / 6 + ang a) 0 n g (toRow ρ) (toRow σ) t = ctR (recR (sdf ws O (circR (π / 6 + ang a)) sds n) rP) t +
      ctR (recR (sdf ws O (circR (π / 6 + ang a)) sds n) rM) t + ctR (recR (sdf ws O (circR (π / 6 + ang a)) sds n) rV) (t + (s : ℤ)) := by
  obtain ⟨dρ, sρ⟩ := rowOK_sum hρ
  obtain ⟨dσ, sσ⟩ := rowOK_sum hσ
  have f₁ : (w₁ : ℝ) * (σ.D : ℝ) = Dc := by exact_mod_cast e₁
  have f₂ : (w₂ : ℝ) * (ρ.D : ℝ) = Dc := by exact_mod_cast e₂
  have f₃ : (w : ℝ) * ((ρ.D : ℝ) * (σ.D : ℝ)) = Dc := by exact_mod_cast hV.den
  have g₁ : (w : ℝ) * (ρ.D : ℝ) = w₁ := mul_right_cancel₀ dσ.ne' (by linear_combination f₃ - f₁)
  have g₂ : (w : ℝ) * (σ.D : ℝ) = w₂ := mul_right_cancel₀ dρ.ne' (by linear_combination f₃ - f₂)
  have core : ∀ t' : ℤ, (Dc : ℝ) * ((toRow ρ).app fun j : ℤ => (toRow σ).app fun k : ℤ => S04.fI ws O (π / 6 + ang a) 0 n g t' j k) =
      recR (sdf ws O (circR (π / 6 + ang a)) sds n) rP t' + recR (sdf ws O (circR (π / 6 + ang a)) sds n) rM t' +
        recR (sdf ws O (circR (π / 6 + ang a)) sds n) rV (t' + (s : ℤ)) := by
    intro t'
    rw [hP, hM, hV.sum, app_row]
    set P : ℕ → ℝ := fun k => val ws O (circR (π / 6 + ang a)) n 0 (arcP (1048576 + a) g k) t'
    set M : ℕ → ℝ := fun j => val ws O (circR (π / 6 + ang a)) n (posM (1048576 + a) g j) (arcP (1048576 + a) g j) t'
    set V : ℕ → ℕ → ℝ := fun j k => val ws O (circR (π / 6 + ang a)) n (posP (1048576 + a) g k) (arcV (1048576 + a) g (j + k)) t'
    show (Dc : ℝ) * (rs ρ.l (fun j => (toRow σ).app fun k : ℤ => S04.fI ws O (π / 6 + ang a) 0 n g t' (j : ℤ) k) / (ρ.D : ℝ)) =
      w₁ * rs σ.l P + w₂ * rs ρ.l M + w * rs ρ.l fun j => rs σ.l (V j)
    have c1 : rs ρ.l (fun j => (toRow σ).app fun k : ℤ => S04.fI ws O (π / 6 + ang a) 0 n g t' (j : ℤ) k) =
        rs ρ.l fun j => (rs σ.l P + rs σ.l (V j) + σ.D * M j) * (σ.D : ℝ)⁻¹ := by
      refine rs_congr fun x hx => ?_
      rw [app_row, div_eq_mul_inv]
      congr 1
      have c2 : rs σ.l (fun k => S04.fI ws O (π / 6 + ang a) 0 n g t' (x.1 : ℤ) (k : ℤ)) = rs σ.l fun k => P k + V x.1 k + M x.1 :=
        rs_congr fun y hy => fI_eq ws O (hV.arc x hx y hy) t'
      rw [c2, rs_add σ.l (fun k => P k + V x.1 k) fun _ => M x.1, rs_add σ.l P (V x.1), sσ]
    rw [c1, rs_mul, rs_add ρ.l (fun j => rs σ.l P + rs σ.l (V j)) fun j => σ.D * M j, rs_add ρ.l (fun _ => rs σ.l P) fun j => rs σ.l (V j), sρ]
    have c3 : rs ρ.l (fun j => (σ.D : ℝ) * M j) = rs ρ.l M * σ.D := by
      rw [← rs_mul]
      exact rs_congr fun x _ => mul_comm _ _
    rw [c3, ← f₃, ← g₁, ← g₂]
    have dρ' := dρ.ne'
    have dσ' := dσ.ne'
    field_simp
    ring
  rw [S04.testVal, ctl_ctR]
  simp only [ctR]
  have h0 := core t
  have h1 := core (t - 1)
  have h2 := core (t + 1)
  rw [show t + (s : ℤ) - 1 = t - 1 + (s : ℤ) by ring, show t + (s : ℤ) + 1 = t + 1 + (s : ℤ) by ring]
  linear_combination (8 * h0 - h1 - h2) / 6
theorem toRow_ctl {i : ℕ} (hi : 1 ≤ i) : toRow (ctlN i) = S04.Row.ctl (i : ℤ) := by
  show (⟨6, [(((i - 1 : ℕ) : ℤ), -((1 : ℕ) : ℤ)), ((i : ℤ), ((8 : ℕ) : ℤ)), (((i + 1 : ℕ) : ℤ), -((1 : ℕ) : ℤ))]⟩ : S04.Row) = _
  rw [S04.Row.ctl, Nat.cast_sub hi]
  push_cast
  rfl
theorem spE_spec : ∀ (l : List RowN) (k : ℕ), (spE l k).map (fun E : RowE => E.r) = l ∧ ∀ E ∈ spE l k, E.ct = 0 := by
  intro l
  induction l with
  | nil => exact fun k => ⟨rfl, fun E hE => absurd hE List.not_mem_nil⟩
  | cons r l ih =>
    intro k
    obtain ⟨h1, h2⟩ := ih (Nat.succ k)
    refine ⟨?_, fun E hE => ?_⟩
    · show r :: (spE l (Nat.succ k)).map (fun E : RowE => E.r) = r :: l
      rw [h1]
    · rcases List.mem_cons.1 (show E ∈ RowE.mk k 0 r :: spE l (Nat.succ k) from hE) with rfl | hm
      · rfl
      · exact h2 E hm
theorem rows_eq (d : Dn) : d.rows = spE d.sp 0 ++ (List.range d.ma).map fun i : ℕ => RowE.mk (S03.lenL d.sp + i) (d.ja + i) (ctlN (d.ja + i)) := by
  rw [Dn.rows, appL_eq, mapL_eq, iota_eq, List.range_eq_range']
  rfl
theorem rows_map (d : Dn) : d.rows.map (fun E : RowE => toRow E.r) = d.sp.map toRow ++ (List.range d.ma).map fun i : ℕ => toRow (ctlN (d.ja + i)) := by
  rw [rows_eq, List.map_append, List.map_map]
  congr 1
  exact (List.map_map (f := fun E : RowE => E.r) (g := toRow) (l := spE d.sp 0)).symm.trans (congrArg (List.map toRow) (spE_spec d.sp 0).1)
theorem rows_ct (d : Dn) : ∀ E ∈ d.rows, 1 ≤ E.ct → E.r = ctlN E.ct := by
  intro E hE h1
  rw [rows_eq] at hE
  rcases List.mem_append.1 hE with h | h
  · rw [(spE_spec d.sp 0).2 E h] at h1
    exact absurd h1 (by norm_num)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    rfl
theorem dn_rows (kind j₀ j₁ : ℕ) {T : List RowN} {T' : List S04.Row} (hT : T.map toRow = T') : (dnOf kind j₀ j₁ T).rows.map (fun E : RowE => toRow E.r) =
    if kind = 0 then S04.rowsR j₀ j₁ else if kind = 1 then T' else [.raw (j₀ : ℤ)] := by
  rw [rows_map]
  match kind with
  | 0 =>
    rw [if_pos rfl, S04.rowsR]
    match j₀ with
    | 0 =>
      show [toRow (rawN 0), toRow clampN] ++ (List.range (j₁ + 3 - 1)).map (fun i : ℕ => toRow (ctlN (1 + i))) = _
      rw [if_pos rfl]
      congr 1
      exact List.map_congr_left fun i _ => toRow_ctl (by omega)
    | 1 =>
      show [toRow clampN] ++ (List.range (j₁ + 3 - 1)).map (fun i : ℕ => toRow (ctlN (1 + i))) = _
      rw [if_neg one_ne_zero, if_pos rfl]
      congr 1
      exact List.map_congr_left fun i _ => toRow_ctl (by omega)
    | j + 2 =>
      show [] ++ (List.range (j₁ + 3 - (j + 1))).map (fun i : ℕ => toRow (ctlN (j + 1 + i))) = _
      rw [if_neg (by omega), if_neg (by omega), show max 1 (j + 2 - 1) = j + 1 by omega]
      congr 1
      exact List.map_congr_left fun i _ => toRow_ctl (by omega)
  | 1 =>
    rw [if_neg one_ne_zero, if_pos rfl, ← hT]
    show T.map toRow ++ [] = _
    rw [List.append_nil]
  | k + 2 =>
    rw [if_neg (by omega), if_neg (by omega)]
    rfl
theorem rowsT2_eq : rowsT2N.map toRow = S04.rowsT2 := rfl
theorem rowsT3_eq : rowsT3N.map toRow = S04.rowsT3 := rfl
theorem all2_left {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {r : List β}, S02.Lev.all2 f l r = true → ∀ a ∈ l, ∃ b ∈ r, f a b = true := by
  intro l
  induction l with
  | nil => exact fun _ a ha => absurd ha List.not_mem_nil
  | cons x l ih =>
    intro r h a ha
    cases r with
    | nil => exact absurd h Bool.false_ne_true
    | cons y r =>
      obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (f x y) (S02.Lev.all2 f l r) = true from h)
      rcases List.mem_cons.1 ha with rfl | hm
      · exact ⟨y, List.mem_cons_self, h1⟩
      · obtain ⟨b, hb, k⟩ := ih h2 a hm
        exact ⟨b, List.mem_cons_of_mem _ hb, k⟩
theorem all2_right {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {r : List β}, S02.Lev.all2 f l r = true → ∀ b ∈ r, ∃ a ∈ l, f a b = true := by
  intro l
  induction l with
  | nil =>
    intro r h b hb
    cases r with
    | nil => exact absurd hb List.not_mem_nil
    | cons y r => exact absurd h Bool.false_ne_true
  | cons x l ih =>
    intro r h b hb
    cases r with
    | nil => exact absurd hb List.not_mem_nil
    | cons y r =>
      obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (f x y) (S02.Lev.all2 f l r) = true from h)
      rcases List.mem_cons.1 hb with rfl | hm
      · exact ⟨x, List.mem_cons_self, h1⟩
      · obtain ⟨a, ha, k⟩ := ih h2 b hm
        exact ⟨a, List.mem_cons_of_mem _ ha, k⟩
theorem all2_nth {α β : Type} {f : α → β → Bool} (d : α) (d' : β) : ∀ {l : List α} {r : List β}, S02.Lev.all2 f l r = true → ∀ i < r.length, f (l.getD i d) (r.getD i d') = true := by
  intro l
  induction l with
  | nil =>
    intro r h i hi
    cases r with
    | nil => exact absurd hi (Nat.not_lt_zero i)
    | cons y r => exact absurd h Bool.false_ne_true
  | cons x l ih =>
    intro r h i hi
    cases r with
    | nil => exact absurd hi (Nat.not_lt_zero i)
    | cons y r =>
      obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (f x y) (S02.Lev.all2 f l r) = true from h)
      cases i with
      | zero => exact h1
      | succ i => exact ih h2 i (Nat.lt_of_succ_lt_succ hi)
theorem mem_pairs {X Y : List RowE} {ρ σ : RowE} (h1 : ρ ∈ X) (h2 : σ ∈ Y) : (ρ, σ) ∈ pairsE X Y := by
  rw [pairsE, flat_eq, mapL_eq]
  refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨ρ, h1, rfl⟩, ?_⟩
  rw [mapL_eq]
  exact List.mem_map.2 ⟨σ, h2, rfl⟩
theorem lnkT_ok (ws : List WaveCoef) (O : R2d) (R : ℝ) {n st al : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {L : Lvl} (hS : lnkS st al L = true) {oP oM : ℕ} {d : S02.Lev.Nd}
    {ρ σ : RowE} (hρ : 1 ≤ ρ.ct → ρ.r = ctlN ρ.ct) (hσ : 1 ≤ σ.ct → σ.r = ctlN σ.ct) (h : lnkT st al L oP oM d (ρ, σ) = true) :
    d.x = oP + σ.i ∧ d.y = oM + ρ.i ∧ ∃ w : ℕ, VOK ws O R n L.sd al L.g L.Dc d.s w (L.rV.getD d.v []) ρ.r σ.r := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  refine ⟨Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, ?_⟩
  rw [nthL_eq, nthL_eq] at h2
  rcases hc : L.cV.getD d.v 0 with _ | c
  · rw [hc] at h2
    exact ⟨_, lnkV_ok ws O R hn hst h2⟩
  · rw [hc] at h2
    obtain ⟨h5, h6⟩ := andB_iff.1 h2
    obtain ⟨a1, h7⟩ := andB_iff.1 h5
    obtain ⟨a2, a3⟩ := andB_iff.1 h7
    obtain ⟨a4, a5⟩ := andB_iff.1 h6
    have b1 : 1 ≤ ρ.ct := Nat.le_of_ble_eq_true a1
    have b2 : 1 ≤ σ.ct := Nat.le_of_ble_eq_true a2
    have b3 : L.ks ≤ σ.ct := Nat.le_of_ble_eq_true a3
    have b4 : ρ.ct + σ.ct = c + 1 + L.ks := Nat.eq_of_beq_eq_true a4
    have b5 : d.s * st = 2 * L.g * (σ.ct - L.ks) := Nat.eq_of_beq_eq_true a5
    have hlt : d.v < L.cV.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (not_lt.1 hge)] at hc
      exact absurd hc (Nat.succ_ne_zero c).symm
    have k := all2_nth [] 0 hS d.v hlt
    rw [hc] at k
    obtain ⟨k1, k2⟩ := andB_iff.1 k
    have b6 : 1 ≤ L.ks := Nat.le_of_ble_eq_true k1
    rw [hρ b1, hσ b2]
    exact ⟨_, shared ws O R hn hst (lnkV_ok ws O R hn hst k2) (Nat.succ_pos c) b6 b1 b3 b4 b5⟩
end Lnk
theorem linkStmt : LinkStmt := by
  intro ws N n st ps L hn hst hl H p hp hpn
  obtain ⟨h1, h2⟩ := andB_iff.1 hl
  obtain ⟨hS, hA⟩ := andB_iff.1 h2
  have hDc : 1 ≤ L.Dc := Nat.le_of_ble_eq_true h1
  have hDc' : (0 : ℝ) < L.Dc := by exact_mod_cast hDc
  obtain ⟨e, he, hP⟩ := Lnk.all2_left hA p hp
  obtain ⟨q1, q2⟩ := andB_iff.1 hP
  obtain ⟨q3, q4⟩ := andB_iff.1 q1
  obtain ⟨q5, q6⟩ := andB_iff.1 q4
  have ea : L.a = p.a := Nat.eq_of_beq_eq_true q3
  have eg : L.g = p.g := Nat.eq_of_beq_eq_true q5
  have em : L.m = p.m := Nat.eq_of_beq_eq_true q6
  obtain ⟨rY, q7⟩ := andB_iff.1 q2
  obtain ⟨rX, rT⟩ := andB_iff.1 q7
  have eX : (dnOf p.kind p.j₀ p.j₁ rowsT2N).rows.map (fun E : RowE => Lnk.toRow E.r) = p.rx := Lnk.dn_rows _ _ _ Lnk.rowsT2_eq
  have eY : (dnOf p.kind p.k₀ p.k₁ rowsT3N).rows.map (fun E : RowE => Lnk.toRow E.r) = p.ry := Lnk.dn_rows _ _ _ Lnk.rowsT3_eq
  refine ⟨0, fun x y hx hy q hq t => ?_⟩
  obtain ⟨ρ', hρ', hq'⟩ := List.mem_flatMap.1 hq
  obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hq'
  rw [← eX] at hρ'
  rw [← eY] at hσ'
  obtain ⟨ρ, mρ, rfl⟩ := List.mem_map.1 hρ'
  obtain ⟨σ, mσ, rfl⟩ := List.mem_map.1 hσ'
  obtain ⟨d, hd, hT⟩ := Lnk.all2_right rT (ρ, σ) (Lnk.mem_pairs mρ mσ)
  obtain ⟨dx, dy, w, hV⟩ := Lnk.lnkT_ok ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) hn hst hS (Lnk.rows_ct _ ρ mρ) (Lnk.rows_ct _ σ mσ) hT
  have kY := allL_mem _ _ rY σ mσ
  have kX := allL_mem _ _ rX ρ mρ
  obtain ⟨y1, y2⟩ := andB_iff.1 kY
  obtain ⟨y3, y4⟩ := andB_iff.1 y1
  obtain ⟨x1, x2⟩ := andB_iff.1 kX
  obtain ⟨x3, x4⟩ := andB_iff.1 x1
  have hrP := Lnk.lnk1_sum ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) hn hst L.sd y2
  have hrM := Lnk.lnk1_sum ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) hn hst L.sd x2
  rw [nthL_eq] at hrP hrM
  have key := Lnk.star ws (S04.gridN N x y) (a := L.a) x3 y3 (Nat.eq_of_beq_eq_true y4) (Nat.eq_of_beq_eq_true x4) hrP hrM hV t
  have hH := H e he d hd x y hx hy t
  have hN : nodeR ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) n L d t =
      (L.Dc : ℝ) * S04.testVal ws (S04.gridN N x y) (π / 6 + ang L.a) 0 n L.g (Lnk.toRow ρ.r) (Lnk.toRow σ.r) t := by
    rw [key, nodeR, dx, dy]
    show recR (fun i => ctR (Lnk.sdf ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) L.sd n i)) _ t + recR (fun i => ctR (Lnk.sdf ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) L.sd n i)) _ t +
      recR (fun i => ctR (Lnk.sdf ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) L.sd n i)) _ (t + d.s) = _
    rw [Lnk.recR_ct, Lnk.recR_ct, Lnk.recR_ct]
    rfl
  rw [hN, show -((L.Dc : ℝ) * L.m / 2 ^ 60) = (L.Dc : ℝ) * -((L.m : ℝ) / 2 ^ 60) by ring] at hH
  have fin := le_of_mul_le_mul_left hH hDc'
  rw [← ea, ← eg, ← em, hpn]
  exact fin
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.XCut
open Real
namespace E99Hoop.Slim.S18
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev
noncomputable section
def CsStmt : Prop := ∀ tt H : ℕ, 0 < H → 2 ∣ H → 2 * H ∣ 12582912 → tt ≤ 2 ^ 140 →
  ctN tt (2 * H) 0 = tt ∧ snN tt (2 * H) 0 = 0 ∧
  (∀ k : ℕ, |ctN tt (2 * H) k| ≤ tt ∧ |snN tt (2 * H) k| ≤ tt ∧ ctN tt (2 * H) (k + H) = -ctN tt (2 * H) k ∧ snN tt (2 * H) (k + H) = -snN tt (2 * H) k) ∧
  ∀ k : ℕ, (nthL (SI.mk false 0) (cosL tt (Nat.mul 2 H)) (Nat.mod k (Nat.mul 2 H))).z = ctN tt (2 * H) k ∧
    (nthL (SI.mk false 0) (sinL tt (Nat.mul 2 H)) (Nat.mod k (Nat.mul 2 H))).z = snN tt (2 * H) k
def bY (l : LP) (groups : List (List PairCert.Wave)) (p y : ℕ) : ℤ :=
  2 ^ l.bw * ∑ i ∈ Finset.range (waveNum groups p), (ctN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y) +
    ((groups.getD p []).getD i ⟨0, true⟩).sg * snN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y))
def Yz (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (p y j : ℕ) : ℤ × ℤ :=
  Yint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z p y j
def kY (l : LP) : ℕ := 2 ^ (l.bw + 4) * l.tt
def gdP (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (p : ℕ) : GD :=
  gdOf (Nat.mul P.F (Nat.mul P.c P.nc)) l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (groups.getD p []) (slot0 groups p)
def GroupStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z ext : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → l.tt ≤ 2 ^ 140 →
  ext ≤ P.n → ZHolds P l groups Z z → ∀ p < 5,
    IsPack P.F (2 * l.H * (P.n + ext)) (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).re
        (fun D => (Yz l groups z p (D / (P.n + ext)) (D % (P.n + ext) % P.n)).1 + bY l groups p (D / (P.n + ext)) + 2 * kY l) ∧
      IsPack P.F (2 * l.H * (P.n + ext)) (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).im
        (fun D => (Yz l groups z p (D / (P.n + ext)) (D % (P.n + ext) % P.n)).2 + bY l groups p (D / (P.n + ext)) + 2 * kY l) ∧
      ∀ y < 2 * l.H, ∀ j < P.n, |(Yz l groups z p y j).1 + bY l groups p y| ≤ 2 * kY l ∧ |(Yz l groups z p y j).2 + bY l groups p y| ≤ 2 * kY l
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.W4.PosF
namespace E99Hoop.Slim.W4
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev
def cT : List SI := [⟨false, 32312⟩, ⟨false, 31211⟩, ⟨false, 27983⟩, ⟨false, 22848⟩, ⟨false, 16156⟩, ⟨false, 8363⟩, ⟨false, 0⟩, ⟨true, 8363⟩, ⟨true, 16156⟩, ⟨true, 22848⟩,
  ⟨true, 27983⟩, ⟨true, 31211⟩, ⟨true, 32312⟩, ⟨true, 31211⟩, ⟨true, 27983⟩, ⟨true, 22848⟩, ⟨true, 16156⟩, ⟨true, 8363⟩, ⟨false, 0⟩, ⟨false, 8363⟩, ⟨false, 16156⟩, ⟨false, 22848⟩,
  ⟨false, 27983⟩, ⟨false, 31211⟩]
def sT : List SI := [⟨false, 0⟩, ⟨false, 8363⟩, ⟨false, 16156⟩, ⟨false, 22848⟩, ⟨false, 27983⟩, ⟨false, 31211⟩, ⟨false, 32312⟩, ⟨false, 31211⟩, ⟨false, 27983⟩, ⟨false, 22848⟩,
  ⟨false, 16156⟩, ⟨false, 8363⟩, ⟨false, 0⟩, ⟨true, 8363⟩, ⟨true, 16156⟩, ⟨true, 22848⟩, ⟨true, 27983⟩, ⟨true, 31211⟩, ⟨true, 32312⟩, ⟨true, 31211⟩, ⟨true, 27983⟩, ⟨true, 22848⟩,
  ⟨true, 16156⟩, ⟨true, 8363⟩]
def notB (b : Bool) : Bool := @Bool.rec (fun _ => Bool) true false b
def negS (s : SI) : SI := SI.mk (notB s.ng) s.v
def cosF (q y : Nat) : SI := nthL (SI.mk false 0) cT (Nat.mod (Nat.mul q y) 24)
def sinF (b : Bool) (q y : Nat) : SI :=
  (fun s : SI => @Bool.rec (fun _ => SI) s (negS s) b) (nthL (SI.mk false 0) sT (Nat.mod (Nat.mul q y) 24))
structure Tb where
  k : Nat
  f : Nat → SI
def tW (im : Bool) (w : PairCert.Wave) (i : Nat) (t : List Tb) : List Tb :=
  @Bool.rec (fun _ => List Tb)
    (List.cons (Tb.mk (Nat.mul 2 i) (cosF w.q)) (List.cons (Tb.mk (Nat.succ (Nat.mul 2 i)) (sinF w.up w.q)) t))
    (List.cons (Tb.mk (Nat.succ (Nat.mul 2 i)) (cosF w.q)) (List.cons (Tb.mk (Nat.mul 2 i) (sinF (notB w.up) w.q)) t)) im
def tG (im : Bool) (g : List PairCert.Wave) (st : Nat) : List Tb :=
  @List.rec PairCert.Wave (fun _ => Nat → List Tb) (fun _ => List.nil) (fun w _ ih i => tW im w i (ih (Nat.succ i))) g st
def posN (f : Nat → SI) : Nat := catL 40 (mapL (fun y : Nat => @Bool.rec (fun _ => Nat) (f y).v 0 (f y).ng) (iota 0 24))
def negN (f : Nat → SI) : Nat := catL 40 (mapL (fun y : Nat => @Bool.rec (fun _ => Nat) 0 (f y).v (f y).ng) (iota 0 24))
def numC (f : Nat → SI) (k : Nat) : SI :=
  (fun a b : Nat => @Bool.rec (fun _ => SI) (SI.mk true (Nat.shiftLeft (Nat.sub b a) k)) (SI.mk false (Nat.shiftLeft (Nat.sub a b) k)) (Nat.ble b a)) (posN f) (negN f)
structure Te where
  m : Nat
  c : SI
def teOf (m0 : Nat) (t : Tb) : Te := Te.mk (Nat.shiftLeft m0 (Nat.mul 32 t.k)) (numC t.f (Nat.sub 960 (Nat.mul 32 t.k)))
def stepT (Z : Nat) (t : Te) (acc : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) acc (fun _ _ => @Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul (Nat.land Z t.m) t.c.v)) (Nat.sub acc (Nat.mul (Nat.land Z t.m) t.c.v)) t.c.ng) t.c.v
def accT (Z : Nat) (T : List Te) (acc : Nat) : Nat := @List.rec Te (fun _ => Nat → Nat) (fun acc => acc) (fun t _ ih acc => ih (stepT Z t acc)) T acc
structure Cn where
  m0 : Nat
  a0 : Nat
  ml : Nat
  on : Nat
  tp : Nat
  zb : Nat
  kf : Nat → Nat
def cnOf (n : Nat) : Cn :=
  (fun r on u : Nat =>
    { m0 := Nat.mul 4294967295 r
      a0 := Nat.shiftLeft (Nat.add (Nat.mul 64 u) (Nat.mul 549755944960 on)) 960
      ml := Nat.mul 4194303 (repS 40 (Nat.succ (Nat.mul 24 n)))
      on := on
      tp := Nat.mul 549755813888 on
      zb := Nat.mul 2097152 (repS 32 (Nat.mul 30 n))
      kf := fun g => Nat.sub (Nat.mul g u) (Nat.mul 2097152 on) }) (repS 960 n) (repS 40 (Nat.mul 24 n)) (Nat.shiftLeft 1 (Nat.mul 960 n))
variable (C : Cn)
def negT (t : Tb) : Tb := Tb.mk t.k (fun y : Nat => negS (t.f y))
def rowT (Z : Nat) (T : List Tb) : Nat := accT Z (mapL (teOf C.m0) T) (accT C.zb (mapL (teOf C.m0) (mapL negT T)) C.a0)
def cutT (g x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x 978) C.ml) (C.kf g)
def okT (x : Nat) : Bool := Nat.beq (Nat.land x C.tp) 0
def ok2 (A B : Nat) : Bool := andB (okT C (Nat.add A B)) (okT C (Nat.sub A B))
def ok4 (S2 S1 T2 T1 : Nat) : Bool := andB (ok2 C (Nat.add S2 S1) (Nat.add T2 T1)) (ok2 C (Nat.sub S2 S1) (Nat.sub T2 T1))
def xOK (R R1 R2 R3 I1 I2 I3 : Nat) : Bool :=
  andB (ok2 C (Nat.add R (Nat.mul 32312 R2)) (Nat.add (Nat.mul 32312 R1) (Nat.mul 32312 R3)))
  (andB (ok2 C (Nat.sub R (Nat.mul 32312 R2)) (Nat.sub (Nat.mul 32312 I1) (Nat.mul 32312 I3)))
  (andB (ok4 C (Nat.add R (Nat.mul 27983 R2)) (Nat.add (Nat.mul 31211 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.add (Nat.mul 8363 I1) (Nat.mul 22848 I3)))
  (andB (ok4 C (Nat.add R (Nat.mul 16156 R2)) (Nat.mul 27983 R1) (Nat.mul 27983 I2) (Nat.add (Nat.mul 16156 I1) (Nat.mul 32312 I3)))
  (andB (ok4 C R (Nat.sub (Nat.mul 22848 R1) (Nat.mul 22848 R3)) (Nat.mul 32312 I2) (Nat.add (Nat.mul 22848 I1) (Nat.mul 22848 I3)))
  (andB (ok4 C (Nat.sub R (Nat.mul 16156 R2)) (Nat.sub (Nat.mul 16156 R1) (Nat.mul 32312 R3)) (Nat.mul 27983 I2) (Nat.mul 27983 I1))
    (ok4 C (Nat.sub R (Nat.mul 27983 R2)) (Nat.sub (Nat.mul 8363 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.sub (Nat.mul 31211 I1) (Nat.mul 22848 I3))))))))
def c0Of (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 144115209272950784 (Nat.mul 32312 a)) θ) 18
def rG (gs : List (List PairCert.Wave)) (Z : Nat) (im : Bool) (p st g : Nat) : Nat := cutT C g (rowT C Z (tG im (nthL List.nil gs p) st))
def posT (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (C : Cn) (c0 s1 s2 s3 : Nat) =>
      andB (andB (Nat.ble 412316860416 c0) (Nat.ble c0 687194767360))
        (xOK C (Nat.add (Nat.mul 32312 (rG C gs Z false 0 0 64)) (Nat.mul c0 C.on)) (rG C gs Z false 1 s1 4) (rG C gs Z false 2 s2 16) (rG C gs Z false 3 s3 1)
          (rG C gs Z true 1 s1 4) (rG C gs Z true 2 s2 16) (rG C gs Z true 3 s3 1)))
    (cnOf n) (c0Of a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))
def rowsOK (gs : List (List PairCert.Wave)) : Bool :=
  andB (andB (Nat.beq (lenL gs) 5) (andB (Nat.beq (lenL (nthL List.nil gs 4)) 0)
      (Nat.ble (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (Nat.add (lenL (nthL List.nil gs 2)) (lenL (nthL List.nil gs 3)))) 15)))
    (allL (fun p : Nat => andB (Nat.ble (lenL (nthL List.nil gs p)) 8)
      (allL (fun y : Nat => Nat.ble (sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (nthL List.nil gs p))) 262143) (iota 0 24))) (iota 0 4))
end E99Hoop.Slim.W4
end

section -- E99Hoop.Slim.S04.Ray
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
namespace Ray_
open Tree_
def hw (w : Nat) : Nat := Nat.div (Nat.succ (Nat.mul 3 w)) 2
def lev (S : Cov_.RT) (w m : Nat) : Bool := Cov_.hasT S (Nat.sub 1048576 w) 0 w 0 (hw w) m
def lossR (K : LConst) (d : Nat) : Nat := sqN d (Nat.mul 9 (cmN K.tip 1000000 DD))
def raysT (K : LConst) (S : Cov_.RT) (l : List (Nat × Nat)) : Nat → Bool :=
  @List.rec (Nat × Nat) (fun _ => Nat → Bool) (fun w => lev S w (Nat.mul 4 (lossR K w)))
    (fun p _ ih w => andB (andB (Nat.ble p.1 w) (Nat.ble p.2 128)) (andB
      (letN (lossR K (Nat.sub w p.1)) (fun A : Nat => andB (lev S w (cmN (Nat.mul p.2 p.2) 4096 A))
        (lev S p.1 (cmN (Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2)) 4096 A))))
      (ih p.1))) l
end Ray_
def raysB (K : LConst) (R : List Rec) (w : Nat) (l : List (Nat × Nat)) : Bool := andB (Nat.ble w 666) (Ray_.raysT K (Cov_.insRecs R) l w)
namespace Ray_
open Tree_ TipH
variable {ws : List WaveCoef} {C : StepConst} {K : LConst} {S : Cov_.RT}
theorem rayLine (hC : StepBounds ws C) {σ₀ σ₁ t₁ t₂ m₀ m₁ : ℝ} (h0 : 0 ≤ σ₀) (h01 : σ₀ < σ₁) (hσ1 : σ₁ ≤ 1 / 1000) (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (h23 : t₂ ≤ 1 - t₁ - t₂) (c0 : Claim (tablePhi ws) (π / 3 - σ₀ / 3) (π / 3 - σ₀ / 3 + σ₀ * t₁) (π / 3 - σ₀ / 3 + σ₀ * t₂) m₀)
    (c1 : Claim (tablePhi ws) (π / 3 - σ₁ / 3) (π / 3 - σ₁ / 3 + σ₁ * t₁) (π / 3 - σ₁ / 3 + σ₁ * t₂) m₁) {σ : ℝ} (s0 : σ₀ ≤ σ) (s1 : σ ≤ σ₁) :
    Claim (tablePhi ws) (π / 3 - σ / 3) (π / 3 - σ / 3 + σ * t₁) (π / 3 - σ / 3 + σ * t₂)
      (((σ₁ - σ) * m₀ + (σ - σ₀) * m₁) / (σ₁ - σ₀) - boundTip C * ((σ - σ₀) * (σ₁ - σ)) / 2) := by
  intro O ω
  have h2 : 0 ≤ t₂ := h1.trans h12
  have h3 : t₁ + t₂ ≤ 1 := by linarith
  have hsub : ∀ s ∈ Set.Icc σ₀ σ₁, s ∈ Ip := fun s hs => ⟨h0.trans hs.1, hs.2.trans hσ1⟩
  have hs : σ ∈ Ip := hsub σ ⟨s0, s1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = π - (π / 3 - σ / 3 + σ * t₁) - (π / 3 - σ / 3 + σ * t₂) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = ω + A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : R2d, M = O + (circR (π / 3 - σ / 3) * Real.cos A) • e ψ := ⟨_, rfl⟩
  obtain ⟨S1, S2, hS, bS⟩ := walk_path hC M ψ h1 h12 h23
  have hcont : ContinuousOn (walk ws M ψ t₁ t₂) (Set.Icc σ₀ σ₁) := fun s hs' =>
    (hS.d1 s (hsub s hs')).continuousAt.continuousWithinAt
  have h := Path2.le_interp h01 hcont (hS.mono fun s hs' => hsub s (Set.Ioo_subset_Icc_self hs'))
    (fun s hs' => bS s (hsub s (Set.Ioo_subset_Icc_self hs'))) σ s0 s1
  have w0 : walk ws M ψ t₁ t₂ σ₀ ≤ -m₀ := by
    rw [← walk_eq ws M ψ (hsub σ₀ ⟨le_refl σ₀, h01.le⟩) h1 h2 h3]
    linarith [c0 (M - (circR (π / 3 - σ₀ / 3) * Real.cos (π - (π / 3 - σ₀ / 3 + σ₀ * t₁) - (π / 3 - σ₀ / 3 + σ₀ * t₂))) • e ψ)
      (ψ - (π - (π / 3 - σ₀ / 3 + σ₀ * t₁) - (π / 3 - σ₀ / 3 + σ₀ * t₂)))]
  have w1 : walk ws M ψ t₁ t₂ σ₁ ≤ -m₁ := by
    rw [← walk_eq ws M ψ (hsub σ₁ ⟨h01.le, le_refl σ₁⟩) h1 h2 h3]
    linarith [c1 (M - (circR (π / 3 - σ₁ / 3) * Real.cos (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂))) • e ψ)
      (ψ - (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂)))]
  have w2 := walk_eq ws M ψ hs h1 h2 h3
  rw [← hA] at w2 ⊢
  rw [show M - (circR (π / 3 - σ / 3) * Real.cos A) • e ψ = O by rw [hM, add_sub_cancel_right], show ψ - A = ω by rw [hψ]; ring] at w2
  have hd : 0 < σ₁ - σ₀ := by linarith
  have h4 : ((σ₁ - σ) * walk ws M ψ t₁ t₂ σ₀ + (σ - σ₀) * walk ws M ψ t₁ t₂ σ₁) / (σ₁ - σ₀) ≤ -(((σ₁ - σ) * m₀ + (σ - σ₀) * m₁) / (σ₁ - σ₀)) := by
    rw [← neg_div, div_le_div_iff_of_pos_right hd]
    have k1 := mul_le_mul_of_nonneg_left w0 (sub_nonneg.2 s1)
    have k2 := mul_le_mul_of_nonneg_left w1 (sub_nonneg.2 s0)
    linarith
  linarith
theorem ang_666 {w : ℕ} (hw : w ≤ 666) : 3 * ang w ≤ 1 / 1000 := by
  have h1 := ang_mono hw
  have h2 : ang 666 = π / 6 * (666 / 1048576) := by
    rw [ang]
    norm_num
  rw [h2] at h1
  linarith [Real.pi_lt_d4]
def Top (Φ : R2d → R2d → ℝ) (w : ℕ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → π / 6 - ang w ≤ x → 0 ≤ y → y ≤ z → z ≤ π / 2 - 3 * x - y - z → RClaim Φ x y z 0
def Lev (Φ : R2d → R2d → ℝ) (w : ℕ) (m : ℝ) : Prop := ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 - t₁ - t₂ →
  Claim Φ (π / 3 - 3 * ang w / 3) (π / 3 - 3 * ang w / 3 + 3 * ang w * t₁) (π / 3 - 3 * ang w / 3 + 3 * ang w * t₂) m
theorem lev_zero : Lev (tablePhi ws) 0 0 := by
  intro t₁ t₂ _ _ _
  rw [ang_zero, mul_zero, zero_div, sub_zero, zero_mul, zero_mul, add_zero]
  exact claim_unit ws
theorem lev_ok {Φ : R2d → R2d → ℝ} (hS : Cov_.RAll (fun r : Rec => r.Claim Φ) S) {w m : ℕ} (hw' : w ≤ 666) (h : lev S w m = true) :
    Lev Φ w ((m : ℝ) / 2 ^ 60) := by
  intro t₁ t₂ h1 h12 h23
  have hw := Tree_.ang_nonneg w
  have hc := Cov_.hasT_ok hS h
  have e0 : ang (Nat.sub 1048576 w) = π / 6 - ang w := by
    have e : ang (1048576 - w) = ang 1048576 - ang w := ang_sub (hw'.trans (by norm_num))
    rw [ang_30] at e
    exact e
  have eh : 3 / 2 * ang w ≤ ang (Ray_.hw w) := by
    have i1 : 3 * w ≤ 2 * Ray_.hw w := by
      change 3 * w ≤ 2 * ((3 * w + 1) / 2)
      omega
    have i2 := ang_mono i1
    rw [ang_mul, ang_mul] at i2
    push_cast at i2
    linarith
  have b1 : 3 * ang w * t₁ ≤ ang w := by nlinarith
  have b2 : 3 * ang w * t₂ ≤ 3 / 2 * ang w := by nlinarith
  have b3 : 3 * ang w * (t₁ + t₂) ≤ 3 * ang w * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 0 ≤ t₂ := h1.trans h12
  have k : RClaim Φ (ang (Nat.sub 1048576 w)) (3 * ang w * t₁) (3 * ang w * t₂) ((m : ℝ) / 2 ^ 60) := by
    refine hc _ _ ?_ b1 ?_ (b2.trans eh) ?_
    · change ang 0 ≤ _
      rw [ang_zero]
      positivity
    · change ang 0 ≤ _
      rw [ang_zero]
      positivity
    · change 3 * ang (Nat.sub 1048576 w) + _ + _ ≤ _
      rw [e0]
      linarith
  rw [RClaim, e0] at k
  rw [show π / 3 - 3 * ang w / 3 = π / 6 + (π / 6 - ang w) by ring]
  exact k
theorem top_step (hC : StepBounds ws C) {w₀ w₁ : ℕ} (hlt : w₁ < w₀) (hw : w₀ ≤ 666) {L κ m₀ m₁ : ℝ} (hL : 9 * (ang (w₀ - w₁) ^ 2 / 8 * boundTip C) ≤ L)
    (e0 : κ ^ 2 * L ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁) (c0 : Lev (tablePhi ws) w₀ m₀) (c1 : Lev (tablePhi ws) w₁ m₁) (ht : Top (tablePhi ws) w₁ ∨ w₁ = 0) :
    Top (tablePhi ws) w₀ := by
  intro x y z hx hxw hy hyz hzb
  have hlt' := ang_lt hlt
  have hn := Tree_.ang_nonneg w₁
  have hs3 := ang_666 hw
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = π / 2 - 3 * x := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := hy.trans hyz
  have hσ0 : 0 ≤ σ := by linarith
  by_cases hin : π / 6 - ang w₁ ≤ x
  · rcases ht with ht | ht
    · exact ht x y z hx hin hy hyz hzb
    ·
      rw [ht, ang_zero, sub_zero] at hin
      have ex : x = π / 6 := by linarith
      have ey : y = 0 := by linarith
      have ez : z = 0 := by linarith
      subst ex ey ez
      have h1 := claim_unit ws
      rw [RClaim, show π / 6 + π / 6 = π / 3 by ring, add_zero]
      exact h1
  · have hin' : x < π / 6 - ang w₁ := not_le.1 hin
    have hσp : 0 < σ := by linarith
    have hσne : σ ≠ 0 := hσp.ne'
    have t1 : σ * (y / σ) = y := by field_simp
    have t2 : σ * (z / σ) = z := by field_simp
    have b0 : 0 ≤ y / σ := by positivity
    have b1 : y / σ ≤ z / σ := by gcongr
    have b2 : z / σ ≤ 1 - y / σ - z / σ := by
      have h1 : z / σ ≤ (σ - y - z) / σ := by
        gcongr
        linarith
      rwa [sub_div, sub_div, div_self hσne] at h1
    have h := rayLine hC (by linarith : 0 ≤ 3 * ang w₁) (by linarith : 3 * ang w₁ < 3 * ang w₀) hs3 b0 b1 b2 (c1 _ _ b0 b1 b2) (c0 _ _ b0 b1 b2)
      (by linarith : 3 * ang w₁ ≤ σ) (by linarith : σ ≤ 3 * ang w₀)
    rw [t1, t2, show π / 3 - σ / 3 = π / 6 + x by rw [hσ]; ring] at h
    refine E99Hoop.PairCert.Claim.mono h ?_
    refine Cov_.bend (L := L) (κ := 2 - κ) (by linarith) (by linarith) (by linarith) (boundTip_nonneg hC) (le_trans (le_of_eq ?_) hL) e1
      (by rw [show 2 - (2 - κ) = κ by ring]; exact e0)
    rw [ang_sub hlt.le]
    ring
theorem lossR_ok (hK : K.Is C) (d : ℕ) : 9 * (ang d ^ 2 / 8 * boundTip C) ≤ ((lossR K d : ℕ) : ℝ) / 2 ^ 60 := by
  have hT : Up (cmN K.tip 1000000 DD) (boundTip C) := by
    have := up_one.cm (c := K.tip) (d := 1000000) (q := boundTip C) (by norm_num) (by rw [hK.tip]; norm_num)
    rwa [mul_one] at this
  have h := sqN_ok (x := d) (hT.nat 9)
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring
theorem raysT_ok (hK : K.Is C) (hC : StepBounds ws C) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) :
    ∀ (l : List (ℕ × ℕ)) (w : ℕ), w ≤ 666 → raysT K S l w = true → Top (tablePhi ws) w ∨ w = 0
  | [], w, hw, h => by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exact Or.inr h0
    · have h' : lev S w (Nat.mul 4 (lossR K w)) = true := h
      have hL : 9 * (ang (w - 0) ^ 2 / 8 * boundTip C) ≤ ((lossR K w : ℕ) : ℝ) / 2 ^ 60 := by
        rw [Nat.sub_zero]
        exact lossR_ok hK w
      have e0 : (2 : ℝ) ^ 2 * (((lossR K w : ℕ) : ℝ) / 2 ^ 60) ≤ ((Nat.mul 4 (lossR K w) : ℕ) : ℝ) / 2 ^ 60 := by
        rw [Cov_.cast_mul4]
        exact le_of_eq (by ring)
      have e1 : (2 - 2 : ℝ) ^ 2 * (((lossR K w : ℕ) : ℝ) / 2 ^ 60) ≤ 0 := le_of_eq (by ring)
      exact Or.inl (top_step hC h0 hw hL e0 e1 (lev_ok hS hw h') lev_zero (Or.inr rfl))
  | p :: l, w, hw, h => by
    have h' : andB (andB (Nat.ble p.1 w) (Nat.ble p.2 128)) (andB
        (letN (lossR K (Nat.sub w p.1)) (fun A : ℕ => andB (lev S w (cmN (Nat.mul p.2 p.2) 4096 A))
          (lev S p.1 (cmN (Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2)) 4096 A)))) (raysT K S l p.1)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨h3, h4⟩ := andB_iff.1 h1
    obtain ⟨h5, h6⟩ := andB_iff.1 h2
    obtain ⟨c0, c1⟩ := andB_iff.1 h5
    have hle : p.1 ≤ w := ble_iff.1 h3
    have hk : p.2 ≤ 128 := ble_iff.1 h4
    have hr := raysT_ok hK hC hS l p.1 (hle.trans hw) h6
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · rwa [he] at hr
    · refine Or.inl (top_step hC hlt hw (κ := (p.2 : ℝ) / 64) (lossR_ok hK (w - p.1)) (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _))
        (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _)) (lev_ok hS hw c0) (lev_ok hS (hle.trans hw) c1) hr)
      · have e : ((Nat.mul p.2 p.2 : ℕ) : ℝ) = (p.2 : ℝ) * p.2 := Nat.cast_mul _ _
        rw [e]
        have e' : lossR K (Nat.sub w p.1) = lossR K (w - p.1) := rfl
        rw [e']
        ring
      · have e1 : ((Nat.sub 128 p.2 : ℕ) : ℝ) = 128 - (p.2 : ℝ) := by
          have e2 : ((128 - p.2 : ℕ) : ℝ) = ((128 : ℕ) : ℝ) - p.2 := Nat.cast_sub hk
          rw [Nat.cast_ofNat] at e2
          exact e2
        have e : ((Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2) : ℕ) : ℝ) = (128 - (p.2 : ℝ)) * (128 - p.2) := by
          have e3 : ((Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2) : ℕ) : ℝ) = ((Nat.sub 128 p.2 : ℕ) : ℝ) * ((Nat.sub 128 p.2 : ℕ) : ℝ) := Nat.cast_mul _ _
          rw [e3, e1]
        have e' : lossR K (Nat.sub w p.1) = lossR K (w - p.1) := rfl
        rw [e, e']
        ring
end Ray_
section main
open Tree_
variable {ws : List WaveCoef} {C : StepConst} {K : LConst}
set_option maxRecDepth 20000 in
theorem cov_of_raysB (hK : K.Is C) (hC : StepBounds ws C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w) {l : List (ℕ × ℕ)}
    (h : raysB K R w l = true) (a₁ u₀ u₁ v₀ v₁ : ℕ) : Cov (tablePhi ws) (Nat.sub 1048576 w) a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  have h1' : w ≤ 666 := ble_iff.1 h1
  have ht := (Ray_.raysT_ok hK hC (Cov_.insRecs_all R hR) l w h1' h2).resolve_right hw.ne'
  intro x y z hm hx hy hyz hzb
  have hx0 : ang (Nat.sub 1048576 w) ≤ x := lower hx hm.x0
  have e : ang (1048576 - w) = ang 1048576 - ang w := ang_sub (h1'.trans (by norm_num))
  rw [ang_30] at e
  have hx1 : π / 6 - ang w ≤ x := by
    rw [← e]
    exact hx0
  exact ht x y z hx hx1 hy hyz hzb
set_option maxRecDepth 20000 in
theorem Ray_.covT_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C) (hA : LineALemma ws C) {S : Cov_.RT}
    (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) :
    ∀ (T : LvT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), Cov_.covT K 0 S T a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁
  | .o, _, _, _, _, _, _, h => Cov_.outB_ok h
  | .t, a₀, _, _, _, _, _, h => by
    have h0 : 1048576 ≤ a₀ := ble_iff.1 h
    have h1 := ang_mono h0
    rw [ang_30] at h1
    intro x y z hm hx hy hyz hzb
    have hx0 : ang a₀ ≤ x := lower hx hm.x0
    have ex : x = π / 6 := by linarith
    have ey : y = 0 := by linarith
    have ez : z = 0 := by linarith
    subst ex ey ez
    have h2 := claim_unit ws
    rw [RClaim, show π / 6 + π / 6 = π / 3 by ring, add_zero]
    exact h2
  | .l, _, _, _, _, _, _, h => Cov_.leafR_ok hK hC hF hB hA hS h
  | .s, _, _, _, _, _, _, h => Cov_.stripS_ok hK hC hF hA hS h
  | .y, _, _, _, _, _, _, h => Cov_.stripY_ok hK hC hF hA hS h
  | .z, _, _, _, _, _, _, h => Cov_.zeroR_ok hK hC hF hB hA hS h
  | .q _, _, _, _, _, _, _, h => Cov_.stripQ_ok hK hC hF hA hS h
  | .a x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.a x (Ray_.covT_ok hK hC hF hB hA hS T₁ _ _ _ _ _ _ h'.1) (Ray_.covT_ok hK hC hF hB hA hS T₂ _ _ _ _ _ _ h'.2)
  | .u x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.u x (Ray_.covT_ok hK hC hF hB hA hS T₁ _ _ _ _ _ _ h'.1) (Ray_.covT_ok hK hC hF hB hA hS T₂ _ _ _ _ _ _ h'.2)
  | .v x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.v x (Ray_.covT_ok hK hC hF hB hA hS T₁ _ _ _ _ _ _ h'.1) (Ray_.covT_ok hK hC hF hB hA hS T₂ _ _ _ _ _ _ h'.2)
theorem cov_of_covB0 (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {R : List Rec}
    (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {T : LvT} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : covB K 0 R T a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ :=
  Ray_.covT_ok hK hC (StepBounds.four_self hC hws) (lineBLemma hC) (lineALemma hC hws hG) (Cov_.insRecs_all R hR) T _ _ _ _ _ _ h
theorem sortedCert_of_rays (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {R : List Rec}
    (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w) {l : List (ℕ × ℕ)} (hl : raysB K R w l = true) {T : LvT}
    (h : covB K 0 R T 0 (Nat.sub 1048576 w) 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) :=
  sortedCert_of_cov (Cov.a (Nat.sub 1048576 w) (cov_of_covB0 hK hC hG hws hR h) (cov_of_raysB hK hC hR hw hl _ _ _ _ _))
end main
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.PanNum
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
namespace Num_
set_option maxRecDepth 100000 in
theorem pow_dd : (((2 : ℕ) ^ 100 : ℕ) : ℝ) = dd := by
  rw [Nat.cast_pow]
  rfl
set_option maxRecDepth 100000 in
theorem up_eq {x : ℕ} {a b : ℝ} (h : Up x a) (e : b = a) : Up x b := by rw [e]; exact h
set_option maxRecDepth 100000 in
theorem lw_eq {x : ℕ} {a b : ℝ} (h : Lw x a) (e : b = a) : Lw x b := by rw [e]; exact h
set_option maxRecDepth 100000 in
theorem up_of_le {x y : ℕ} {a : ℝ} (h : Up x a) (hxy : x ≤ y) : Up y a := ⟨h.1, h.2.trans (by exact_mod_cast hxy)⟩
set_option maxRecDepth 100000 in
theorem lw_of_le {x y : ℕ} {a b : ℝ} (h : Lw y a) (hxy : x ≤ y) (hab : a ≤ b) : Lw x b := by
  have h1 : (x : ℝ) ≤ y := by exact_mod_cast hxy
  exact h1.trans (le_trans h (mul_le_mul_of_nonneg_right hab dd_pos.le))
set_option maxRecDepth 100000 in
theorem lw_DD : Lw DD 1 := by
  unfold Lw
  rw [DD_cast, one_mul]
set_option maxRecDepth 100000 in
theorem lw_add {x y : ℕ} {a b : ℝ} (hx : Lw x a) (hy : Lw y b) : Lw (Nat.add x y) (a + b) := by
  have h : ((Nat.add x y : ℕ) : ℝ) = x + y := Nat.cast_add x y
  unfold Lw at *
  rw [h, add_mul]
  exact add_le_add hx hy
set_option maxRecDepth 100000 in
theorem lw_nat {x : ℕ} {a : ℝ} (k : ℕ) (hx : Lw x a) : Lw (Nat.mul k x) (k * a) := by
  have h : ((Nat.mul k x : ℕ) : ℝ) = k * x := Nat.cast_mul k x
  unfold Lw at *
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)
set_option maxRecDepth 100000 in
theorem lw_mul {x y : ℕ} {a b : ℝ} (hx : Lw x a) (hy : Lw y b) : Lw (mulL x y) (a * b) := by
  have e : mulL x y = (x * y) / 2 ^ 100 := Nat.shiftRight_eq_div_pow (x * y) 100
  have h := @Nat.cast_div_le ℝ _ _ _ (x * y) (2 ^ 100)
  rw [Nat.cast_mul, pow_dd] at h
  unfold Lw at *
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ dd_pos]
  calc (x : ℝ) * y ≤ a * dd * (b * dd) := mul_le_mul hx hy (Nat.cast_nonneg y) ((Nat.cast_nonneg x).trans hx)
    _ = _ := by ring
set_option maxRecDepth 100000 in
theorem lw_div {x y : ℕ} {a b : ℝ} (hx : Lw x a) (hy : Up y b) (hb : 0 < b) : Lw (divL x y) (a / b) := by
  have hd := dd_pos
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (mul_pos hb hd) hy.2
  have h := @Nat.cast_div_le ℝ _ _ _ (Nat.shiftLeft x 100) y
  rw [shl_cast] at h
  have e : divL x y = Nat.shiftLeft x 100 / y := rfl
  unfold Lw at *
  rw [e]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hy0 hb]
  calc (x : ℝ) * dd * b = x * (b * dd) := by ring
    _ ≤ a * dd * y := mul_le_mul hx hy.2 (mul_nonneg hb.le hd.le) ((Nat.cast_nonneg x).trans hx)
set_option maxRecDepth 100000 in
theorem lw_un {sU x : ℕ} {s b : ℝ} (hx : Lw x b) (hs : Up sU s) (h0 : 0 < s) : Lw (unN sU x) (b / (2 * s)) := by
  have hd := dd_pos
  have hy0 : (0 : ℝ) < sU := lt_of_lt_of_le (mul_pos h0 hd) hs.2
  have h := @Nat.cast_div_le ℝ _ _ _ (Nat.shiftLeft x 99) sU
  have e1 : ((Nat.shiftLeft x 99 : ℕ) : ℝ) = x * (dd / 2) := by
    have e2 : Nat.shiftLeft x 99 = x * 2 ^ 99 := Nat.shiftLeft_eq x 99
    rw [e2, Nat.cast_mul, Nat.cast_pow]
    unfold dd
    norm_num
  rw [e1] at h
  have e : unN sU x = Nat.shiftLeft x 99 / sU := rfl
  unfold Lw at *
  rw [e]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hy0 (by linarith)]
  calc (x : ℝ) * (dd / 2) * (2 * s) = x * (s * dd) := by ring
    _ ≤ b * dd * sU := mul_le_mul hx hs.2 (mul_nonneg h0.le hd.le) ((Nat.cast_nonneg x).trans hx)
set_option maxRecDepth 100000 in
theorem mxN_eq (x y : ℕ) : mxN x y = maxN x y := by
  unfold mxN
  simp only [letN_eq]
set_option maxRecDepth 100000 in
theorem iw_nn : 0 ≤ iw := by
  unfold iw
  positivity
set_option maxRecDepth 100000 in
theorem iw_le : iw ≤ ((275665 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) := by
  have h1 : √3 ≤ 1.7320509 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 := Real.pi_gt_d6
  have e : ((275665 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = 0.275665 := by norm_num
  unfold iw
  rw [e, div_le_iff₀ (by linarith)]
  linarith
variable {C : StepConst} {cn : KConst}
set_option maxRecDepth 100000 in
theorem quartN_up (hc : cn.Is C) {T b2 b3 b4 Z1 Z2 Z3 Z4 : ℕ} {t r2 r3 r4 z1 z2 z3 z4 : ℝ} (ht : Up T t) (h2 : Up b2 r2) (h3 : Up b3 r3) (h4 : Up b4 r4)
    (hz1 : Up Z1 z1) (hz2 : Up Z2 z2) (hz3 : Up Z3 z3) (hz4 : Up Z4 z4) : Up (quartN cn T b2 b3 b4 Z1 Z2 Z3 Z4) (1000 * quart C t r2 r3 r4 z1 z2 z3 z4) := by
  unfold quartN
  simp only [letN_eq]
  have ht2 := ht.mul ht
  have hy2 := hz1.mul hz1
  have hA := (ht2.mul ht2).nat cn.k40
  have hU := ((((ht2.mul h2).nat cn.k31).nat 6).add ((((h2.mul h2).nat 3).add ((ht.mul h3).nat 4)).nat cn.k21)).add (h4.nat cn.k11)
  have hB := (hU.cm (c := 275665) (d := 1000000) (by norm_num) rfl).le (mul_nonneg iw_nn hU.1) (mul_le_mul_of_nonneg_right iw_le hU.1)
  have hC := (hz1.mul ((((ht2.mul ht).nat cn.k31).add (((ht.mul h2).nat cn.k21).nat 3)).add (h3.nat cn.k11))).nat 4
  have hD := ((ht2.mul ((hy2.nat cn.k22).add (hz2.nat cn.k21))).add (h2.mul ((hy2.nat cn.k12).add (hz2.nat cn.k11)))).nat 6
  have hE := (ht.mul ((((hy2.mul hz1).nat cn.k13).add (((hz1.mul hz2).nat cn.k12).nat 3)).add (hz3.nat cn.k11))).nat 4
  have hF := ((((hy2.mul hy2).nat cn.k04).add (((hy2.mul hz2).nat cn.k03).nat 6)).add ((((hz2.mul hz2).nat 3).add ((hz1.mul hz3).nat 4)).nat cn.k02)).add (hz4.nat cn.k01)
  refine up_eq (((((hA.add hB).add hC).add hD).add hE).add hF) ?_
  unfold quart
  rw [hc.h40, hc.h31, hc.h22, hc.h21, hc.h13, hc.h12, hc.h11, hc.h04, hc.h03, hc.h02, hc.h01]
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem sideN_up (hc : cn.Is C) {v w b2 b3 b4 : ℕ} {x y r2 r3 r4 : ℝ} (hv : Up v x) (hw : Up w y) (h2 : Up b2 r2) (h3 : Up b3 r3) (h4 : Up b4 r4) :
    Up (sideN cn v w b2 b3 b4) (2000 * sideQ C x y r2 r3 r4) := by
  unfold sideN ejN
  simp only [letN_eq]
  have two : ∀ {a b : ℕ} {r s : ℝ}, Up a r → Up b s → Up (Nat.add (Nat.mul 2 a) b) (2 * r + s) := fun ha hb => up_eq ((ha.nat 2).add hb) (by push_cast; ring)
  have ej : ∀ {v : ℕ} {x : ℝ}, Up v x → Up v (ej1 x) ∧ Up (Nat.add (mulN v v) b2) (ej2 x r2) ∧ Up (Nat.add (mulN v (Nat.add (mulN v v) (Nat.mul 3 b2))) b3) (ej3 x r2 r3) ∧
      Up (Nat.add (Nat.add (Nat.add (mulN (mulN v v) (Nat.add (mulN v v) (Nat.mul 6 b2))) (Nat.mul 3 (mulN b2 b2))) (Nat.mul 4 (mulN v b3))) b4) (ej4 x r2 r3 r4) := by
    intro v x hv
    have hs := hv.mul hv
    refine ⟨hv, up_eq (hs.add h2) ?_, up_eq ((hv.mul (hs.add (h2.nat 3))).add h3) ?_,
      up_eq (((((hs.mul (hs.add (h2.nat 6))).add ((h2.mul h2).nat 3))).add ((hv.mul h3).nat 4)).add h4) ?_⟩
    · unfold ej2; ring
    · unfold ej3; push_cast; ring
    · unfold ej4; push_cast; ring
  obtain ⟨e1, e2, e3, e4⟩ := ej hv
  obtain ⟨f1, f2, f3, f4⟩ := ej hw
  have q1 := quartN_up hc hv h2 h3 h4 e1 e2 e3 e4
  have q2 := quartN_up hc hw h2 h3 h4 f1 f2 f3 f4
  have q3 := quartN_up hc hv h2 h3 h4 (two f1 e1) (two f2 e2) (two f3 e3) (two f4 e4)
  have q4 := quartN_up hc hw h2 h3 h4 (two e1 f1) (two e2 f2) (two e3 f3) (two e4 f4)
  refine up_eq (((q1.add q2).add q3).add q4) ?_
  unfold sideQ
  ring
set_option maxRecDepth 100000 in
theorem polL_lw {kL qL : ℕ} {k q : ℝ} (hk : Lw kL k) (hq : Lw qL q) : Lw (polL kL qL) (4 * q + 4 * (q * q) + 9 * k + 6 * (k * q)) :=
  lw_eq (lw_add (lw_add (lw_add (lw_nat 4 hq) (lw_nat 4 (lw_mul hq hq))) (lw_nat 9 hk)) (lw_nat 6 (lw_mul hk hq))) (by push_cast; ring)
set_option maxRecDepth 100000 in
theorem polU_up {kU qU : ℕ} {k q : ℝ} (hk : Up kU k) (hq : Up qU q) : Up (polU kU qU) (4 * q + 4 * (q * q) + 9 * k + 6 * (k * q)) :=
  up_eq ((((hq.nat 4).add ((hq.mul hq).nat 4)).add (hk.nat 9)).add ((hk.mul hq).nat 6)) (by push_cast; ring)
set_option maxRecDepth 100000 in
theorem rho_le (ρ : ℝ) : |ρ| ≤ max (max 0 (|1 - ρ| - 1)) (max 0 (|1 + ρ| - 1)) := by
  rcases le_total 0 ρ with h | h
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ 1 + ρ)]
    linarith
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [abs_of_nonpos h, abs_of_nonneg (by linarith : 0 ≤ 1 - ρ)]
    linarith
set_option maxRecDepth 100000 in
theorem abs_le_two {N a b : ℝ} (ha : N = a) (hb : -N = b) : |N| ≤ max (max 0 a) (max 0 b) := by
  rcases le_total 0 N with h | h
  · rw [abs_of_nonneg h]
    exact le_max_of_le_left (le_max_of_le_right ha.le)
  · rw [abs_of_nonpos h]
    exact le_max_of_le_right (le_max_of_le_right hb.le)
set_option maxRecDepth 100000 in
theorem pieceN_up (hc : cn.Is C) {kU kL co cL v w : ℕ} {k c ρ : ℝ} (hk : 0 < k) (hkU : Up kU k) (hkL : Lw kL k) (hco : Up co c) (hcL : Lw cL c) (h1 : 1 ≤ cosq co)
    (hρ : ρ ^ 2 * (1 - c ^ 2) = 1 - k - c ^ 2) (hv : Up v |1 - ρ|) (hw : Up w |1 + ρ|) :
    Up (pieceN cn kU kL co cL v w) (2000 * sideQ C |1 - ρ| |1 + ρ| (k * |c| / √(1 - c ^ 2) ^ 3) (k * |ρ| * (1 + 2 * c ^ 2) / √(1 - c ^ 2) ^ 4)
      |k * (4 * c * ρ ^ 2 * (2 + c ^ 2) / √(1 - c ^ 2) ^ 5 - k * c * (1 + 2 * c ^ 2) / √(1 - c ^ 2) ^ 7)|) := by
  have hq0 : 0 < 1 - c ^ 2 := (hco.cq h1).pos h1
  have hi : Up (isqN (cosq co)) (1 / √(1 - c ^ 2)) := (hco.cq h1).isq h1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(1 - c ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hq0
  have hs2 : s ^ 2 = 1 - c ^ 2 := by rw [hs]; exact Real.sq_sqrt hq0.le
  rw [← hs] at hi ⊢
  unfold pieceN
  simp only [letN_eq, mxN_eq]
  have hc0 := hco.1
  have i2 := hi.mul hi
  have i4 := i2.mul i2
  have hqU := hco.mul hco
  have hqL := lw_mul hcL hcL
  have hb2 : Up _ (k * |c| / s ^ 3) := up_eq ((hkU.mul hco).mul (i2.mul hi)) (by rw [abs_of_nonneg hc0]; ring)
  have hr := ((hv.sub lw_DD).max (hw.sub lw_DD)).le (abs_nonneg ρ) (rho_le ρ)
  have hb3 : Up _ (k * |ρ| * (1 + 2 * c ^ 2) / s ^ 4) := up_eq (((hkU.mul hr).mul (up_one.add (hqU.nat 2))).mul i4) (by push_cast; ring)
  have hN := (((up_one.nat 8).sub (polL_lw hkL hqL)).max ((polU_up hkU hqU).sub (lw_nat 8 lw_DD))).le
    (abs_nonneg (8 - (4 * (c * c) + 4 * (c * c * (c * c)) + 9 * k + 6 * (k * (c * c))))) (abs_le_two (by push_cast; ring) (by push_cast; ring))
  have hb4 : Up _ |k * (4 * c * ρ ^ 2 * (2 + c ^ 2) / s ^ 5 - k * c * (1 + 2 * c ^ 2) / s ^ 7)| := up_eq ((hb2.mul i4).mul hN) (by
    have e1 : 4 * c * ρ ^ 2 * (2 + c ^ 2) / s ^ 5 = 4 * c * (1 - k - c ^ 2) * (2 + c ^ 2) / s ^ 7 := by
      rw [← hρ, ← hs2, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have e2 : k * (4 * c * ρ ^ 2 * (2 + c ^ 2) / s ^ 5 - k * c * (1 + 2 * c ^ 2) / s ^ 7) =
        k * c / s ^ 7 * (8 - (4 * (c * c) + 4 * (c * c * (c * c)) + 9 * k + 6 * (k * (c * c)))) := by
      rw [e1]
      ring
    have e3 : 0 ≤ k * c / s ^ 7 := by positivity
    rw [e2, abs_mul, abs_of_nonneg e3, abs_of_nonneg hc0]
    ring)
  exact sideN_up hc hv hw hb2 hb3 hb4
set_option maxRecDepth 100000 in
def rh (R A : ℝ) : ℝ := R * Real.cos A / √(1 - (R * Real.sin A) ^ 2)
set_option maxRecDepth 100000 in
theorem co_eq (R A : ℝ) : 1 - (R * Real.sin A) ^ 2 = 1 - R ^ 2 + (R * Real.cos A) ^ 2 := by
  have := Real.sin_sq_add_cos_sq A
  linear_combination (-(R ^ 2)) * this
set_option maxRecDepth 100000 in
theorem rh_base {R : ℝ} (h0 : 0 ≤ R) (h1 : R < 1) (A : ℝ) :
    0 < 1 - (R * Real.sin A) ^ 2 ∧ rh R A ^ 2 * (1 - (R * Real.sin A) ^ 2) = 1 - (1 - R ^ 2) - (R * Real.sin A) ^ 2 ∧ -1 ≤ rh R A ∧ rh R A ≤ 1 := by
  have hk : 0 < 1 - R ^ 2 := by nlinarith
  have hp : 0 < 1 - (R * Real.sin A) ^ 2 := by
    rw [co_eq]
    linarith [sq_nonneg (R * Real.cos A)]
  have h2 : |rh R A| ≤ 1 := by
    have h3 : |R * Real.cos A| ≤ √(1 - (R * Real.sin A) ^ 2) := Real.abs_le_sqrt (by rw [co_eq]; linarith)
    unfold rh
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (Real.sqrt_pos.2 hp)]
    exact h3
  refine ⟨hp, ?_, (abs_le.1 h2).1, (abs_le.1 h2).2⟩
  unfold rh
  rw [div_pow, Real.sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']
  have := Real.sin_sq_add_cos_sq A
  linear_combination R ^ 2 * this
set_option maxRecDepth 100000 in
theorem frac_aux {k u v : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (h : u ≤ v) : u * √(k + v ^ 2) ≤ v * √(k + u ^ 2) := by
  have hv := hu.trans h
  have h2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu h 2
  refine (pow_le_pow_iff_left₀ (mul_nonneg hu (Real.sqrt_nonneg _)) (mul_nonneg hv (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith
set_option maxRecDepth 100000 in
theorem frac_mono {k u v : ℝ} (hk : 0 < k) (h : u ≤ v) : u / √(k + u ^ 2) ≤ v / √(k + v ^ 2) := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
  rcases le_total 0 u with hu | hu
  · exact frac_aux hk hu h
  · rcases le_total 0 v with hv | hv
    · exact (mul_nonpos_of_nonpos_of_nonneg hu (Real.sqrt_nonneg _)).trans (mul_nonneg hv (Real.sqrt_nonneg _))
    · have h3 := frac_aux hk (by linarith : 0 ≤ -v) (by linarith : -v ≤ -u)
      rw [neg_sq, neg_sq] at h3
      linarith
set_option maxRecDepth 100000 in
theorem rh_mono {R x y : ℝ} (h0 : 0 ≤ R) (h1 : R < 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) : rh R y ≤ rh R x := by
  unfold rh
  rw [co_eq, co_eq]
  exact frac_mono (by nlinarith) (mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hx hy hxy) h0)
structure Lev (s R : ℝ) (sL sU RU kU : ℕ) : Prop where
  pos : 0 < s
  hR : R = 1 / (2 * s)
  low : Lw sL s
  low1 : 1 ≤ sL
  upp : Up sU s
  RU : Up RU R
  kU : Up kU (1 - R ^ 2)
structure PtOK (R : ℝ) (x cU cL m p : ℕ) : Prop where
  hx : x ≤ 6291456
  upp : Up cU (R * Real.sin (ang x))
  low : Lw cL (R * Real.sin (ang x))
  g : 1 ≤ cosq cU
  hm : Up m (1 - rh R (ang x))
  hp : Up p (1 + rh R (ang x))
variable {s R : ℝ} {sL sU RU kU : ℕ}
set_option maxRecDepth 100000 in
theorem pt_core (h : Lev s R sL sU RU kU) (h1 : R < 1) {c d : ℕ} {cz σ : ℝ} (hc : |(c : ℝ) * uu - cz| ≤ 512 * uu) (hd : |(d : ℝ) * uu - σ| ≤ 512 * uu) (hcz : 0 ≤ cz) (hσ : 0 ≤ σ)
    (e : cz ^ 2 + σ ^ 2 = 1) (hg : 1 ≤ cosq (ovN sL (upN d))) :
    Up (ovN sL (upN d)) (R * σ) ∧ Lw (unN sU (loN d)) (R * σ) ∧
      Up (Nat.add DD (mulN (mulN RU (upN c)) (isqN (cosq (ovN sL (upN d)))))) (1 + R * cz / √(1 - (R * σ) ^ 2)) ∧
      Up (Nat.sub DD (divL (unN sU (loN c)) (rtN (Nat.sub DD (mulL (unN sU (loN d)) (unN sU (loN d))))))) (1 - R * cz / √(1 - (R * σ) ^ 2)) := by
  have h0 : 0 ≤ R := h.RU.1
  have hcU : Up (ovN sL (upN d)) (R * σ) := up_eq (ovN_up (up_upN hd hσ) h.low h.low1) (by rw [h.hR]; ring)
  have hcL : Lw (unN sU (loN d)) (R * σ) := lw_eq (lw_un (lw_loN hd hσ) h.upp h.pos) (by rw [h.hR]; ring)
  have hq := hcU.cq hg
  have hq0 := hq.pos hg
  refine ⟨hcU, hcL, up_eq (up_one.add ((h.RU.mul (up_upN hc hcz)).mul (hq.isq hg))) (by ring), ?_⟩
  have hd1 : Up (Nat.sub DD (mulL (unN sU (loN d)) (unN sU (loN d)))) (1 - (R * σ) ^ 2) :=
    (up_one.sub (lw_mul hcL hcL)).le hq0.le (by rw [← pow_two]; exact le_max_right _ _)
  have hr0 := Real.sqrt_pos.2 hq0
  have hL : Lw (unN sU (loN c)) (R * cz) := lw_eq (lw_un (lw_loN hc hcz) h.upp h.pos) (by rw [h.hR]; ring)
  have hr := lw_div hL hd1.rt hr0
  have h2 : R * cz / √(1 - (R * σ) ^ 2) ≤ 1 := by
    rw [div_le_one hr0]
    apply Real.le_sqrt_of_sq_le
    have e1 : (R * cz) ^ 2 + (R * σ) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * e
    nlinarith
  exact (up_one.sub hr).le (by linarith) (le_max_right _ _)
set_option maxRecDepth 100000 in
theorem ptN_ok (h : Lev s R sL sU RU kU) (h1 : R < 1) {x : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool} (hf : ptN sL sU RU x f = true) :
    ∃ cU cL m p : ℕ, PtOK R x cU cL m p ∧ f cU cL m p = true := by
  unfold ptN at hf
  simp only [letN_eq] at hf
  generalize hw : csU (ifN (Nat.ble x 3145728) x (Nat.sub 6291456 x)) = w at hf
  obtain ⟨c, d⟩ := w
  dsimp only at hf
  rw [andB_iff, andB_iff] at hf
  obtain ⟨⟨h2, h3⟩, h4⟩ := hf
  have hx : x ≤ 6291456 := ble_iff.1 h2
  have hg := ble_iff.1 h3
  have hσ : 0 ≤ Real.sin (ang x) := Real.sin_nonneg_of_nonneg_of_le_pi (ang_nonneg x) (by rw [← ang_180]; exact ang_le _ _ hx)
  have hone := Real.cos_sq_add_sin_sq (ang x)
  by_cases hb : Nat.ble x 3145728 = true
  · rw [ifN_true hb] at hw
    have e := csU_err (ble_iff.1 hb)
    rw [hw] at e
    obtain ⟨k1, k2, k3, k4⟩ := pt_core h h1 (parts_of_norm e).1 (parts_of_norm e).2 (cos_nn (ble_iff.1 hb)) hσ hone hg
    rw [hb] at h4
    exact ⟨_, _, _, _, ⟨hx, k1, k2, hg, k4, k3⟩, h4⟩
  · have h5 : 3145728 ≤ x := le_of_not_ge fun h' => hb (ble_iff.2 h')
    rw [ifN_false hb] at hw
    have h6 : 6291456 - x ≤ 3145728 := by omega
    have e : ‖cv (csU (6291456 - x)) - zz (ang (6291456 - x))‖ ≤ 512 * uu := csU_err h6
    have hw' : csU (6291456 - x) = ⟨c, d⟩ := hw
    rw [hw'] at e
    have e1 : ang (6291456 - x) = π - ang x := by
      have : ang (6291456 - x) + ang x = π := by rw [← ang_plus, Nat.sub_add_cancel hx, ang_180]
      linarith
    have e2 := (parts_of_norm e).1
    have e3 := (parts_of_norm e).2
    have e4 := cos_nn h6
    rw [e1, Real.cos_pi_sub] at e2 e4
    rw [e1, Real.sin_pi_sub] at e3
    obtain ⟨k1, k2, k3, k4⟩ := pt_core h h1 e2 e3 e4 hσ (by rw [neg_sq]; exact hone) hg
    rw [Bool.not_eq_true] at hb
    rw [hb] at h4
    exact ⟨_, _, _, _, ⟨hx, k1, k2, hg, up_eq k3 (by unfold rh; ring), up_eq k4 (by unfold rh; ring)⟩, h4⟩
set_option maxRecDepth 100000 in
theorem sin_up {A B : ℝ} (h0 : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ π / 2) : Real.sin A ≤ Real.sin B :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hB hAB
set_option maxRecDepth 100000 in
theorem sin_down {A B : ℝ} (h0 : π / 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ π) : Real.sin B ≤ Real.sin A := by
  rw [← Real.sin_pi_sub A, ← Real.sin_pi_sub B]
  exact sin_up (by linarith) (by linarith) (by linarith)
set_option maxRecDepth 100000 in
theorem piece_ok (hc : cn.Is C) (h : Lev s R sL sU RU kU) (h1 : R < 1) (hk : 1 ≤ cosq RU) {y y1 cU cL m p cU' cL' m' p' : ℕ} (hy : PtOK R y cU cL m p)
    (hy1 : PtOK R y1 cU' cL' m' p') {A : ℝ} (hA1 : ang y ≤ A) (hA2 : A ≤ ang y1) :
    Up (pieceN cn kU (cosq RU) (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) (minN cL cL') m' p) (2000 * sideD4 C R A) := by
  have h0 : 0 ≤ R := h.RU.1
  have hA0 : 0 ≤ A := (ang_nonneg y).trans hA1
  have h6 : ang y1 ≤ π := by rw [← ang_180]; exact ang_le _ _ hy1.hx
  have hAp : A ≤ π := hA2.trans h6
  have hσ : 0 ≤ Real.sin A := Real.sin_nonneg_of_nonneg_of_le_pi hA0 hAp
  obtain ⟨-, b2, b3, b4⟩ := rh_base h0 h1 A
  have hv : Up m' |1 - rh R A| := hy1.hm.le (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith [rh_mono h0 h1 hA0 hA2 h6])
  have hw : Up p |1 + rh R A| := hy.hp.le (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith [rh_mono h0 h1 (ang_nonneg y) hA1 hAp])
  have hcL : Lw (minN cL cL') (R * Real.sin A) := by
    rw [minN_eq]
    rcases le_total A (π / 2) with hA | hA
    · exact lw_of_le hy.low (min_le_left _ _) (mul_le_mul_of_nonneg_left (sin_up (ang_nonneg y) hA1 hA) h0)
    · exact lw_of_le hy1.low (min_le_right _ _) (mul_le_mul_of_nonneg_left (sin_down hA hA2 h6) h0)
  have hco : Up (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) (R * Real.sin A) ∧
      1 ≤ cosq (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) := by
    by_cases hb : andB (Nat.ble y 3145728) (Nat.ble 3145728 y1) = true
    · rw [ifN_true hb]
      exact ⟨h.RU.le (mul_nonneg h0 hσ) (mul_le_of_le_one_right h0 (Real.sin_le_one A)), hk⟩
    · rw [ifN_false hb]
      rw [andB_iff, ble_iff, ble_iff] at hb
      refine ⟨(hy.upp.max hy1.upp).le (mul_nonneg h0 hσ) ?_, ?_⟩
      · by_cases h7 : y ≤ 3145728
        · have h8 : y1 ≤ 3145728 := by
            by_contra h9
            exact hb ⟨h7, by omega⟩
          exact le_max_of_le_right (mul_le_mul_of_nonneg_left (sin_up hA0 hA2 (by rw [← ang_90]; exact ang_le _ _ h8)) h0)
        · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (sin_down (by rw [← ang_90]; exact ang_le _ _ (by omega)) hA1 hAp) h0)
      · rw [maxN_eq]
        rcases max_choice cU cU' with h7 | h7
        · rw [h7]; exact hy.g
        · rw [h7]; exact hy1.g
  exact pieceN_up hc (k := 1 - R ^ 2) (by nlinarith) h.kU (h.RU.cq hk) hco.1 hcL hco.2 b2 hv hw
set_option maxRecDepth 100000 in
theorem goN_ok (hc : cn.Is C) (h : Lev s R sL sU RU kU) (h1 : R < 1) (hk : 1 ≤ cosq RU) {st x1 : ℕ} {k : ℕ → Bool} : ∀ (n y cU cL m p acc : ℕ), PtOK R y cU cL m p →
    goN cn sL sU RU kU (cosq RU) st x1 k n y cU cL p acc = true →
      ∃ M : ℕ, acc ≤ M ∧ k M = true ∧ ∀ A : ℝ, (1 ≤ n ∨ y < x1) → ang y ≤ A → A ≤ ang x1 → Up M (2000 * sideD4 C R A)
  | 0, y, cU, cL, m, p, acc, _, hf => by
    have hf' : andB (Nat.ble x1 y) (k acc) = true := hf
    rw [andB_iff, ble_iff] at hf'
    refine ⟨acc, le_rfl, hf'.2, fun A hn _ _ => ?_⟩
    have := hf'.1
    omega
  | n + 1, y, cU, cL, m, p, acc, hy, hf => by
    have hf' : goS cn sL sU RU kU (cosq RU) st x1 (goN cn sL sU RU kU (cosq RU) st x1 k n) y cU cL p acc = true := hf
    unfold goS at hf'
    simp only [letN_eq, mxN_eq] at hf'
    obtain ⟨cU', cL', m', p', hy1, hf2⟩ := ptN_ok h h1 hf'
    obtain ⟨M, hM1, hM2, hM3⟩ := goN_ok hc h h1 hk n _ _ _ _ _ _ hy1 hf2
    rw [maxN_eq] at hM1
    refine ⟨M, (le_max_left _ _).trans hM1, hM2, fun A _ hA1 hA2 => ?_⟩
    rcases le_or_gt A (ang (minN (Nat.add y st) x1)) with hA | hA
    · exact up_of_le (piece_ok hc h h1 hk hy hy1 hA1 hA) ((le_max_right _ _).trans hM1)
    · refine hM3 A (Or.inr ?_) hA.le hA2
      by_contra h9
      exact absurd (hA.trans_le hA2) (not_lt.2 (ang_le _ _ (not_lt.1 h9)))
set_option maxRecDepth 100000 in
theorem finN_ok {acc : ℕ} {S : ℝ} (hR : Up RU R) (h : Up acc (2000 * S)) : S / 16 + R ^ 2 / 2 ≤ ((finN RU acc : ℕ) : ℝ) / 2 ^ 100 := by
  have h1 := (h.cm (c := 1) (d := 32000) (by norm_num) rfl).add ((hR.mul hR).cm (c := 1) (d := 2) (by norm_num) rfl)
  have h2 := h1.2
  have e : ((1 : ℕ) : ℝ) / ((32000 : ℕ) : ℝ) * (2000 * S) + ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (R * R) = S / 16 + R ^ 2 / 2 := by push_cast; ring
  rw [e] at h2
  rw [le_div_iff₀ (by positivity)]
  exact h2
set_option maxRecDepth 100000 in
theorem sideB_ok (hc : cn.Is C) {a x0 x1 n : ℕ} {k : ℕ → Bool} (h : Lev (Real.sin (π / 6 + ang a)) (circR (π / 6 + ang a)) sL sU RU kU)
    (hf : sideB cn a sL sU RU kU (cosq RU) x0 x1 n k = true) : ∃ M : ℕ, SideLe C (circR (π / 6 + ang a)) (ang x0) (ang x1) ((M : ℝ) / 2 ^ 100) ∧ k M = true := by
  unfold sideB at hf
  simp only [letN_eq] at hf
  by_cases h0 : Nat.beq a 0 = true
  · rw [h0] at hf
    have ha : a = 0 := Nat.eq_of_beq_eq_true h0
    have hR : circR (π / 6 + ang a) = 1 := by
      have e : π / 6 + ang a = π / 6 := by rw [ha]; unfold ang; simp
      unfold circR
      rw [e, Real.sin_pi_div_six]
      norm_num
    refine ⟨finN RU (sideN cn 0 (Nat.mul 2 DD) 0 0 0), ?_, hf⟩
    have h1 := h.RU
    rw [hR] at h1 ⊢
    have h2 : Up (Nat.mul 2 DD) 2 := up_eq (up_one.nat 2) (by push_cast; ring)
    have h3 := finN_ok h1 (sideN_up hc up_zero h2 up_zero up_zero up_zero)
    unfold SideLe
    rw [if_neg (lt_irrefl _)]
    rwa [one_pow] at h3
  · rw [Bool.not_eq_true] at h0
    rw [h0] at hf
    have hf' := andB_iff.1 hf
    obtain ⟨h1, h2⟩ := hf'
    rw [andB_iff, ble_iff, ble_iff] at h1
    obtain ⟨hk, hn⟩ := h1
    have hR1 : circR (π / 6 + ang a) < 1 := by
      have h3 := (h.RU.cq hk).pos hk
      have h4 := h.RU.1
      nlinarith
    obtain ⟨cU, cL, m, p, hy, h5⟩ := ptN_ok h hR1 h2
    obtain ⟨M, -, h6, h7⟩ := goN_ok hc h hR1 hk n _ _ _ _ _ _ hy h5
    refine ⟨finN RU M, ?_, h6⟩
    unfold SideLe
    rw [if_pos hR1]
    intro A hA1 hA2
    exact finN_ok h.RU (h7 A (Or.inl hn) hA1 hA2)
set_option maxRecDepth 100000 in
theorem err_ok (hc : cn.Is C) {n g kx ky ν M1 M3 m m' rho : ℕ} {α : ℝ} (hn : 0 < n) (hr : 2 * √(circR α ^ 2 + √3 / 2 * √(circR α ^ 2 - 1 / 4)) ≤ (rho : ℝ) / 2 ^ 20)
    (h : m' * 2 ^ 100 + e1N cn n rho + e2N (9 * kx + ν * ky) g (M1 + M3) ≤ m * 2 ^ 100) :
    (m' : ℝ) / 2 ^ 60 + errL C ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) α n (2 * ang g) ((kx : ℝ) / 1152) ((ν : ℝ) / 9) ((ky : ℝ) / 1152) ≤ (m : ℝ) / 2 ^ 60 := by
  have hu := uu_pos
  have h1 : ((m' * 2 ^ 100 : ℕ) : ℝ) + (e1N cn n rho : ℝ) + (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) ≤ ((m * 2 ^ 100 : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.2 h
  have h2 := mul_le_mul_of_nonneg_right h1 hu.le
  rw [add_mul, add_mul, units60, units60] at h2
  have t1 : 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR α) ≤ (e1N cn n rho : ℝ) * uu := by
    have t := turnN_sound hc hn hr
    have t2 : ((35 * turnN cn n rho : ℕ) : ℝ) / ((27 : ℕ) : ℝ) ≤ (e1N cn n rho : ℝ) := succ_div (35 * turnN cn n rho) 27 (by norm_num)
    have t3 := mul_le_mul_of_nonneg_right t2 hu.le
    have e : 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR α) = 35 / 27 * turnErr C (circR α) n := by unfold turnErr; ring
    rw [e]
    refine le_trans ?_ t3
    calc 35 / 27 * turnErr C (circR α) n ≤ 35 / 27 * ((turnN cn n rho : ℝ) * uu) := mul_le_mul_of_nonneg_left t (by norm_num)
      _ = _ := by push_cast; ring
  have t2 : 5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * (2 * ang g) ^ 4 * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) ≤
      (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) * uu := by
    have t : ((779272730 * (9 * kx + ν * ky) * g ^ 4 * (M1 + M3) : ℕ) : ℝ) / ((4031078400000 * 2 ^ 20 : ℕ) : ℝ) ≤ (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) :=
      succ_div (779272730 * (9 * kx + ν * ky) * g ^ 4 * (M1 + M3)) (4031078400000 * 2 ^ 20) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right t hu.le)
    have hX : 0 ≤ 5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) := by positivity
    calc _ = (2 * π) ^ 4 * (5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100)) := by
          unfold ang
          ring
      _ ≤ 155854546 / 100000 * (5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100)) :=
          mul_le_mul_of_nonneg_right pi4 hX
      _ = _ := by
          unfold uu
          push_cast
          ring
  unfold errL
  linarith
end Num_
open Num_
set_option maxRecDepth 100000 in
theorem panErrB_ok {C : StepConst} {cn : KConst} (hc : cn.Is C) {p : Pan} {n1 n3 m' : ℕ} (h : panErrB cn p n1 n3 m' = true) : p.Err C m' := by
  unfold panErrB at h
  simp only [letN_eq, andB_iff] at h
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, h1, h2⟩ := h
  have g3' : p.a ≤ 1048576 := ble_iff.1 g3
  have hs := sin_half (a := p.a) (by omega)
  have e : π / 6 + ang p.a = ang (1048576 + p.a) := by rw [ang_plus, ang_30]
  have hsa : |((csU (Nat.add 1048576 p.a)).s : ℝ) * uu - Real.sin (π / 6 + ang p.a)| ≤ 512 * uu := by
    rw [e]
    exact (parts_of_norm (csU_err (x := 1048576 + p.a) (by omega))).2
  obtain ⟨hL, hL1⟩ : Lw (loN (csU (Nat.add 1048576 p.a)).s) (Real.sin (π / 6 + ang p.a)) ∧ 1 ≤ loN (csU (Nat.add 1048576 p.a)).s := saN_ok (by omega)
  have hU := up_upN hsa (by linarith)
  have hR := ovN_up up_one hL hL1
  have hR1 : circR (π / 6 + ang p.a) ≤ 1 := by
    unfold circR
    rw [div_le_one (by linarith)]
    linarith
  have hr := lw_un lw_DD hU (by linarith)
  have hlev : Lev (Real.sin (π / 6 + ang p.a)) (circR (π / 6 + ang p.a)) (loN (csU (Nat.add 1048576 p.a)).s) (upN (csU (Nat.add 1048576 p.a)).s)
      (ovN (loN (csU (Nat.add 1048576 p.a)).s) DD) (Nat.sub DD (mulL (unN (upN (csU (Nat.add 1048576 p.a)).s) DD) (unN (upN (csU (Nat.add 1048576 p.a)).s) DD))) := by
    refine ⟨by linarith, rfl, hL, hL1, hU, hR, ?_⟩
    have h0 : 0 ≤ circR (π / 6 + ang p.a) := hR.1
    refine (up_one.sub (lw_mul hr hr)).le (by nlinarith) (le_trans (le_of_eq ?_) (le_max_right _ _))
    unfold circR
    ring
  obtain ⟨M1, s1, h3⟩ := sideB_ok hc hlev h2
  obtain ⟨M3, s3, h4⟩ := sideB_ok hc hlev h3
  have p20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hn : 1 ≤ p.n := ble_iff.1 g1
  have g6' : 2 * p.a + p.g * (p.hx + p.hy) ≤ 4 * 1048576 := ble_iff.1 g6
  rw [minN_eq, maxN_eq] at s1
  unfold Pan.Err
  rw [p20]
  exact ⟨hn, ble_iff.1 g2, g3', ble_iff.1 g4, ble_iff.1 g5, g6', (M1 : ℝ) / 2 ^ 100, (M3 : ℝ) / 2 ^ 100, by positivity, by positivity, s1, s3,
    err_ok hc hn (rhoOK_sound hs hsa h1) (ble_iff.1 h4)⟩
end
end E99Hoop.Slim.S04
end
