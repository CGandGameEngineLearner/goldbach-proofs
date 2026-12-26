import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part034
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part036
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part040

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

section -- E99Hoop.Cert.XProd
namespace E99Hoop.PairCert
def sg1 (c : ℕ) (f : ℕ → ℤ) (t : ℕ) : ℤ := if t < c then f t else 1
theorem mod_chunk {c nc k v : ℕ} (hv : v < c) : (c * k + v) % (c * nc) = c * (k % nc) + v := by
  rw [Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hv, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero, Nat.add_comm]
theorem turn_num {P : Par} (h : P.Good) {e : ℕ → ℤ} (he : ∀ j < P.n, 16 * |e j| ≤ 17 * 2 ^ P.se) {a b z rot : ℕ}
    (ha : IsPack (47 * P.F) P.c a (fun l => e (P.c * ((z + rot / P.c) % P.nc) + l) + 2 ^ (P.se + 1)))
    (hb : IsPack (47 * P.F) P.c b (fun l => e (P.c * ((z + (rot / P.c + 1)) % P.nc) + l) + 2 ^ (P.se + 1))) :
    IsPack (47 * P.F) (P.c + 1) ((a >>> (47 * P.F * (rot % P.c)) + (b &&& (2 ^ (47 * P.F * (rot % P.c)) - 1)) <<< (47 * P.F * (P.c - rot % P.c))) + P.con.topE)
      (sg1 P.c fun l => e ((P.c * z + l + rot) % P.n)) := by
  have hc := h.c_pos
  have hr : rot % P.c < P.c := Nat.mod_lt _ hc
  have hrot := Nat.div_add_mod rot P.c
  set r : ℕ := rot % P.c with hr'
  set q : ℕ := rot / P.c with hq'
  have hE : (0 : ℤ) < 2 ^ P.se := by positivity
  have eE : (2 : ℤ) ^ (P.se + 1) = 2 * 2 ^ P.se := by rw [pow_succ]; ring
  have eF : (2 : ℤ) ^ (P.se + 2) = 4 * 2 ^ P.se := by rw [pow_add]; ring
  have hF : (2 : ℤ) ^ (P.se + 2) ≤ 2 ^ (47 * P.F) := pow_le_pow_right₀ (by norm_num) (by have := h.smse; omega)
  have hin : ∀ k l : ℕ, l < P.c → P.c * (k % P.nc) + l < P.n := by
    intro k l hl
    have h1 : k % P.nc < P.nc := Nat.mod_lt _ h.nc_pos
    calc P.c * (k % P.nc) + l < P.c * (k % P.nc) + P.c := by omega
      _ = P.c * (k % P.nc + 1) := by ring
      _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ h1
  have lo : ∀ k l : ℕ, l < P.c → 0 ≤ e (P.c * (k % P.nc) + l) + 2 ^ (P.se + 1) := by
    intro k l hl; have := he _ (hin k l hl); have := neg_abs_le (e (P.c * (k % P.nc) + l)); rw [eE]; linarith
  have up : ∀ k l : ℕ, l < P.c → e (P.c * (k % P.nc) + l) + 2 ^ (P.se + 1) < 2 ^ (47 * P.F) := by
    intro k l hl; have := he _ (hin k l hl); have := le_abs_self (e (P.c * (k % P.nc) + l)); rw [eE]; linarith
  have h1 := ha.drop (fun l hl => lo _ l hl) (fun l hl => up _ l hl) r
  have h2 := hb.take (fun l hl => lo _ l hl) (fun l hl => up _ l hl) hr.le
  have h3 := (h1.append h2).pad (m := P.c + 1) (by omega)
  have h4 := h3.add h.topE_pack
  rw [Nat.shiftLeft_eq]
  refine h4.congr ?_
  intro t ht
  unfold sg1
  by_cases c1 : t < P.c
  · rw [if_pos (by omega), if_pos c1, if_pos c1]
    by_cases c2 : t < P.c - r
    · rw [if_pos c2]
      have e1 : P.c * z + t + rot = P.c * (z + q) + (r + t) := by rw [← hrot]; ring
      have e2 : (P.c * z + t + rot) % P.n = P.c * ((z + q) % P.nc) + (r + t) := by
        rw [e1]; exact mod_chunk (by omega)
      beta_reduce; rw [e2]; ring
    · rw [if_neg c2]
      have e1 : P.c * z + t + rot = P.c * (z + (q + 1)) + (t - (P.c - r)) := by
        have e3 : P.c * (z + (q + 1)) = P.c * z + P.c * q + P.c := by ring
        rw [← hrot, e3]; omega
      have e2 : (P.c * z + t + rot) % P.n = P.c * ((z + (q + 1)) % P.nc) + (t - (P.c - r)) := by
        rw [e1]; exact mod_chunk (by omega)
      beta_reduce; rw [e2]; ring
  · rw [if_neg (by omega), if_neg c1, if_neg c1]; ring
def EsHolds (P : Par) (es : List Pr) (e : ℕ → ℤ × ℤ) : Prop :=
  es.length = P.nc ∧ ∀ z < P.nc, IsPack (47 * P.F) P.c (es.getD z ⟨0, 0⟩).re (fun l => (e (P.c * z + l)).1 + 2 ^ (P.se + 1)) ∧
    IsPack (47 * P.F) P.c (es.getD z ⟨0, 0⟩).im (fun l => (e (P.c * z + l)).2 + 2 ^ (P.se + 1))
theorem rotL_length {α : Type} (l : List α) (q : ℕ) (hq : q ≤ l.length) : (rotL l q).length = l.length := by
  rw [rotL_eq, List.length_append, List.length_drop, List.length_take, min_eq_left hq]; omega
theorem turnE_pack {P : Par} (h : P.Good) {es : List Pr} {e : ℕ → ℤ × ℤ} (hes : EsHolds P es e)
    (he : ∀ j < P.n, 16 * |(e j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ P.se) {rot : ℕ} (hrot : rot < P.n) :
    (turnE P.con rot es).length = P.nc ∧ ∀ z < P.nc,
      IsPack (47 * P.F) (P.c + 1) ((turnE P.con rot es).getD z ⟨0, 0⟩).re (sg1 P.c fun l => (e ((P.c * z + l + rot) % P.n)).1) ∧
        IsPack (47 * P.F) (P.c + 1) ((turnE P.con rot es).getD z ⟨0, 0⟩).im (sg1 P.c fun l => (e ((P.c * z + l + rot) % P.n)).2) := by
  obtain ⟨hl, hes⟩ := hes
  have hq : rot / P.c < P.nc := Nat.div_lt_of_lt_mul hrot
  have l1 : (rotL es (rot / P.c)).length = P.nc := by rw [rotL_length _ _ (by omega), hl]
  have l2 : (rotL es (rot / P.c + 1)).length = P.nc := by rw [rotL_length _ _ (by omega), hl]
  have key : turnE P.con rot es = List.zipWith (fun a b : Pr => Pr.mk
      ((a.re >>> (47 * P.F * (rot % P.c)) + (b.re &&& (2 ^ (47 * P.F * (rot % P.c)) - 1)) <<< (47 * P.F * (P.c - rot % P.c))) + P.con.topE)
      ((a.im >>> (47 * P.F * (rot % P.c)) + (b.im &&& (2 ^ (47 * P.F * (rot % P.c)) - 1)) <<< (47 * P.F * (P.c - rot % P.c))) + P.con.topE))
      (rotL es (rot / P.c)) (rotL es (rot / P.c + 1)) := by
    rw [← zipL_eq]; rfl
  refine ⟨by rw [key, List.length_zipWith, l1, l2, min_self], ?_⟩
  intro z hz
  rw [key, getD_zip' _ _ _ z (Pr.mk 0 0) (Pr.mk 0 0) (Pr.mk 0 0) (by omega) (by omega), getD_rotL _ es _ z (by omega) (by omega), getD_rotL _ es _ z (by omega) (by omega), hl]
  have a := hes ((z + rot / P.c) % P.nc) (Nat.mod_lt _ h.nc_pos)
  have b := hes ((z + (rot / P.c + 1)) % P.nc) (Nat.mod_lt _ h.nc_pos)
  exact ⟨turn_num h (e := fun j => (e j).1) (fun j hj => (he j hj).1) a.1 b.1, turn_num h (e := fun j => (e j).2) (fun j hj => (he j hj).2) a.2 b.2⟩
theorem chunkG_pack {P : Par} (h : P.Good) {g : ℕ → ℤ} (hg : ∀ j < P.n, |g j| ≤ 3 * 2 ^ P.sm) {x z : ℕ} (hz : z < P.nc) (hx : IsPack P.F P.n x (fun j => g j + 2 ^ (P.sm + 2))) :
    IsPack P.F (P.c + 1) (chunkG P.con x z) (sg1 P.c fun l => g (P.c * z + l)) := by
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have eM : (2 : ℤ) ^ (P.sm + 2) = 4 * 2 ^ P.sm := by rw [pow_add]; ring
  have eM3 : (2 : ℤ) ^ (P.sm + 3) = 8 * 2 ^ P.sm := by rw [pow_add]; ring
  have hF : (2 : ℤ) ^ (P.sm + 3) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := h.smse; omega)
  have h1 := IsPack.chunk (c := P.c) (nc := P.nc) (z := z) hx (fun j hj => by have := hg j hj; have := neg_abs_le (g j); rw [eM]; linarith)
    (fun j hj => by have := hg j hj; have := le_abs_self (g j); rw [eM]; linarith) hz
  have h2 := (h1.pad (m := P.c + 1) (by omega)).add h.topG_pack
  refine IsPack.congr (x := chunkG P.con x z) h2 ?_
  intro t _
  unfold sg1
  by_cases c1 : t < P.c
  · rw [if_pos c1, if_pos c1, if_pos c1]; ring
  · rw [if_neg c1, if_neg c1, if_neg c1]; ring
def pr (c : ℕ) (u v : ℕ → ℤ) (t : ℕ) : ℤ := if t % 47 ≤ c then u (t % 47) * v (t / 47) else 0
theorem pr_diag {c l : ℕ} (hc : c ≤ 45) (hl : l < c) (f g : ℕ → ℤ) : pr c (sg1 c f) (sg1 c g) (48 * l) = f l * g l := by
  have e1 : 48 * l % 47 = l := by omega
  have e2 : 48 * l / 47 = l := by omega
  unfold pr sg1
  rw [e1, e2, if_pos hl.le, if_pos hl, if_pos hl]
theorem mul_pack {P : Par} (h : P.Good) {x y : ℕ} {u v : ℕ → ℤ} (hx : IsPack P.F (P.c + 1) x u) (hy : IsPack (47 * P.F) (P.c + 1) y v) :
    IsPack P.F (48 * P.c + 1) (x * y) (pr P.c u v) := hx.mulc hy (by have := h.c_hi; omega)
structure TrHolds (P : Par) (t : Tr) (A N I : ℕ → ℤ) : Prop where
  re : IsPack P.F (48 * P.c + 1) t.re A
  ng : IsPack P.F (48 * P.c + 1) t.ng N
  im : IsPack P.F (48 * P.c + 1) t.im I
theorem TrHolds.add {P : Par} {t t' : Tr} {A N I A' N' I' : ℕ → ℤ} (h : TrHolds P t A N I) (h' : TrHolds P t' A' N' I') :
    TrHolds P (addT t t') (fun i => A i + A' i) (fun i => N i + N' i) (fun i => I i + I' i) := ⟨h.re.add h'.re, h.ng.add h'.ng, h.im.add h'.im⟩
def dA (P : Par) (g e : ℕ → ℤ × ℤ) (z : ℕ) : ℕ → ℤ := pr P.c (sg1 P.c fun l => (g (P.c * z + l)).1) (sg1 P.c fun l => (e (P.c * z + l)).1)
def dN (P : Par) (g e : ℕ → ℤ × ℤ) (z : ℕ) : ℕ → ℤ := pr P.c (sg1 P.c fun l => (g (P.c * z + l)).2) (sg1 P.c fun l => (e (P.c * z + l)).2)
def dI (P : Par) (g e : ℕ → ℤ × ℤ) (z t : ℕ) : ℤ := pr P.c (sg1 P.c fun l => (g (P.c * z + l)).1) (sg1 P.c fun l => (e (P.c * z + l)).2) t +
  pr P.c (sg1 P.c fun l => (g (P.c * z + l)).2) (sg1 P.c fun l => (e (P.c * z + l)).1) t
theorem prodC_pack {P : Par} (h : P.Good) {x : Pr} {g : ℕ → ℤ × ℤ} (hg : ∀ j < P.n, |(g j).1| + |(g j).2| ≤ 3 * 2 ^ P.sm)
    (hx : IsPack P.F P.n x.re (fun j => (g j).1 + 2 ^ (P.sm + 2)) ∧ IsPack P.F P.n x.im (fun j => (g j).2 + 2 ^ (P.sm + 2))) {es : List Pr} {e : ℕ → ℤ × ℤ}
    (hl : es.length = P.nc) (he : ∀ z < P.nc, IsPack (47 * P.F) (P.c + 1) (es.getD z ⟨0, 0⟩).re (sg1 P.c fun l => (e (P.c * z + l)).1) ∧
      IsPack (47 * P.F) (P.c + 1) (es.getD z ⟨0, 0⟩).im (sg1 P.c fun l => (e (P.c * z + l)).2)) :
    (prodC P.con x es).length = P.nc ∧ ∀ z < P.nc, TrHolds P ((prodC P.con x es).getD z ⟨0, 0, 0⟩) (dA P g e z) (dN P g e z) (dI P g e z) := by
  have key : prodC P.con x es = List.zipWith (fun (z : ℕ) (E : Pr) => Tr.mk (chunkG P.con x.re z * E.re) (chunkG P.con x.im z * E.im)
      (chunkG P.con x.re z * E.im + chunkG P.con x.im z * E.re)) (List.range' 0 P.nc) es := by
    rw [← zipL_eq, ← iota_eq]; rfl
  refine ⟨by rw [key, List.length_zipWith, List.length_range', hl, min_self], ?_⟩
  intro z hz
  have ez : (List.range' 0 P.nc).getD z 0 = z := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_range']; exact hz), List.getElem_range']; omega
  rw [key, getD_zip' _ _ _ z 0 (Pr.mk 0 0) (Tr.mk 0 0 0) (by rw [List.length_range']; exact hz) (by omega), ez]
  have c1 := chunkG_pack h (g := fun j => (g j).1) (fun j hj => by have := hg j hj; have := abs_nonneg (g j).2; linarith) hz hx.1
  have c2 := chunkG_pack h (g := fun j => (g j).2) (fun j hj => by have := hg j hj; have := abs_nonneg (g j).1; linarith) hz hx.2
  obtain ⟨e1, e2⟩ := he z hz
  exact ⟨mul_pack h c1 e1, mul_pack h c2 e2, (mul_pack h c1 e2).add (mul_pack h c2 e1)⟩
theorem d_bd {P : Par} {g e : ℕ → ℤ × ℤ} (hg : ∀ j < P.n, |(g j).1| + |(g j).2| ≤ 3 * 2 ^ P.sm)
    (he : ∀ j < P.n, 16 * |(e j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ P.se) {z : ℕ} (hz : z < P.nc) (t : ℕ) :
    16 * |dA P g e z t - dN P g e z t| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) ∧ 16 * |dI P g e z t| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) := by
  have hM : (1 : ℤ) ≤ 2 ^ P.sm := one_le_pow₀ (by norm_num)
  have hE : (1 : ℤ) ≤ 2 ^ P.se := one_le_pow₀ (by norm_num)
  have hME : (0 : ℤ) ≤ 2 ^ P.sm * 2 ^ P.se := by positivity
  have hin : ∀ l < P.c, P.c * z + l < P.n := by
    intro l hl
    calc P.c * z + l < P.c * z + P.c := by omega
      _ = P.c * (z + 1) := by ring
      _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ hz
  unfold dA dN dI pr
  by_cases c1 : t % 47 ≤ P.c
  · rw [if_pos c1, if_pos c1, if_pos c1, if_pos c1]
    have u : |sg1 P.c (fun l => (g (P.c * z + l)).1) (t % 47)| + |sg1 P.c (fun l => (g (P.c * z + l)).2) (t % 47)| ≤ 3 * 2 ^ P.sm := by
      unfold sg1
      split_ifs with c2
      · exact hg _ (hin _ c2)
      · rw [abs_one]; linarith
    have v : 16 * |sg1 P.c (fun l => (e (P.c * z + l)).1) (t / 47)| ≤ 17 * 2 ^ P.se ∧ 16 * |sg1 P.c (fun l => (e (P.c * z + l)).2) (t / 47)| ≤ 17 * 2 ^ P.se := by
      unfold sg1
      split_ifs with c2
      · exact he _ (hin _ c2)
      · rw [abs_one]; constructor <;> linarith
    have r := prod_abs (g1 := sg1 P.c (fun l => (g (P.c * z + l)).1) (t % 47)) (g2 := sg1 P.c (fun l => (g (P.c * z + l)).2) (t % 47)) v.1 v.2
    have w := mul_le_mul_of_nonneg_right u (show (0 : ℤ) ≤ 17 * 2 ^ P.se by positivity)
    constructor
    · linarith [r.1]
    · linarith [r.2]
  · rw [if_neg c1, if_neg c1, if_neg c1, if_neg c1]
    simp only [sub_zero, add_zero, abs_zero, mul_zero]
    constructor <;> linarith
theorem cutX_num {P : Par} (h : P.Good) {x q : ℕ} {A N : ℕ → ℤ} (hx : IsPack P.F (48 * P.c + 1) x A) (hq : IsPack P.F (48 * P.c + 1) q N)
    (hb : ∀ t, 16 * |A t - N t| ≤ 153 * (2 ^ P.sm * 2 ^ P.se)) :
    IsPack (48 * P.F) P.c (((P.con.kpX + x) - q) >>> P.sX &&& P.con.m48X) (fun l => (A (48 * l) - N (48 * l) + 2 ^ (P.sX - 1)) / 2 ^ P.sX + P.bX) := by
  have hF := h.F_pos
  have hc := h.c_pos
  have hsF : P.sX ≤ P.F - 2 := by have := h.sX_add; have := h.sx_lo; have := h.smse; omega
  have hk : IsPack P.F (48 * P.c + 1) P.con.kpX (fun _ => 2 ^ (P.F - 2) + 2 ^ (P.sX - 1)) := by
    refine (const_pack hF (48 * P.c + 1) (2 ^ (P.F - 2) + 2 ^ (P.sX - 1))).congr ?_
    intro i _; push_cast; ring
  have hME : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := by positivity
  have e1 : (16 : ℤ) * (2 ^ P.sm * 2 ^ P.se) ≤ 2 ^ (P.F - 2) := by
    calc (16 : ℤ) * (2 ^ P.sm * 2 ^ P.se) = 2 ^ (P.sm + P.se + 4) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (P.F - 2) := pow_le_pow_right₀ (by norm_num) (by have := h.smse; omega)
  have e2 : (2 : ℤ) ^ (P.sX - 1) ≤ 2 ^ (P.F - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e3 : (2 : ℤ) ^ P.F = 4 * 2 ^ (P.F - 2) := by
    calc (2 : ℤ) ^ P.F = 2 ^ (P.F - 2 + 2) := by congr 1; have := h.smse; omega
      _ = 4 * 2 ^ (P.F - 2) := by rw [pow_add]; ring
  have e4 : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
  have lo : ∀ t : ℕ, 0 ≤ 2 ^ (P.F - 2) + 2 ^ (P.sX - 1) + A t - N t := by
    intro t; have := hb t; have := neg_abs_le (A t - N t); linarith
  have up : ∀ t : ℕ, 2 ^ (P.F - 2) + 2 ^ (P.sX - 1) + A t - N t < 2 ^ P.F := by
    intro t; have := hb t; have := le_abs_self (A t - N t); rw [e3]; linarith
  have h1 := (hk.add hx).sub hq (fun t _ => by linarith [lo t])
  have h2 := h1.pick (k := 48) (c := P.c) (s := P.sX) (m := P.F - P.sX) hF (by norm_num) (fun t _ => lo t) (fun t _ => up t) (by omega) (by omega)
    (fun l _ => by have e : P.sX + (P.F - P.sX) = P.F := by omega
                   rw [e]; exact up _)
  refine h2.congr ?_
  intro l _
  have e5 : (2 : ℤ) ^ (P.F - 2) = P.bX * 2 ^ P.sX := by
    unfold Par.bX; push_cast; rw [← pow_add]; congr 1; omega
  have e6 : (2 : ℤ) ^ (P.F - 2) + 2 ^ (P.sX - 1) + A (48 * l) - N (48 * l) = (A (48 * l) - N (48 * l) + 2 ^ (P.sX - 1)) + P.bX * 2 ^ P.sX := by rw [← e5]; ring
  rw [e6, Int.add_mul_ediv_right _ _ (by positivity)]
theorem cutX_pack {P : Par} (h : P.Good) {t : Tr} {A N I : ℕ → ℤ} (ht : TrHolds P t A N I)
    (hb : ∀ i, 16 * |A i - N i| ≤ 153 * (2 ^ P.sm * 2 ^ P.se) ∧ 16 * |I i| ≤ 153 * (2 ^ P.sm * 2 ^ P.se)) :
    IsPack (48 * P.F) P.c (cutX P.con t).re (fun l => (A (48 * l) - N (48 * l) + 2 ^ (P.sX - 1)) / 2 ^ P.sX + P.bX) ∧
      IsPack (48 * P.F) P.c (cutX P.con t).im (fun l => (I (48 * l) + 2 ^ (P.sX - 1)) / 2 ^ P.sX + P.bX) := by
  refine ⟨cutX_num h ht.re ht.ng fun i => (hb i).1, ?_⟩
  have h1 := cutX_num h ht.im (zero_pack P.F (48 * P.c + 1)) (fun i => by rw [sub_zero]; exact (hb i).2)
  rw [Nat.sub_zero] at h1
  refine IsPack.congr (x := (cutX P.con t).im) h1 ?_
  intro l _
  rw [sub_zero]
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.TreeCheck
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
variable {K : LConst} {C : StepConst}
theorem ang_le_iff {x y : ℕ} : ang x ≤ ang y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hn
    have h1 : (y : ℝ) < x := by exact_mod_cast not_le.1 hn
    have h2 : ang y < ang x := by
      unfold ang
      have := Real.pi_pos
      gcongr
    linarith
  · exact ang_le x y
structure InB (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ) : Prop where
  a : a₀ < a₁
  u : u₀ < u₁
  v : v₀ < v₁
  s : 3 * a₁ + u₁ + v₁ ≤ 3145728
  au : a₀ + u₁ < 2097152
  av : a₀ + v₁ < 2097152
theorem insideB_ok {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : insideB a₀ a₁ u₀ u₁ v₀ v₁ = true) : InB a₀ a₁ u₀ u₁ v₀ v₁ := by
  unfold insideB at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  exact ⟨ble_iff.1 h1, ble_iff.1 h2, ble_iff.1 h3, ble_iff.1 h4, ble_iff.1 h5, ble_iff.1 h6⟩
theorem Up.cast {x y : ℕ} {a : ℝ} (h : Up x a) (e : y = x) : Up y a := by rw [e]; exact h
theorem nat_perm (a b c d : ℕ) : Nat.add a (Nat.add (Nat.add b c) d) = Nat.add (Nat.add (Nat.add a b) c) d := by
  change a + (b + c + d) = a + b + c + d
  omega
theorem bA_up (hK : K.Is C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : InB a₀ a₁ u₀ u₁ v₀ v₁)
    (g1 : 1 ≤ cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) u₁)))) (g2 : 1 ≤ cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) v₁)))) :
    Up (bA K a₀ a₁ u₀ u₁ v₀ v₁) (boundA C (π / 6 + ang a₀) (π / 6 + ang a₁) (ang u₁) (ang v₁) (ang u₀ + ang v₀) (ang u₁ + ang v₁)) := by
  obtain ⟨ha, hu, hv, hs, hau, hav⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨hsL, hsL1⟩ := saN_ok (a := a₀) (by omega)
  have hR := RN_up (a := a₀) (by omega)
  have q1 : π / 6 + ang a₀ + ang u₁ = ang (Nat.add (Nat.add 1048576 a₀) u₁) := by
    have := ang_plus (1048576 + a₀) u₁
    rw [ang_plus 1048576 a₀, ang_30] at this
    exact this.symm
  have q2 : π / 6 + ang a₀ + ang v₁ = ang (Nat.add (Nat.add 1048576 a₀) v₁) := by
    have := ang_plus (1048576 + a₀) v₁
    rw [ang_plus 1048576 a₀, ang_30] at this
    exact this.symm
  have q3 : ang u₁ + ang v₁ = ang (Nat.add u₁ v₁) := (ang_plus u₁ v₁).symm
  have q4 : ang u₀ + ang v₀ = ang (Nat.add u₀ v₀) := (ang_plus u₀ v₀).symm
  have q5 : π / 6 + ang a₁ + ang (Nat.add u₁ v₁) = ang (Nat.add (Nat.add 1048576 a₁) (Nat.add u₁ v₁)) := by
    have := ang_plus (1048576 + a₁) (u₁ + v₁)
    rw [ang_plus 1048576, ang_30] at this
    exact this.symm
  have q6 : ∀ s : ℕ, 2 * (π / 6 + ang a₀) + ang s = ang (Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s) := by
    intro s
    have := ang_plus (2 * 1048576 + 2 * a₀) s
    rw [ang_plus (2 * 1048576), ang_two, ang_two, ang_30] at this
    rw [mul_add]
    exact this.symm
  have q7 : 2 * (π / 6 + ang a₁) + ang (Nat.add u₁ v₁) = ang (Nat.add (Nat.add 2097152 (Nat.mul 2 a₁)) (Nat.add u₁ v₁)) := by
    have := ang_plus (2 * 1048576 + 2 * a₁) (u₁ + v₁)
    rw [ang_plus (2 * 1048576), ang_two, ang_two, ang_30] at this
    rw [mul_add]
    exact this.symm
  have q8 : π / 6 + ang a₀ + ang (Nat.add u₀ v₀) = ang (Nat.add (Nat.add 1048576 a₀) (Nat.add u₀ v₀)) := by
    have := ang_plus (1048576 + a₀) (u₀ + v₀)
    rw [ang_plus 1048576, ang_30] at this
    exact this.symm
  have e1 : Nat.add u₀ v₀ = u₀ + v₀ := rfl
  have e2 : Nat.add u₁ v₁ = u₁ + v₁ := rfl
  have b0 : Nat.add (Nat.add 1048576 a₀) (Nat.add u₀ v₀) ≤ Nat.add (Nat.add 1048576 a₁) (Nat.add u₁ v₁) := by
    change 1048576 + a₀ + (u₀ + v₀) ≤ 1048576 + a₁ + (u₁ + v₁); omega
  have b1 : Nat.add (Nat.add 1048576 a₁) (Nat.add u₁ v₁) ≤ 6291456 := by change 1048576 + a₁ + (u₁ + v₁) ≤ 6291456; omega
  have b2 : Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) (Nat.add u₀ v₀) ≤ 6291456 := by change 2097152 + 2 * a₀ + (u₀ + v₀) ≤ 6291456; omega
  have b3 : Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) (Nat.add u₁ v₁) ≤ 6291456 := by change 2097152 + 2 * a₀ + (u₁ + v₁) ≤ 6291456; omega
  have b4 : Nat.add (Nat.add 2097152 (Nat.mul 2 a₁)) (Nat.add u₁ v₁) ≤ 6291456 := by change 2097152 + 2 * a₁ + (u₁ + v₁) ≤ 6291456; omega
  have b5 : Nat.add u₁ v₁ ≤ 3145728 := by change u₁ + v₁ ≤ 3145728; omega
  have b6 : Nat.add (Nat.add 1048576 a₀) u₁ ≤ 6291456 := by change 1048576 + a₀ + u₁ ≤ 6291456; omega
  have b7 : Nat.add (Nat.add 1048576 a₀) v₁ ≤ 6291456 := by change 1048576 + a₀ + v₁ ≤ 6291456; omega
  have hC0 : Up (cU (Nat.add 1048576 a₀)) (Real.cos (π / 6 + ang a₀)) := by
    have h1 : Nat.add 1048576 a₀ ≤ 3145728 := by change 1048576 + a₀ ≤ 3145728; omega
    have h2 : π / 6 + ang a₀ = ang (Nat.add 1048576 a₀) := by
      have := ang_plus 1048576 a₀
      rw [ang_30] at this
      exact this.symm
    have := cU_up (x := Nat.add 1048576 a₀) (h1.trans (by norm_num))
    rw [max_eq_right (cos_nn h1)] at this
    rwa [h2]
  have hsu := sU_up (x := u₁) (by omega)
  have hsv := sU_up (x := v₁) (by omega)
  have hss := sU_up (x := Nat.add u₁ v₁) (b5.trans (by norm_num))
  have hc1 := ovN_up (sU_up b6) hsL hsL1
  have hc2 := ovN_up (sU_up b7) hsL hsL1
  rw [← circR_mul] at hc1 hc2
  have hR2 := hR.mul hR
  have hR3 := hR2.mul hR
  have hH1 := (hR2.nat 2).mul hsu
  have hH2 := (hR2.nat 2).mul hsv
  have hk1 := ((hR3.nat 8).mul hC0).mul hsu
  have hk2 := ((hR3.nat 8).mul hC0).mul hsv
  have hmin : min (ang (Nat.add u₁ v₁)) (π / 2) = ang (Nat.add u₁ v₁) := min_eq_left (by rw [← ang_90]; exact ang_le _ _ b5)
  set s0 : ℕ := Nat.add u₀ v₀
  set s1 : ℕ := Nat.add u₁ v₁
  set R : ℝ := circR (π / 6 + ang a₀)
  set C0 : ℝ := Real.cos (π / 6 + ang a₀)
  set x : ℕ := Nat.add (Nat.add 1048576 a₁) s1
  set f0 : ℕ := Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s0
  set f1 : ℕ := Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s1
  have hc3 : Up (ifN (andB (Nat.ble f0 3145728) (Nat.ble 3145728 f1)) (RN a₀) (ovN (saN a₀) (maxN (sU f0) (sU f1))))
      (R * (if ang f0 ≤ π / 2 ∧ π / 2 ≤ ang f1 then 1 else max (Real.sin (ang f0)) (Real.sin (ang f1)))) := by
    have hi : (ang f0 ≤ π / 2 ∧ π / 2 ≤ ang f1) ↔ andB (Nat.ble f0 3145728) (Nat.ble 3145728 f1) = true := by
      rw [andB_iff, ble_iff, ble_iff, ← ang_90, ang_le_iff, ang_le_iff]
    by_cases hb : andB (Nat.ble f0 3145728) (Nat.ble 3145728 f1) = true
    · rw [ifN_true hb, if_pos (hi.2 hb), mul_one]
      exact hR
    · rw [ifN_false hb, if_neg fun h => hb (hi.1 h)]
      have := ovN_up ((sU_up b2).max (sU_up b3)) hsL hsL1
      rwa [← circR_mul] at this
  have hP : Up (Nat.add (ifN (Nat.ble x 3145728) (sU x) DD) (mulN (mulN (Nat.mul 2 (mulN (RN a₀) (RN a₀))) (cU (Nat.add 1048576 a₀))) (sU s1)))
      ((if ang x ≤ π / 2 then Real.sin (ang x) else 1) + 2 * R ^ 2 * C0 * Real.sin (ang s1)) := by
    have h1 : Up (ifN (Nat.ble x 3145728) (sU x) DD) (if ang x ≤ π / 2 then Real.sin (ang x) else 1) := by
      have hi : ang x ≤ π / 2 ↔ Nat.ble x 3145728 = true := by rw [ble_iff, ← ang_90, ang_le_iff]
      by_cases hb : Nat.ble x 3145728 = true
      · rw [ifN_true hb, if_pos (hi.2 hb)]
        exact sU_up b1
      · rw [ifN_false hb, if_neg fun h => hb (hi.1 h)]
        exact up_one
    have h2 := h1.add (((hR2.nat 2).mul hC0).mul hss)
    have e : ((2 : ℕ) : ℝ) * (R * R) * C0 * Real.sin (ang s1) = 2 * R ^ 2 * C0 * Real.sin (ang s1) := by push_cast; ring
    rw [e] at h2
    exact h2
  have hq := ((hR3.nat 4).mul (up_one.add (hC0.mul hC0))).mul hss
  have eq1 : ((4 : ℕ) : ℝ) * (R * R * R) * (1 + C0 * C0) * Real.sin (ang s1) = 4 * R ^ 3 * (1 + C0 ^ 2) * Real.sin (ang s1) := by push_cast; ring
  rw [eq1] at hq
  set y0 : ℕ := Nat.add (Nat.add 1048576 a₀) s0
  set qn : ℕ := mulN (mulN (Nat.mul 4 (mulN (mulN (RN a₀) (RN a₀)) (RN a₀))) (Nat.add DD (mulN (cU (Nat.add 1048576 a₀)) (cU (Nat.add 1048576 a₀))))) (sU s1)
  set qr : ℝ := 4 * R ^ 3 * (1 + C0 ^ 2) * Real.sin (ang s1)
  have hQ : Up (maxN (cU y0) (ifN (Nat.ble x 3145728) (Nat.sub qn (loN (Cs.c (csU x)))) (Nat.add qn (cM x)))) (max (Real.cos (ang y0)) (qr - Real.cos (ang x))) := by
    have h1 := cU_up (x := y0) (b0.trans b1)
    by_cases hb : Nat.ble x 3145728 = true
    · have hx : x ≤ 3145728 := ble_iff.1 hb
      rw [ifN_true hb]
      refine (h1.max (hq.sub (lw_loN (csU_c hx) (cos_nn hx)))).le ?_ (max_le_max (le_max_right _ _) (le_max_right _ _))
      exact le_max_of_le_left (cos_nn (b0.trans hx))
    · have hx : 3145728 ≤ x := le_of_not_ge fun h' => hb (ble_iff.2 h')
      rw [ifN_false hb]
      have hcx := cos_np hx b1
      refine (h1.max (hq.add (cM_up b1))).le ?_ (max_le_max (le_max_right _ _) ?_)
      · exact le_max_of_le_right (by linarith [hq.1])
      · linarith [le_max_right 0 (-Real.cos (ang x))]
  have hL := lC_up hK hc3 hP hQ
  have hS1 := sC_up hK hc1 hH1 hk1 hc2 hH2 hk2 g1
  have hS2 := sC_up hK hc2 hH2 hk2 hc1 hH1 hk1 g2
  have hT := (((hk1.mul hc2).add ((hH1.mul hH2).nat 2)).add (hc1.mul hk2)).nat 2
  have hU := (((hH1.mul hc2).add (hc1.mul hH2)).nat 8).mul (cM_up b4)
  have key := ((hL.add hS1).add hS2).add (hT.add hU)
  have r1 : ∀ z : ℝ, ((2 : ℕ) : ℝ) * (R * R) * z = 2 * R ^ 2 * z := fun z => by push_cast; ring
  have r2 : ∀ z : ℝ, ((8 : ℕ) : ℝ) * (R * R * R) * C0 * z = 8 * R ^ 3 * C0 * z := fun z => by push_cast; ring
  rw [r1, r1, r2, r2] at key
  have fin : boundA C (π / 6 + ang a₀) (π / 6 + ang a₁) (ang u₁) (ang v₁) (ang u₀ + ang v₀) (ang u₁ + ang v₁) =
      longCost C (R * (if ang f0 ≤ π / 2 ∧ π / 2 ≤ ang f1 then 1 else max (Real.sin (ang f0)) (Real.sin (ang f1))))
          ((if ang x ≤ π / 2 then Real.sin (ang x) else 1) + 2 * R ^ 2 * C0 * Real.sin (ang s1)) (max (Real.cos (ang y0)) (qr - Real.cos (ang x))) +
        sideCost C (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁))) (2 * R ^ 2 * Real.sin (ang u₁)) (8 * R ^ 3 * C0 * Real.sin (ang u₁))
          (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) (2 * R ^ 2 * Real.sin (ang v₁)) (8 * R ^ 3 * C0 * Real.sin (ang v₁)) +
        sideCost C (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) (2 * R ^ 2 * Real.sin (ang v₁)) (8 * R ^ 3 * C0 * Real.sin (ang v₁))
          (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁))) (2 * R ^ 2 * Real.sin (ang u₁)) (8 * R ^ 3 * C0 * Real.sin (ang u₁)) +
        (((2 : ℕ) : ℝ) * (8 * R ^ 3 * C0 * Real.sin (ang u₁) * (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) +
            ((2 : ℕ) : ℝ) * (2 * R ^ 2 * Real.sin (ang u₁) * (2 * R ^ 2 * Real.sin (ang v₁))) +
              R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁)) * (8 * R ^ 3 * C0 * Real.sin (ang v₁))) +
          ((8 : ℕ) : ℝ) * (2 * R ^ 2 * Real.sin (ang u₁) * (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) +
              R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁)) * (2 * R ^ 2 * Real.sin (ang v₁))) *
            max 0 (-Real.cos (ang (Nat.add (Nat.add 2097152 (Nat.mul 2 a₁)) s1)))) := by
    unfold boundA
    simp only
    rw [q3, q4, hmin, q1, q2, q5, q6, q6, q7, q8]
    push_cast
    ring
  rw [fin]
  refine key.cast ?_
  unfold bA bA1 bA2
  simp only [letN_eq]
  exact nat_perm _ _ _ _
theorem p2_ge : π ^ 2 * 2 ^ 100 ≤ 12511209943056100012309160619613 := by
  have h : π ^ 2 ≤ 3.14159265358979323847 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  calc π ^ 2 * 2 ^ 100 ≤ 3.14159265358979323847 ^ 2 * 2 ^ 100 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by norm_num
theorem sqN_ok {x M : ℕ} {r : ℝ} (h : Up M r) : ang x ^ 2 / 8 * r ≤ ((sqN x M : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := succ_div (Nat.mul (Nat.mul (Nat.mul x x) 12511209943056100012309160619613) M) (Nat.mul 288 (Nat.pow 2 180)) (by decide)
  have e1 : ((Nat.mul (Nat.mul (Nat.mul x x) 12511209943056100012309160619613) M : ℕ) : ℝ) = (x : ℝ) * x * 12511209943056100012309160619613 * M := by
    have : Nat.mul (Nat.mul (Nat.mul x x) 12511209943056100012309160619613) M = x * x * 12511209943056100012309160619613 * M := rfl
    rw [this]; push_cast; rfl
  have e2 : ((Nat.mul 288 (Nat.pow 2 180) : ℕ) : ℝ) = 288 * 2 ^ 180 := by
    have : Nat.mul 288 (Nat.pow 2 180) = 288 * 2 ^ 180 := rfl
    rw [this]; norm_num
  rw [e1, e2] at h1
  have h2 : r * 2 ^ 100 ≤ M := h.2
  have h3 := p2_ge
  have hr := h.1
  have h4 : π ^ 2 * 2 ^ 100 * (r * 2 ^ 100) ≤ 12511209943056100012309160619613 * M := mul_le_mul h3 h2 (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by positivity)]
  calc ang x ^ 2 / 8 * r * 2 ^ 60 * (288 * 2 ^ 180) = (x : ℝ) * x * (π ^ 2 * 2 ^ 100 * (r * 2 ^ 100)) := by unfold ang; ring
    _ ≤ (x : ℝ) * x * (12511209943056100012309160619613 * M) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring
theorem faceN_up (hK : K.Is C) {a₀ a₁ : ℕ} (h0 : a₀ ≤ 1048576) (h1 : a₁ ≤ 1048576) (g0 : a₀ = 0 ∨ 1 ≤ cosq (RN a₀)) (g1 : 1 ≤ cosq (RN a₁)) (u₀ u₁ v₀ v₁ : ℕ) :
    Up (faceN K a₀ a₁) (Box.faceB C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩) := (bB_up hK h0 g0).max (bB_up hK h1 (Or.inr g1))
def BstAll (p : ℕ → ℕ → ℕ → ℕ → Prop) : Bst → Prop
  | .nil => True
  | .node _ a u v m l r => p a u v m ∧ BstAll p l ∧ BstAll p r
theorem insB_all {p : ℕ → ℕ → ℕ → ℕ → Prop} {h a u v m : ℕ} (hp : p a u v m) : ∀ t : Bst, BstAll p t → BstAll p (insB h a u v m t)
  | .nil, _ => ⟨hp, trivial, trivial⟩
  | .node h' a' u' v' m' l r, ht => by
    have e : insB h a u v m (Bst.node h' a' u' v' m' l r) =
        @Bool.rec (fun _ => Bst) (Bst.node h' a' u' v' m' l (insB h a u v m r)) (Bst.node h' a' u' v' m' (insB h a u v m l) r) (Nat.ble h h') := rfl
    rw [e]
    cases Nat.ble h h'
    · exact ⟨ht.1, ht.2.1, insB_all hp r ht.2.2⟩
    · exact ⟨ht.1, insB_all hp l ht.2.1, ht.2.2⟩
theorem findB_ok {p : ℕ → ℕ → ℕ → ℕ → Prop} {h a u v m : ℕ} : ∀ t : Bst, BstAll p t → findB t h a u v m = true → ∃ m' : ℕ, m ≤ m' ∧ p a u v m'
  | .nil, _, hf => absurd (show false = true from hf) Bool.false_ne_true
  | .node h' a' u' v' m' l r, ht, hf => by
    have e : findB (.node h' a' u' v' m' l r) h a u v m =
        @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (findB r h a u v m) (findB l h a u v m) (Nat.ble h h'))
          (orB (andB (andB (Nat.beq a a') (Nat.beq u u')) (andB (Nat.beq v v') (Nat.ble m m'))) (findB l h a u v m)) (Nat.beq h h') := rfl
    rw [e] at hf
    cases h1 : Nat.beq h h'
    · rw [h1] at hf
      cases h2 : Nat.ble h h'
      · rw [h2] at hf
        exact findB_ok r ht.2.2 hf
      · rw [h2] at hf
        exact findB_ok l ht.2.1 hf
    · rw [h1] at hf
      have hf' : orB (andB (andB (Nat.beq a a') (Nat.beq u u')) (andB (Nat.beq v v') (Nat.ble m m'))) (findB l h a u v m) = true := hf
      rw [orB_iff, andB_iff, andB_iff, andB_iff] at hf'
      rcases hf' with ⟨⟨k1, k2⟩, k3, k4⟩ | hl
      · refine ⟨m', ble_iff.1 k4, ?_⟩
        rw [Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, Nat.eq_of_beq_eq_true k3]
        exact ht.1
      · exact findB_ok l ht.2.1 hl
theorem insShapes_all {p : ℕ → ℕ → ℕ → ℕ → Prop} {t : Bst} {a : ℕ} (ht : BstAll p t) :
    ∀ (l : List Shape) (ms : List ℕ), (∀ s ∈ List.zipWith (fun (s : Shape) (m : ℕ) => (⟨a, s.b1, s.b2, m⟩ : Sh)) l ms, p s.a s.u s.v s.m) → BstAll p (insShapes a l ms t)
  | [], _, _ => ht
  | _ :: _, [], _ => ht
  | s :: l, m :: ms, h => by
    rw [List.zipWith_cons_cons] at h
    have h1 := h _ List.mem_cons_self
    have h2 := insB_all (h := hashN a s.b1 s.b2) h1 _ (insShapes_all ht l ms fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    have e : insShapes a (s :: l) (m :: ms) t = letN (hashN a s.b1 s.b2) (fun h : ℕ => insB h a s.b1 s.b2 m (insShapes a l ms t)) := rfl
    rw [e, letN_eq]
    exact h2
def Certified (cl : ℕ → ℕ → ℕ → ℝ → Prop) (gl : List GM) : Prop := ∀ p ∈ gl, ∀ s ∈ shs p.g p.ms, cl s.a s.u s.v ((s.m : ℝ) / 2 ^ 60)
theorem insGroups_all {cl : ℕ → ℕ → ℕ → ℝ → Prop} : ∀ gl : List GM, Certified cl gl → BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) (insGroups gl)
  | [], _ => trivial
  | p :: gl, h => insShapes_all (insGroups_all gl fun q hq => h q (List.mem_cons_of_mem _ hq)) p.g.shapes p.ms (h p List.mem_cons_self)
def Mono (cl : ℕ → ℕ → ℕ → ℝ → Prop) : Prop := ∀ (a u v : ℕ) (m m' : ℝ), m' ≤ m → cl a u v m → cl a u v m'
section tree
variable {cl : ℕ → ℕ → ℕ → ℝ → Prop} {S : Bst} {w : ℕ}
theorem hasB_ok (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) {a u v m : ℕ} (h : hasB S a u v m = true) {x : ℝ} (hx : x ≤ (m : ℝ) / 2 ^ 60) : cl a u v x := by
  unfold hasB at h
  rw [letN_eq] at h
  obtain ⟨m', h1, h2⟩ := findB_ok S hS h
  have h3 : (m : ℝ) ≤ m' := by exact_mod_cast h1
  exact hcl a u v _ _ (hx.trans (div_le_div_of_nonneg_right h3 (by positivity))) h2
theorem withLoss_ok (hK : K.Is C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} {f : ℕ → ℕ → ℕ → Bool} (h : withLoss K a₀ a₁ u₀ u₁ v₀ v₁ f = true) :
    Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ∧ ∃ A U V : ℕ, f A U V = true ∧ Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (A : ℝ) / 2 ^ 60 ∧
      Box.lossU C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (U : ℝ) / 2 ^ 60 ∧ Box.lossV C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (V : ℝ) / 2 ^ 60 := by
  unfold withLoss at h
  simp only [letN_eq] at h
  rw [andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hin := insideB_ok h1
  unfold guardN at h2
  rw [andB_iff, andB_iff, andB_iff, orB_iff] at h2
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h2
  have hbox : Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    obtain ⟨ha, hu, hv, hs, hau, hav⟩ := hin
    refine ⟨ha, hu, hv, ?_, ?_, ?_⟩ <;> norm_num <;> assumption
  have hA := bA_up hK hin (ble_iff.1 k3) (ble_iff.1 k4)
  have hF := faceN_up hK (by have := hin.s; have := hin.a; omega) (by have := hin.s; omega) (k1.imp Nat.eq_of_beq_eq_true ble_iff.1) (ble_iff.1 k2) u₀ u₁ v₀ v₁
  exact ⟨hbox, _, _, _, h3, sqN_ok hA, sqN_ok hF, sqN_ok hF⟩
theorem leafB_ok (hK : K.Is C) (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : leafB K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Tree.OK cl C w .leaf ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
  obtain ⟨hin, A, U, V, hf, hA, hU, hV⟩ := withLoss_ok hK h
  simp only [letN_eq, andB_iff] at hf
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩ := hf
  have hsum : Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossU C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossV C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ ((Nat.add (Nat.add A U) V : ℕ) : ℝ) / 2 ^ 60 := by
    have e : ((Nat.add (Nat.add A U) V : ℕ) : ℝ) = A + U + V := by
      have : Nat.add (Nat.add A U) V = A + U + V := rfl
      rw [this]; push_cast; rfl
    rw [e, add_div, add_div]
    linarith
  refine ⟨hin, ?_⟩
  intro a ha u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hu hv
  rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact hasB_ok hcl hS (by assumption) hsum
theorem zeroB_ok (hK : K.Is C) (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : zeroB K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Tree.OK cl C w .zero ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
  unfold zeroB at h
  rw [andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨z1, z2, z3⟩, h⟩ := h
  obtain ⟨hin, A, U, V, hf, hA, hU, hV⟩ := withLoss_ok hK h
  simp only [andB_iff] at hf
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6, c7⟩ := hf
  have m4 : ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → 4 * x ≤ ((Nat.mul 4 n : ℕ) : ℝ) / 2 ^ 60 := by
    intro n x hx
    have e : ((Nat.mul 4 n : ℕ) : ℝ) = 4 * n := by
      have : Nat.mul 4 n = 4 * n := rfl
      rw [this]; push_cast; rfl
    rw [e, mul_div_assoc]
    linarith
  have pl : ∀ (n k : ℕ) (x y : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → y ≤ (k : ℝ) / 2 ^ 60 → x + y ≤ ((Nat.add n k : ℕ) : ℝ) / 2 ^ 60 := by
    intro n k x y hx hy
    have e : ((Nat.add n k : ℕ) : ℝ) = n + k := Nat.cast_add n k
    rw [e, add_div]
    linarith
  refine ⟨hin, Nat.eq_of_beq_eq_true z1, Nat.eq_of_beq_eq_true z2, Nat.eq_of_beq_eq_true z3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasB_ok hcl hS c1 (m4 _ _ hA)
  · exact hasB_ok hcl hS c2 (m4 _ _ hU)
  · exact hasB_ok hcl hS c3 (m4 _ _ hV)
  · exact hasB_ok hcl hS c4 (m4 _ _ (pl _ _ _ _ hA hU))
  · exact hasB_ok hcl hS c5 (m4 _ _ (pl _ _ _ _ hA hV))
  · exact hasB_ok hcl hS c6 (m4 _ _ (pl _ _ _ _ hU hV))
  · exact hasB_ok hcl hS c7 (m4 _ _ (pl _ _ _ _ (pl _ _ _ _ hA hU) hV))
theorem treeB_ok (hK : K.Is C) (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) :
    ∀ (T : CT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), treeB K w S T a₀ a₁ u₀ u₁ v₀ v₁ = true → ∃ T' : Tree, T'.OK cl C w ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩
  | .o, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : outB a₀ u₀ v₀ v₁ = true := h
    unfold outB at h'
    rw [orB_iff, andB_iff, andB_iff] at h'
    refine ⟨.out, ?_⟩
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨ble_iff.1 h1, ble_iff.1 h2⟩
    · refine Or.inr ⟨ble_iff.1 h1, ?_⟩
      have h3 : 3145728 ≤ 3 * a₀ + u₀ + 2 * v₀ := ble_iff.1 h2
      norm_num
      exact h3
  | .t, a₀, _, _, _, _, _, h => ⟨.tip, by
      have h1 : 1048576 ≤ a₀ + w := ble_iff.1 h
      change 2 ^ 20 ≤ a₀ + w
      norm_num
      exact h1⟩
  | .l, _, _, _, _, _, _, h => ⟨.leaf, leafB_ok hK hcl hS h⟩
  | .z, _, _, _, _, _, _, h => ⟨.zero, zeroB_ok hK hcl hS h⟩
  | .a l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : letN (Nat.div (Nat.add a₀ a₁) 2) (fun x : ℕ => andB (treeB K w S l a₀ x u₀ u₁ v₀ v₁) (treeB K w S r x a₁ u₀ u₁ v₀ v₁)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutA _ L R, hL, hR⟩
  | .u l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : letN (Nat.div (Nat.add u₀ u₁) 2) (fun x : ℕ => andB (treeB K w S l a₀ a₁ u₀ x v₀ v₁) (treeB K w S r a₀ a₁ x u₁ v₀ v₁)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutU _ L R, hL, hR⟩
  | .v l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : letN (Nat.div (Nat.add v₀ v₁) 2) (fun x : ℕ => andB (treeB K w S l a₀ a₁ u₀ u₁ v₀ x) (treeB K w S r a₀ a₁ u₀ u₁ x v₁)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutV _ L R, hL, hR⟩
  | .xa x l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutA x L R, hL, hR⟩
  | .xu x l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutU x L R, hL, hR⟩
  | .xv x l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutV x L R, hL, hR⟩
end tree
theorem slabOK_sound {cl : ℕ → ℕ → ℕ → ℝ → Prop} (hK : K.Is C) (hcl : Mono cl) {w : ℕ} {gl : List GM} {T : CT} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (hg : Certified cl gl)
    (h : slabOK K w gl T a₀ a₁ u₀ u₁ v₀ v₁ = true) : ∃ T' : Tree, T'.OK cl C w ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ :=
  treeB_ok hK hcl (insGroups_all gl hg) T _ _ _ _ _ _ h
theorem tipN_ok (hK : K.Is C) {w : ℕ} (hg : 1 ≤ cosq (RN (Nat.sub 1048576 w))) : tipNeed C w ≤ ((tipN K w : ℕ) : ℝ) / 2 ^ 60 := by
  have hB := bB_up hK (a := Nat.sub 1048576 w) (Nat.sub_le _ _) (Or.inr hg)
  have hT : Up (cmN K.tip 1000000 DD) (boundTip C) := by
    have := up_one.cm (c := K.tip) (d := 1000000) (q := boundTip C) (by norm_num) (by rw [hK.tip]; norm_num)
    rwa [mul_one] at this
  have hM := (hT.nat 18).add hB
  set M : ℕ := Nat.add (Nat.mul 18 (cmN K.tip 1000000 DD)) (bB K (Nat.sub 1048576 w))
  have e0 : (2 : ℕ) ^ 20 - w = Nat.sub 1048576 w := by norm_num
  have h1 := succ_div (Nat.mul (Nat.mul (Nat.mul w w) 12511209943056100012309160619613) M) (Nat.mul 144 (Nat.pow 2 180)) (by decide)
  have e1 : ((Nat.mul (Nat.mul (Nat.mul w w) 12511209943056100012309160619613) M : ℕ) : ℝ) = (w : ℝ) * w * 12511209943056100012309160619613 * M := by
    have : Nat.mul (Nat.mul (Nat.mul w w) 12511209943056100012309160619613) M = w * w * 12511209943056100012309160619613 * M := rfl
    rw [this]; push_cast; rfl
  have e2 : ((Nat.mul 144 (Nat.pow 2 180) : ℕ) : ℝ) = 144 * 2 ^ 180 := by
    have : Nat.mul 144 (Nat.pow 2 180) = 144 * 2 ^ 180 := rfl
    rw [this]; norm_num
  rw [e1, e2] at h1
  unfold tipNeed
  rw [e0]
  set b : ℝ := boundB C (circR (π / 6 + ang (Nat.sub 1048576 w)))
  have h2 : (((18 : ℕ) : ℝ) * boundTip C + b) * 2 ^ 100 ≤ M := hM.2
  have hr : 0 ≤ ((18 : ℕ) : ℝ) * boundTip C + b := hM.1
  have h4 : π ^ 2 * 2 ^ 100 * ((((18 : ℕ) : ℝ) * boundTip C + b) * 2 ^ 100) ≤ 12511209943056100012309160619613 * M := mul_le_mul p2_ge h2 (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by positivity)]
  calc (3 * ang w) ^ 2 * (boundTip C / 2 + b / 36) * 2 ^ 60 * (144 * 2 ^ 180) = (w : ℝ) * w * (π ^ 2 * 2 ^ 100 * ((((18 : ℕ) : ℝ) * boundTip C + b) * 2 ^ 100)) := by
        unfold ang; push_cast; ring
    _ ≤ (w : ℝ) * w * (12511209943056100012309160619613 * M) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring
theorem tipOK_sound {cl : ℕ → ℕ → ℕ → ℝ → Prop} (hK : K.Is C) (hcl : Mono cl) {w : ℕ} {gl : List GM} (hg : Certified cl gl) (h : tipOK K w gl = true) : TipOK cl C w := by
  unfold tipOK at h
  simp only [letN_eq] at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  have hS := insGroups_all gl hg
  have hn := tipN_ok (C := C) hK (ble_iff.1 h3)
  have e0 : (2 : ℕ) ^ 20 - w = Nat.sub 1048576 w := by norm_num
  unfold TipOK
  rw [e0]
  exact ⟨ble_iff.1 h1, (ble_iff.1 h2).trans (by norm_num), hasB_ok hcl hS h4 hn, hasB_ok hcl hS h5 hn, hasB_ok hcl hS h6 hn⟩
def slabBox (i : ℕ) : Box := ⟨i * 32768, (i + 1) * 32768, 0, 1572864, 0, 1572864⟩
theorem slabs_join {cl : ℕ → ℕ → ℕ → ℝ → Prop} {w : ℕ} (h : ∀ i < 32, ∃ T : Tree, T.OK cl C w (slabBox i)) : ∃ T : Tree, T.OK cl C w root := by
  have key : ∀ j < 32, ∃ T : Tree, T.OK cl C w ⟨(31 - j) * 32768, 1048576, 0, 1572864, 0, 1572864⟩ := by
    intro j
    induction j with
    | zero => intro _; exact h 31 (by norm_num)
    | succ j ih =>
      intro hj
      obtain ⟨T1, h1⟩ := ih (by omega)
      obtain ⟨T0, h0⟩ := h (31 - (j + 1)) (by omega)
      refine ⟨.cutA ((31 - j) * 32768) T0 T1, ?_, h1⟩
      have e : 31 - (j + 1) + 1 = 31 - j := by omega
      unfold slabBox at h0
      rw [e] at h0
      exact h0
  exact key 31 (by norm_num)
theorem gridMargin_mono (ws : List WaveCoef) (C : StepConst) : Mono (GridMargin ws C) := by
  rintro a u v m m' hm ⟨n, c, hn, hg, hc⟩
  exact ⟨n, c, hn, hg, hc.trans (neg_le_neg hm)⟩
def Held (ws : List WaveCoef) (C : StepConst) (gl : List GM) : Prop := ∀ p ∈ gl, ∀ s ∈ shs p.g p.ms, s.Holds ws C
theorem held_nil (ws : List WaveCoef) (C : StepConst) : Held ws C [] := fun p hp => absurd hp List.not_mem_nil
theorem held_cons {ws : List WaveCoef} {C : StepConst} {g : Group} {ms : List ℕ} {gl : List GM} (h : ∀ s ∈ shs g ms, s.Holds ws C) (hl : Held ws C gl) : Held ws C (⟨g, ms⟩ :: gl) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hl p hp
theorem held_app {ws : List WaveCoef} {C : StepConst} : ∀ {k l : List GM}, Held ws C k → Held ws C l → Held ws C (appL k l)
  | [], _, _, h => h
  | p :: _, _, h1, h2 => held_cons (h1 p List.mem_cons_self) (held_app (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) h2)
theorem certificate_of_slabs {ws : List WaveCoef} {w : ℕ} (h : ∀ i < 32, ∃ T : Tree, T.OK (GridMargin ws C) C w (slabBox i)) (ht : TipOK (GridMargin ws C) C w) :
    Certificate ws C := by
  obtain ⟨T, hT⟩ := slabs_join h
  exact ⟨w, T, ht, hT⟩
theorem slab_ok {ws : List WaveCoef} (hK : K.Is C) {w i : ℕ} {gl : List GM} {T : CT} (hg : Held ws C gl) (h : slabOK K w gl T (i * 32768) ((i + 1) * 32768) 0 1572864 0 1572864 = true) :
    ∃ T' : Tree, T'.OK (GridMargin ws C) C w (slabBox i) := slabOK_sound hK (gridMargin_mono ws C) hg h
theorem tip_ok {ws : List WaveCoef} (hK : K.Is C) {w : ℕ} {gl : List GM} (hg : Held ws C gl) (h : tipOK K w gl = true) : TipOK (GridMargin ws C) C w :=
  tipOK_sound hK (gridMargin_mono ws C) hg h
end
end E99Hoop.PairCert
end

section -- E99Hoop.Slim.S04.Tab15
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04
noncomputable section
def constR15 : StepConst where
  a20 := 11.55
  a10 := 0.877
  a11 := 4.893
  a02 := 6.666
  a01 := 1.195
  c40 := 2558
  c31 := 897.4
  c22 := 409.8
  c21 := 64.13
  c13 := 239.1
  c12 := 32.30
  c11 := 4.947
  c04 := 332.7
  c03 := 44.33
  c02 := 6.737
  c01 := 1.205
def constA15 : StepConst where
  a20 := 9.524
  a10 := 0.783
  a11 := 5.048
  a02 := 7.727
  a01 := 1.291
  c40 := 2325
  c31 := 917.6
  c22 := 498.7
  c21 := 65.71
  c13 := 307.3
  c12 := 37.99
  c11 := 5.136
  c04 := 427.5
  c03 := 54.81
  c02 := 7.852
  c01 := 1.307
theorem good_R15 : Good constR15 := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constR15]
theorem good_A15 : Good constA15 := by
  constructor <;> norm_num [StepConst.l0, StepConst.g2, StepConst.g4, StepConst.s0, StepConst.d4, constA15]
def lR15 : LConst := ⟨19411, 4144, 58394, 22004024, 19250, 4893, 6666, 1195, 36656600⟩
def lA15 : LConst := ⟨18542, 4148, 57276, 23800230, 16892, 5048, 7727, 1291, 37346920⟩
theorem lR15_is : lR15.Is constR15 := by
  constructor <;> norm_num [lR15, constR15, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]
theorem lA15_is : lA15.Is constA15 := by
  constructor <;> norm_num [lA15, constA15, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]
def kR15 : KConst := ⟨2558000, 897400, 409800, 64130, 239100, 32300, 4947, 332700, 44330, 6737, 1205⟩
def kA15 : KConst := ⟨2325000, 917600, 498700, 65710, 307300, 37990, 5136, 427500, 54810, 7852, 1307⟩
theorem kR15_is : kR15.Is constR15 := by constructor <;> norm_num [kR15, constR15]
theorem kA15_is : kA15.Is constA15 := by constructor <;> norm_num [kA15, constA15]
theorem claimSymm_A15 : ClaimSymm (tablePhi (W15b198.tableA.map IntWave.toCoef)) := by
  refine claimSymm_of_mirror (Φ := W15b198.phiA) (tablePhi_odd _) mirX 0 (fun O R θ => ?_) W15b198.phiA_mirror
  rw [mirX_add, mirX_smul]
  congr 2
  apply ext2 <;> simp
theorem claimSymm_R15 : ClaimSymm (tablePhi (W15b198.tableR.map IntWave.toCoef)) := by
  refine claimSymm_of_mirror (Φ := W15b198.phiR) (tablePhi_odd _) (fun v => -mirX v) π (fun O R θ => ?_) W15b198.phiR_mirror
  change -mirX (O + R • e θ) = -mirX O + R • e (π - θ)
  rw [mirX_add, mirX_smul, neg_add, ← smul_neg]
  congr 2
  apply ext2 <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]
theorem deg_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 := by
  have h : ∀ r ∈ W15b198.tableR, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr
theorem deg_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 := by
  have h : ∀ r ∈ W15b198.tableA, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr
theorem deg4_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 :=
  fun w hw => ⟨(deg_R15 w hw).1.trans (by norm_num), (deg_R15 w hw).2.trans (by norm_num)⟩
theorem deg4_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 :=
  fun w hw => ⟨(deg_A15 w hw).1.trans (by norm_num), (deg_A15 w hw).2.trans (by norm_num)⟩
theorem Num_.norm_k_ge (w : WaveCoef) (h : 1 ≤ w.p * w.p - w.p * w.q + w.q * w.q) : 2 / √3 ≤ ‖w.k‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : w.k 0 = w.p := rfl
  have e2 : w.k 1 = (2 * w.q - w.p) / √3 := rfl
  have h1 : (1 : ℝ) ≤ (w.p : ℝ) * w.p - w.p * w.q + w.q * w.q := by exact_mod_cast h
  have h2 : ‖w.k‖ ^ 2 = 4 * ((w.p : ℝ) * w.p - w.p * w.q + w.q * w.q) / 3 := by
    rw [norm_sq_eq, e1, e2, div_pow, h3]
    ring
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (two_ne_zero : (2 : ℕ) ≠ 0)).1 ?_
  rw [h2, div_pow, h3]
  linarith
theorem norm_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, 2 / √3 ≤ ‖w.k‖ := by
  have h : ∀ r ∈ W15b198.tableR, 1 ≤ r.p * r.p - r.p * r.q + r.q * r.q := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact Num_.norm_k_ge _ (h r hr)
theorem norm_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, 2 / √3 ≤ ‖w.k‖ := by
  have h : ∀ r ∈ W15b198.tableA, 1 ≤ r.p * r.p - r.p * r.q + r.q * r.q := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact Num_.norm_k_ge _ (h r hr)
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Sound.BoundsWave
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds
noncomputable section
variable {w : WaveCoef} {t : ℝ}
structure SinAp (w : WaveCoef) (t : ℝ) (S : SJ) : Prop where
  h0 : Ap (Sd w 0 t) S.s0 (2 ^ 20) 1
  h1 : Ap (Sd w 1 t) S.s1 (2 ^ 24) 13
  h2 : Ap (Sd w 2 t) S.s2 (2 ^ 28) 182
  h3 : Ap (Sd w 3 t) S.s3 (2 ^ 32) 2717
  h4 : Ap (Sd w 4 t) S.s4 (2 ^ 36) 42939
theorem sinJ_ap {f a c s : ℤ} (hf : Ap (ph w t) f 105304 13) (ha : Ap (ph1 w t) a 105304 13) (hc : Ap (cosP w t) c (2 ^ 20) 1)
    (hs : Ap (sinP w t) s (2 ^ 20) 1) : SinAp w t (sinJ f a c s) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := sinP_forms w t
  have a2 := (ha.mul ha).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have f2 := (hf.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have af := (ha.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have k1 := (ha.mul hc).weaken' (2 ^ 24) 13 (by norm_num) (by norm_num)
  have k2 := (((a2.mul hs).add (hf.mul hc)).neg).weaken' (2 ^ 28) 182 (by norm_num) (by norm_num)
  have k3 := (((af.mul hs).imul 3 3 (by norm_num)).sub (((a2.mul ha).add ha).mul hc)).weaken' (2 ^ 32) 2717 (by norm_num) (by norm_num)
  have k4 := (((((a2.mul a2).add (a2.imul 4 4 (by norm_num))).sub (f2.imul 3 3 (by norm_num))).mul hs).add
    ((((a2.mul hf).imul 6 6 (by norm_num)).add hf).mul hc)).weaken' (2 ^ 36) 42939 (by norm_num) (by norm_num)
  refine ⟨hs.congr e0.symm, k1.congr e1.symm, k2.congr e2.symm, k3.congr ?_, k4.congr ?_⟩
  · rw [e3]; push_cast; ring
  · rw [e4]; push_cast; ring
structure PolAp (w : WaveCoef) (t : ℝ) (P : SJ) : Prop where
  h0 : Ap (Pd w 0 t) P.s0 (2 ^ 31) 20
  h1 : Ap (Pd w 1 t) P.s1 (2 ^ 42) 196
  h2 : Ap (Pd w 2 t) P.s2 (31601 * 2 ^ 38) 3050
  h3 : Ap (Pd w 3 t) P.s3 (113800001 * 2 ^ 38) 58640
  h4 : Ap (Pd w 4 t) P.s4 (546280000010 * 2 ^ 38) 1332300
structure PolSize (w : WaveCoef) (t : ℝ) : Prop where
  h0 : |Pd w 0 t| ≤ ((20 : ℕ) : ℝ)
  h1 : |Pd w 1 t| ≤ ((196 : ℕ) : ℝ)
  h2 : |Pd w 2 t| ≤ ((3050 : ℕ) : ℝ)
  h3 : |Pd w 3 t| ≤ ((58640 : ℕ) : ℝ)
  h4 : |Pd w 4 t| ≤ ((1332300 : ℕ) : ℝ)
theorem polJ_ap {c s : ℤ} {S : SJ} (hS : SinAp w t S) (hP : PolSize w t) (hc : Ap (Real.cos (3 * t)) c 2118 1) (hs : Ap (Real.sin (3 * t)) s 2118 1)
    (hs0 : 3022314549036572936766 ≤ s.natAbs) : PolAp w t (polJ c s S) := by
  obtain ⟨q0, q1, q2, q3, q4⟩ := polP_forms w t _ _ rfl rfl _ _ _ _ _ rfl rfl rfl rfl rfl
  have C0 := hc.mul hS.h0
  have C1 := hc.mul hS.h1
  have C2 := hc.mul hS.h2
  have C3 := hc.mul hS.h3
  have C4 := hc.mul hS.h4
  have D0 := hs.mul hS.h0
  have D1 := hs.mul hS.h1
  have D2 := hs.mul hS.h2
  have D3 := hs.mul hS.h3
  have N0 := (C0.imul 3 3 (by norm_num)).weaken' (2 ^ 22) 3 (by norm_num) (by norm_num)
  have P0 := (N0.div hs (q0.trans (by push_cast; ring)) hs0 20 hP.h0).weaken' (2 ^ 31) 20 (by norm_num) le_rfl
  have G0 := hc.mul P0
  have N1 := (((C1.sub (D0.imul 3 3 (by norm_num))).imul 3 3 (by norm_num)).sub (G0.imul 3 3 (by norm_num))).weaken' (2 ^ 33) 108
    (by norm_num) (by norm_num)
  have P1 := (N1.div hs (q1.trans (by push_cast; ring)) hs0 196 hP.h1).weaken' (13 * 2 ^ 38) 196 (by norm_num) le_rfl
  have G1 := hc.mul P1
  have N2 := ((((C2.sub (D1.imul 6 6 (by norm_num))).sub (C0.imul 9 9 (by norm_num))).imul 3 3 (by norm_num)).sub
    ((G1.imul 6 6 (by norm_num)).sub (N0.imul 9 9 (by norm_num)))).weaken' (79 * 2 ^ 38) 2010 (by norm_num) (by norm_num)
  have P2 := (N2.div hs (q2.trans (by push_cast; ring)) hs0 3050 hP.h2).weaken' (31601 * 2 ^ 38) 3050 (by norm_num) le_rfl
  have N3 := (((((C3.sub (D2.imul 9 9 (by norm_num))).sub (C1.imul 27 27 (by norm_num))).add (D0.imul 27 27 (by norm_num))).imul 3 3
    (by norm_num)).sub ((((hc.mul P2).imul 9 9 (by norm_num)).sub (N1.imul 27 27 (by norm_num))).sub (G0.imul 27 27 (by norm_num)))).weaken'
    (284500 * 2 ^ 38) 100000 (by norm_num) (by norm_num)
  have P3 := (N3.div hs (q3.trans (by push_cast; ring)) hs0 58640 hP.h3).weaken' (113800001 * 2 ^ 38) 58640 (by norm_num) le_rfl
  have N4 := ((((((C4.sub (D3.imul 12 12 (by norm_num))).sub (C2.imul 54 54 (by norm_num))).add (D1.imul 108 108 (by norm_num))).add
    (C0.imul 81 81 (by norm_num))).imul 3 3 (by norm_num)).sub ((((((hc.mul P3).imul 12 12 (by norm_num)).sub
    (N2.imul 54 54 (by norm_num))).sub (G1.imul 108 108 (by norm_num))).add (N0.imul 81 81 (by norm_num))))).weaken'
    (1365700000 * 2 ^ 38) 1500000 (by norm_num) (by norm_num)
  have P4 := (N4.div hs (q4.trans (by push_cast; ring)) hs0 1332300 hP.h4).weaken' (546280000010 * 2 ^ 38) 1332300 (by norm_num) le_rfl
  exact ⟨P0, P1.weaken' _ _ (by norm_num) le_rfl, P2, P3, P4⟩
theorem XY_ap {n : ℝ} {z : CI} {a b : ℤ} (hz : CS (n * t) z 84798) (ha : |a| ≤ ((32768 : ℕ) : ℤ)) (hb : |b| ≤ ((32768 : ℕ) : ℤ)) :
    Ap (Xr n a b t) (a * z.re + b * z.im) (2 ^ 33) 65536 ∧ Ap (Yr n a b t) (b * z.re - a * z.im) (2 ^ 33) 65536 :=
  ⟨((hz.1.imul a 32768 ha).add (hz.2.imul b 32768 hb)).weaken' _ _ (by norm_num) (by norm_num),
    ((hz.1.imul b 32768 hb).sub (hz.2.imul a 32768 ha)).weaken' _ _ (by norm_num) (by norm_num)⟩
theorem partJ_ap {N : Node} (hN : NodeAp N t) {S P : SJ} (hS : SinAp w t S) (hP : PolAp w t P) {c a1 a2 a3 b1 b2 b3 : ℤ}
    (hc : |c| ≤ ((32768 : ℕ) : ℤ)) (h1 : |a1| ≤ ((32768 : ℕ) : ℤ)) (h2 : |a2| ≤ ((32768 : ℕ) : ℤ)) (h3 : |a3| ≤ ((32768 : ℕ) : ℤ))
    (k1 : |b1| ≤ ((32768 : ℕ) : ℤ)) (k2 : |b2| ≤ ((32768 : ℕ) : ℤ)) (k3 : |b3| ≤ ((32768 : ℕ) : ℤ)) :
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 0) (partJ N S P c a1 a2 a3 b1 b2 b3).s0 (2 ^ 61) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 1) (partJ N S P c a1 a2 a3 b1 b2 b3).s1 (2 ^ 61) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 2) (partJ N S P c a1 a2 a3 b1 b2 b3).s2 (511 * 2 ^ 60) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 3) (partJ N S P c a1 a2 a3 b1 b2 b3).s3 (2097151 * 2 ^ 60) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 4) (partJ N S P c a1 a2 a3 b1 b2 b3).s4 (8589934591 * 2 ^ 60) A) := by
  obtain ⟨X1, Y1⟩ := XY_ap (hN.z6.weaken 84798 (by norm_num)) h1 k1
  obtain ⟨X2, Y2⟩ := XY_ap (hN.z12.weaken 84798 (by norm_num)) h2 k2
  obtain ⟨X3, Y3⟩ := XY_ap hN.z18 h3 k3
  have T0 := ((X1.add X2).add X3).weaken' (2 ^ 35) 196608 (by norm_num) (by norm_num)
  have T1 := (((Y1.imul 6 6 (by norm_num)).add (Y2.imul 12 12 (by norm_num))).add (Y3.imul 18 18 (by norm_num))).weaken' (2 ^ 39) 2359296
    (by norm_num) (by norm_num)
  have T2 := ((((X1.imul 36 36 (by norm_num)).add (X2.imul 144 144 (by norm_num))).add (X3.imul 324 324 (by norm_num))).neg).weaken' (2 ^ 42)
    33030144 (by norm_num) (by norm_num)
  have T3 := ((((Y1.imul 216 216 (by norm_num)).add (Y2.imul 1728 1728 (by norm_num))).add (Y3.imul 5832 5832 (by norm_num))).neg).weaken'
    (2 ^ 46) 509607936 (by norm_num) (by norm_num)
  have T4 := (((X1.imul 1296 1296 (by norm_num)).add (X2.imul 20736 20736 (by norm_num))).add (X3.imul 104976 104976 (by norm_num))).weaken'
    (2 ^ 50) 8323596288 (by norm_num) (by norm_num)
  obtain ⟨S0, S1, S2, S3, S4⟩ := hS
  obtain ⟨P0, P1, P2, P3, P4⟩ := hP
  refine ⟨⟨_, Ap.congr (((P0.imul c 32768 hc).add (T0.mul S0)).weaken' (2 ^ 61) _ (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr ((((P1.imul c 32768 hc).add (T1.mul S0)).add (T0.mul S1)).weaken' (2 ^ 61) _ (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr (((((P2.imul c 32768 hc).add (T2.mul S0)).add ((T1.mul S1).imul 2 2 (by norm_num))).add (T0.mul S2)).weaken' (511 * 2 ^ 60) _
      (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr ((((((P3.imul c 32768 hc).add (T3.mul S0)).add ((T2.mul S1).imul 3 3 (by norm_num))).add ((T1.mul S2).imul 3 3 (by norm_num))).add
      (T0.mul S3)).weaken' (2097151 * 2 ^ 60) _ (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr (((((((P4.imul c 32768 hc).add (T4.mul S0)).add ((T3.mul S1).imul 4 4 (by norm_num))).add ((T2.mul S2).imul 6 6 (by norm_num))).add
      ((T1.mul S3).imul 4 4 (by norm_num))).add (T0.mul S4)).weaken' (8589934591 * 2 ^ 60) _ (by norm_num) le_rfl) ?_⟩⟩
  all_goals first
    | (simp only [Vr]; done)
    | (simp only [Vr]; push_cast; ring)
def RowOK (r : IntWave) : Prop :=
  r.α.length = 3 ∧ r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 ∧ r.p * r.p - r.p * r.q + r.q * r.q ≤ 12 ∧ |2 * r.q - r.p| ≤ 12 ∧
    |r.c.1| ≤ 32768 ∧ |r.c.2| ≤ 32768 ∧
    (∀ i ∈ [0, 1, 2], |(r.α.getD i (0, 0)).1| ≤ 32768 ∧ |(r.α.getD i (0, 0)).2| ≤ 32768 ∧ |(r.β.getD i (0, 0)).1| ≤ 32768 ∧
      |(r.β.getD i (0, 0)).2| ≤ 32768)
instance (r : IntWave) : Decidable (RowOK r) := by unfold RowOK; infer_instance
theorem norm_k_sq (w : WaveCoef) : ‖w.k‖ ^ 2 = 4 * ((w.p * w.p - w.p * w.q + w.q * w.q : ℤ) : ℝ) / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : w.k 0 = w.p := rfl
  have e2 : w.k 1 = (2 * w.q - w.p) / √3 := rfl
  rw [norm_sq_eq, e1, e2, div_pow, h3]
  push_cast
  ring
theorem RowOK.norm_k {r : IntWave} (h : RowOK r) : π * ‖r.toCoef.k‖ ≤ 13 := by
  have h1 := norm_k_sq r.toCoef
  have h2 : ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) ≤ 12 := by exact_mod_cast h.2.2.2.1
  have h3 : ‖r.toCoef.k‖ ≤ 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [h1]
    linarith
  have h4 := Real.pi_lt_d2
  have h5 := norm_nonneg r.toCoef.k
  nlinarith [Real.pi_pos]
theorem part_le {r : IntWave} (h3 : r.α.length = 3) (j : ℕ) (hj : j ≤ 4) {X Y : ℤ} {ρ A B δ : ℕ}
    (hX : Ap (Vr r.toCoef r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1
      (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1 (r.β.getD 2 (0, 0)).1 t j) X ρ A)
    (hY : Ap (Vr r.toCoef r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2
      (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2 (r.β.getD 2 (0, 0)).2 t j) Y ρ B) (hδ : ρ + 2 ^ 60 ≤ δ * 2 ^ 60) :
    ‖iteratedDeriv j (wt r.toCoef) t‖ * 2 ^ 40 ≤ (modB δ X Y : ℝ) := by
  obtain ⟨e1, e2⟩ := wave_forms r h3 t j hj
  have h := norm_le_modB (z := iteratedDeriv j (wt r.toCoef) t * ((1048576 : ℝ) : ℂ))
    (by rw [Complex.re_mul_ofReal, e1]; exact hX) (by rw [Complex.im_mul_ofReal, e2]; exact hY) δ hδ hδ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
  calc _ = ‖iteratedDeriv j (wt r.toCoef) t‖ * 1048576 * 2 ^ 20 := by ring
    _ ≤ _ := h
theorem waveJ_le {N : Node} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) {r : IntWave} (hr : RowOK r)
    (hP : PolSize r.toCoef t) (j : ℕ) (hj : j ≤ 4) : ‖iteratedDeriv j (wt r.toCoef) t‖ * 2 ^ 40 ≤ ((waveJ N r).get j : ℝ) := by
  have hk := hr.norm_k
  obtain ⟨h3, hp, hq, -, hh, c1, c2, hab⟩ := hr
  obtain ⟨a1, a1', b1, b1'⟩ := hab 0 (by simp)
  obtain ⟨a2, a2', b2, b2'⟩ := hab 1 (by simp)
  obtain ⟨a3, a3', b3, b3'⟩ := hab 2 (by simp)
  have hp' : |r.p| ≤ ((4 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hp
  have hE : CS (ph r.toCoef t) (CI.mul (pick N.U r.p) (pick N.V r.q)) (2 ^ 20) := by
    refine (((hN.U r.p hp).mul (hN.V r.q hq) (by norm_num) (by norm_num)).weaken (2 ^ 20) (by norm_num)).congr ?_
    rw [ph_eq, aU, aV]
    simp only [IntWave.toCoef]
    push_cast
    ring
  have hf : Ap (ph r.toCoef t) (r.p * N.A + (2 * r.q - r.p) * N.B) 105304 13 := by
    refine ((((hN.A.imul r.p 4 hp').add (hN.B.imul (2 * r.q - r.p) 12 hh))).congr (ph_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph_le _ _).trans (by exact_mod_cast hk)
  have ha : Ap (ph1 r.toCoef t) ((2 * r.q - r.p) * N.B' - r.p * N.A') 105304 13 := by
    refine ((((hN.B'.imul (2 * r.q - r.p) 12 hh).sub (hN.A'.imul r.p 4 hp'))).congr (ph1_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph1_le _ _).trans (by exact_mod_cast hk)
  have hS := sinJ_ap hf ha hE.1 hE.2
  have hQ := polJ_ap hS hP hN.z3.1 hN.z3.2 hs0
  obtain ⟨⟨_, u0⟩, ⟨_, u1⟩, ⟨_, u2⟩, ⟨_, u3⟩, ⟨_, u4⟩⟩ := partJ_ap hN hS hQ c1 a1 a2 a3 b1 b2 b3
  obtain ⟨⟨_, v0⟩, ⟨_, v1⟩, ⟨_, v2⟩, ⟨_, v3⟩, ⟨_, v4⟩⟩ := partJ_ap hN hS hQ c2 a1' a2' a3' b1' b2' b3'
  interval_cases j
  · exact part_le h3 0 (by norm_num) u0 v0 (by norm_num)
  · exact part_le h3 1 (by norm_num) u1 v1 (by norm_num)
  · exact part_le h3 2 (by norm_num) u2 v2 (by norm_num)
  · exact part_le h3 3 (by norm_num) u3 v3 (by norm_num)
  · exact part_le h3 4 (by norm_num) u4 v4 (by norm_num)
end
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Cert.SmallTab
open Real
namespace E99Hoop.PairCert
noncomputable section
set_option maxRecDepth 100000 in
theorem good_of {P : Par} (h : goodOK P = true) : P.Good := by
  simp only [goodOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩ := h
  exact ⟨h1, h2, h3, Nat.dvd_of_mod_eq_zero h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, Nat.dvd_of_mod_eq_zero h20, Nat.dvd_of_mod_eq_zero h21, h22, h23⟩
set_option maxRecDepth 100000 in
theorem coef_spec {su x f : ℕ} (hf : 0 < f) (h : coefOK su x f = true) : |(x : ℝ) - 2 ^ su / f| ≤ 1 := by
  simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : (x : ℝ) * f ≤ 2 ^ su + f := by exact_mod_cast h.1
  have h2 : (2 : ℝ) ^ su ≤ x * f + f := by exact_mod_cast h.2
  have h3 : (2 : ℝ) ^ su / f ≤ x + 1 := by rw [div_le_iff₀ hf']; linarith
  have h4 : (x : ℝ) - 1 ≤ 2 ^ su / f := by rw [le_div_iff₀ hf']; linarith
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem last_spec {P : Par} (hF : 0 < P.F) {x f : ℕ} (hf : 0 < f) (h1 : 2 ^ (P.su + 1) ≤ x % 2 ^ P.F) (h2 : x = x % 2 ^ P.F * rep P.F P.c)
    (h3 : coefOK P.su (x % 2 ^ P.F - 2 ^ (P.su + 1)) f = true) :
    ∃ v : ℤ, |(v : ℝ) - 2 ^ P.su / f| ≤ 1 ∧ IsPack P.F P.c x (fun _ => v + 2 ^ (P.su + 1)) := by
  refine ⟨((x % 2 ^ P.F - 2 ^ (P.su + 1) : ℕ) : ℤ), by exact_mod_cast coef_spec hf h3, ?_⟩
  have h := const_pack hF P.c (x % 2 ^ P.F)
  rw [← h2] at h
  refine h.congr fun _ _ => ?_
  rw [Nat.cast_sub h1]
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem pow_of {P : Par} (hP : P.Good) {G : Glob} {M J b m : ℕ} (h : powOK P G M J b m = true) : PowOK P G M := by
  have hF := hP.F_pos
  simp only [powOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, ⟨b1, b2⟩, b3⟩, ⟨c1, c2⟩, c3⟩, d1⟩, d2⟩, d3⟩, e1⟩ := h
  have hS : 2 ^ P.su ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) a6
  obtain ⟨fc, fs, p1, p2, -, p4⟩ := circle_spec hF (by omega) a4 a5 a3 hS e1
  have hn : 12 * 2 ^ J = P.n := a1.symm
  have p5 := p4 1 fun j hj => by
    have := parts_of_norm (pt_err (b := b) (by omega : J ≤ 62) a4 a5 hj)
    exact ⟨(rnd_near this.1 hS).trans (by norm_num), (rnd_near this.2 hS).trans (by norm_num)⟩
  rw [hn] at p1 p2 p5
  push_cast at p1 p2 p5
  exact
    { sinT := ⟨fs, p2, fun j hj => (p5 j hj).2⟩
      cosT := ⟨fc, p1, fun j hj => (p5 j hj).1⟩
      cs_len := a7
      sn_len := a8
      cs := fun i hi => coef_spec (Nat.factorial_pos _) (a11 i hi).1
      sn := fun i hi => coef_spec (Nat.factorial_pos _) (a11 i hi).2
      cl := last_spec hF (Nat.factorial_pos _) b1 b2 b3
      sl := last_spec hF (Nat.factorial_pos _) c1 c2 c3
      one := by
        rw [d1]
        exact (const_pack hF P.c (3 * 2 ^ P.su)).congr fun _ _ => by push_cast; ring
      zero := by
        rw [d2]
        exact (const_pack hF P.c (2 ^ (P.su + 1))).congr fun _ _ => by push_cast; ring
      M_lo := a9
      M_hi := a10
      taylor := by
        have h1 : (91 : ℝ) ^ (2 * M + 2) * 2 ^ P.su ≤ 100 ^ (2 * M + 2) * (2 * M + 2).factorial := by exact_mod_cast d3
        have h2 : (0 : ℝ) < (2 * M + 2).factorial := by exact_mod_cast Nat.factorial_pos _
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact h1 }
set_option maxRecDepth 100000 in
theorem dig_spec {F N x i : ℕ} {f : ℕ → ℤ} (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F) (hi : i < N) : ((digN F x i : ℕ) : ℤ) = f i := by
  have e : digN F x i = x / 2 ^ (F * i) % 2 ^ F := by
    show (x >>> (F * i)) % 2 ^ F = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [e]
  exact h.digit h0 h1 hi
set_option maxRecDepth 100000 in
theorem e_spec {S en ed v : ℕ} {x : ℝ} (hd : 0 < ed) (h : eOK S en ed v = true) (hx : |(v : ℝ) * uu - x| ≤ 4096 * uu) : |(rnd S v : ℝ) - S * x| ≤ (en : ℝ) / ed := by
  simp only [eOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hu := uu_pos
  have e1 := uu_mul
  have hd' : (0 : ℝ) < ed := by exact_mod_cast hd
  have h1' : (ed : ℝ) * (rnd S v * 2 ^ 160 + S * 4096) ≤ ed * (S * v) + en * 2 ^ 160 := by exact_mod_cast h1
  have h2' : (ed : ℝ) * (S * v + S * 4096) ≤ ed * (rnd S v * 2 ^ 160) + en * 2 ^ 160 := by exact_mod_cast h2
  generalize (2 : ℝ) ^ 160 = q at e1 h1' h2'
  generalize (rnd S v : ℝ) = r at h1' h2' ⊢
  have h3 := mul_le_mul_of_nonneg_right h1' hu.le
  have h4 := mul_le_mul_of_nonneg_right h2' hu.le
  have i1 : (ed : ℝ) * (r + S * (4096 * uu)) ≤ ed * (S * (v * uu)) + en := by linear_combination h3 - (ed * r - en) * e1
  have i2 : (ed : ℝ) * (S * (v * uu) + S * (4096 * uu)) ≤ ed * r + en := by linear_combination h4 + (ed * r + en) * e1
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have j1 := mul_le_mul_of_nonneg_left x1 (Nat.cast_nonneg (α := ℝ) S)
  have j2 := mul_le_mul_of_nonneg_left x2 (Nat.cast_nonneg (α := ℝ) S)
  have k1 : (ed : ℝ) * (r - S * x) ≤ en := by nlinarith
  have k2 : (ed : ℝ) * (S * x - r) ≤ en := by nlinarith
  rw [abs_le]
  constructor
  · have : S * x - r ≤ (en : ℝ) / ed := by rw [le_div_iff₀ hd']; linarith
    linarith
  · rw [le_div_iff₀ hd']; linarith
set_option maxRecDepth 100000 in
theorem mem_iota {n i : ℕ} (h : i < n) : i ∈ iota 0 n := by
  rw [iota_eq, List.mem_range'_1]
  omega
set_option maxRecDepth 100000 in
theorem pos_of {P : Par} (hP : P.Good) {tr : Trig} {xs : List XRow} {en ed : ℕ} (h : posOK P tr xs en ed = true) :
    (∃ ct sn : ℕ → ℤ, TrigHolds P tr ct sn ∧ TrigBd P ct sn ∧ TrigOK P ct sn ((en : ℝ) / ed) ∧ (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) ∧ ∀ x < 25, ∃ xr ∈ xs, XHolds P xr ct sn x) ∧
      0 ≤ (en : ℝ) / ed ∧ (en : ℝ) / ed ≤ 1 := by
  have hF := hP.F_pos
  simp only [posOK, Bool.and_eq_true, decide_eq_true_eq, allL_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
  set A := tr.c.getD 1 0
  set B := tr.s.getD 1 0
  obtain ⟨fc, fs, p1, p2, p3, p4⟩ := circle_spec hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) a4 a5
  have p5 := p4 ((en : ℝ) / ed) fun j hj => by
    have hj' : j < 12 := by simpa using hj
    have near := parts_of_norm (pt_err (J := 2) (b := 12) (by norm_num) (by norm_num) (by norm_num) hj)
    obtain ⟨t1, t2⟩ := turnsL_spec (stepC 2) ⟨0, 0⟩ 12 (csGo (tabAt 2) 0)
    have e : (turnsL (stepC 2) 12 (csGo (tabAt 2) 0)).getD j ⟨0, 0⟩ = pt 2 12 j := by
      rw [t2 j hj', pt, Nat.mod_eq_of_lt hj', Nat.div_eq_of_lt hj', mul_zero]
    have hm : pt 2 12 j ∈ turnsL (stepC 2) 12 (csGo (tabAt 2) 0) := by
      rw [← e, List.getD_eq_getElem _ _ (by rw [t1]; exact hj')]
      exact List.getElem_mem _
    have q := a6 _ hm
    exact ⟨e_spec a1 q.1 near.1, e_spec a1 q.2 near.2⟩
  have e48 : 12 * 2 ^ 2 = 48 := by norm_num
  rw [e48] at p1 p2 p5
  have a3' : 2 * (P.tt : ℤ) < 2 ^ P.F := by exact_mod_cast a3
  have dA : ∀ i, ((digN P.F A (i % 48) : ℕ) : ℤ) = fc (i % 48) + P.tt := fun i =>
    dig_spec p1 (fun i _ => by have := (abs_le.1 (p3 i).1).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).1).2; linarith) (Nat.mod_lt _ (by norm_num))
  have dB : ∀ i, ((digN P.F B (i % 48) : ℕ) : ℤ) = fs (i % 48) + P.tt := fun i =>
    dig_spec p2 (fun i _ => by have := (abs_le.1 (p3 i).2).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).2).2; linarith) (Nat.mod_lt _ (by norm_num))
  have X : ∀ x < 25, XHolds P (xs.getD x ⟨[], []⟩) (fun j => fc (j % 48)) (fun j => fs (j % 48)) x := fun x hx => by
    obtain ⟨u1, u2⟩ := a9 x (mem_iota hx)
    refine ⟨by rw [u1, mapL_eq, List.length_map, len_iota], by rw [u2, mapL_eq, List.length_map, len_iota], fun p hp => ?_⟩
    rw [u1, u2, mapL_eq, mapL_eq, getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hp), getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hp), getD_iota _ _ _ hp, dA, dB]
    constructor <;> ring
  have hd' : (0 : ℝ) < ed := by exact_mod_cast a1
  refine ⟨⟨fun j => fc (j % 48), fun j => fs (j % 48), fun q hq => ?_, fun j => p3 _, fun j => ?_, fun xr hxr => ?_, fun x hx => ⟨_, ?_, X x hx⟩⟩, by positivity, ?_⟩
  · obtain ⟨u1, u2, u3⟩ := a7 q (mem_iota hq)
    have s1 : IsPack P.F 48 (tr.s.getD q 0) (fun y => fs (q * y % 48) + P.tt) := by
      rw [u2]
      exact (catL_iota P.F 48 _).congr fun y _ => dB _
    refine ⟨?_, s1, ?_⟩
    · rw [u1]
      exact (catL_iota P.F 48 _).congr fun y _ => dA _
    · have e : tr.s'.getD q 0 = 2 * P.tt * rep P.F 48 - tr.s.getD q 0 := by omega
      rw [e]
      exact ((const_pack hF 48 (2 * P.tt)).sub_of_le s1 (by omega)).congr fun y _ => by push_cast; ring
  · have e : ∀ f : ℝ → ℝ, (∀ (x : ℝ) (n : ℕ), f (x + n * (2 * π)) = f x) → f (2 * π * j / 48) = f (2 * π * ((j % 48 : ℕ) : ℝ) / ((48 : ℕ) : ℝ)) := fun f hf => by
      refine Eq.trans ?_ (hf _ (j / 48))
      congr 1
      have : (j : ℝ) = 48 * ((j / 48 : ℕ) : ℝ) + ((j % 48 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod j 48).symm
      rw [this]
      push_cast
      ring
    rw [e Real.cos Real.cos_add_nat_mul_two_pi, e Real.sin Real.sin_add_nat_mul_two_pi]
    exact p5 _ (Nat.mod_lt _ (by norm_num))
  · obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hxr
    refine ⟨x, ?_⟩
    have := X x (by omega)
    rwa [List.getD_eq_getElem _ _ hx] at this
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [div_le_one hd']
    exact_mod_cast a2
set_option maxRecDepth 100000 in
theorem up_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((upS a b : ℕ) : ℝ) / 2 ^ 200 := by
  unfold upS
  have h1 : a * 2 ^ 200 < (a * 2 ^ 200 / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  have h2 : (a : ℝ) * 2 ^ 200 ≤ ((a * 2 ^ 200 / b + 1 : ℕ) : ℝ) * b := by exact_mod_cast h1.le
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)]
  exact h2
set_option maxRecDepth 100000 in
theorem rest_of {P : Par} {C : StepConst} {cn : KConst} (hcn : cn.Is C) {a10 : ℕ} (h10 : C.a10 = (a10 : ℝ) / 1000) {K en ed rest : ℕ} (hd : 0 < ed)
    (h : restOK P cn a10 K en ed rest = true) : (2560 : ℝ) ≤ 2 ^ P.su / 1000 ∧
    5 / 4 * (ErrBound P 2560 ((en : ℝ) / ed) (3 / 10) K + 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1) ≤ (rest : ℝ) / 2 ^ 60 := by
  simp only [restOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hs⟩, h⟩ := h
  constructor
  · have : (2560000 : ℝ) ≤ 2 ^ P.su := by exact_mod_cast hs
    linarith
  have t1 := up_le (100 * K) (2 ^ P.sm) (by positivity)
  have t2 := up_le 30 (2 ^ P.sw) (by positivity)
  have t3 := up_le 36 (10 * 2 ^ P.se) (by positivity)
  have t4 := up_le (36 * 2560) (10 * 2 ^ P.su) (by positivity)
  have t5 := up_le (3 * K) (4 * 2 ^ P.sx) (by positivity)
  have t6 := up_le (72 * en) (10 * ed * P.tt) (by positivity)
  have t7 := up_le (18 * (2 * 314159265358979323847) ^ 4 * d4H cn) (128 * (12 * 2 ^ P.L * 10 ^ 20) ^ 4 * 1000) (by positivity)
  have t8 := up_le ((11 * a10 + 10 * cn.k01) * 314159265358979323847) (10000 * 10 ^ 20 * 2 ^ (20 + P.ff)) (by positivity)
  obtain ⟨u1, g1⟩ : ∃ u, u = upS (100 * K) (2 ^ P.sm) := ⟨_, rfl⟩
  rw [← g1] at h t1
  obtain ⟨u2, g2⟩ : ∃ u, u = upS 30 (2 ^ P.sw) := ⟨_, rfl⟩
  rw [← g2] at h t2
  obtain ⟨u3, g3⟩ : ∃ u, u = upS 36 (10 * 2 ^ P.se) := ⟨_, rfl⟩
  rw [← g3] at h t3
  obtain ⟨u4, g4⟩ : ∃ u, u = upS (36 * 2560) (10 * 2 ^ P.su) := ⟨_, rfl⟩
  rw [← g4] at h t4
  obtain ⟨u5, g5⟩ : ∃ u, u = upS (3 * K) (4 * 2 ^ P.sx) := ⟨_, rfl⟩
  rw [← g5] at h t5
  obtain ⟨u6, g6⟩ : ∃ u, u = upS (72 * en) (10 * ed * P.tt) := ⟨_, rfl⟩
  rw [← g6] at h t6
  obtain ⟨u7, g7⟩ : ∃ u, u = upS (18 * (2 * 314159265358979323847) ^ 4 * d4H cn) (128 * (12 * 2 ^ P.L * 10 ^ 20) ^ 4 * 1000) := ⟨_, rfl⟩
  rw [← g7] at h t7
  obtain ⟨u8, g8⟩ : ∃ u, u = upS ((11 * a10 + 10 * cn.k01) * 314159265358979323847) (10000 * 10 ^ 20 * 2 ^ (20 + P.ff)) := ⟨_, rfl⟩
  rw [← g8] at h t8
  have h' : 5 * ((u1 : ℝ) + u2 + u3 + u4 + u5 + u6 + u7 + u8) ≤ 4 * (rest * 2 ^ 140) := by exact_mod_cast h
  have hfin : 5 / 4 * ((u1 : ℝ) / 2 ^ 200 + u2 / 2 ^ 200 + u3 / 2 ^ 200 + u4 / 2 ^ 200 + u5 / 2 ^ 200 + u6 / 2 ^ 200 + u7 / 2 ^ 200 + u8 / 2 ^ 200) ≤ (rest : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ 200 = 2 ^ 60 * 2 ^ 140 := by rw [← pow_add]
    rw [e]
    have p1 : (0 : ℝ) < 2 ^ 60 := by positivity
    have p2 : (0 : ℝ) < 2 ^ 140 := by positivity
    generalize (2 : ℝ) ^ 60 = x at p1 ⊢
    generalize (2 : ℝ) ^ 140 = y at p2 h' ⊢
    have e2 : 5 / 4 * ((u1 : ℝ) / (x * y) + u2 / (x * y) + u3 / (x * y) + u4 / (x * y) + u5 / (x * y) + u6 / (x * y) + u7 / (x * y) + u8 / (x * y)) * x =
        5 * ((u1 : ℝ) + u2 + u3 + u4 + u5 + u6 + u7 + u8) / (4 * y) := by field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ hfin
  have hpi : π ≤ 314159265358979323847 / 10 ^ 20 := by have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hpi0 := Real.pi_pos
  have hd4 : C.d4 (1 / 2) = (d4H cn : ℝ) / 1000 := by
    unfold StepConst.d4 d4H
    rw [hcn.h40, hcn.h31, hcn.h22, hcn.h21, hcn.h13, hcn.h12, hcn.h11, hcn.h04, hcn.h03, hcn.h02, hcn.h01]
    push_cast
    ring
  have i7 : 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) ≤ (u7 : ℝ) / 2 ^ 200 := by
    refine le_trans ?_ t7
    rw [hd4]
    have hnn : (P.nn : ℝ) = 12 * 2 ^ P.L := by unfold Par.nn; push_cast; ring
    rw [hnn]
    have : (2 * π / (12 * 2 ^ P.L)) ^ 4 ≤ (2 * (314159265358979323847 / 10 ^ 20) / (12 * 2 ^ P.L)) ^ 4 := by gcongr
    calc _ ≤ 6 * (3 / 128 * (2 * (314159265358979323847 / 10 ^ 20) / (12 * 2 ^ P.L)) ^ 4 * ((d4H cn : ℝ) / 1000)) := by gcongr
      _ = _ := by
        push_cast
        generalize (2 : ℝ) ^ P.L = z
        generalize (d4H cn : ℝ) = w
        ring
  have i8 : 6 * (1.1 * C.a10 + C.c01) * fine P 1 ≤ (u8 : ℝ) / 2 ^ 200 := by
    refine le_trans ?_ t8
    rw [h10, hcn.h01]
    unfold fine
    calc _ ≤ 6 * (1.1 * ((a10 : ℝ) / 1000) + (cn.k01 : ℝ) / 1000) * (314159265358979323847 / 10 ^ 20 / 6 * (((1 : ℕ) : ℝ) / 2 ^ (20 + P.ff))) := by gcongr
      _ = _ := by
        push_cast
        generalize (2 : ℝ) ^ (20 + P.ff) = z
        ring
  have iE : ErrBound P 2560 ((en : ℝ) / ed) (3 / 10) K ≤ (u1 : ℝ) / 2 ^ 200 + u2 / 2 ^ 200 + u3 / 2 ^ 200 + u4 / 2 ^ 200 + u5 / 2 ^ 200 + u6 / 2 ^ 200 := by
    have e : ErrBound P 2560 ((en : ℝ) / ed) (3 / 10) K = ((100 * K : ℕ) : ℝ) / ((2 ^ P.sm : ℕ) : ℝ) + ((30 : ℕ) : ℝ) / ((2 ^ P.sw : ℕ) : ℝ) + ((36 : ℕ) : ℝ) / ((10 * 2 ^ P.se : ℕ) : ℝ) +
        ((36 * 2560 : ℕ) : ℝ) / ((10 * 2 ^ P.su : ℕ) : ℝ) + ((3 * K : ℕ) : ℝ) / ((4 * 2 ^ P.sx : ℕ) : ℝ) + ((72 * en : ℕ) : ℝ) / ((10 * ed * P.tt : ℕ) : ℝ) := by
      unfold ErrBound
      push_cast
      generalize (2 : ℝ) ^ P.sm = z1
      generalize (2 : ℝ) ^ P.sw = z2
      generalize (2 : ℝ) ^ P.se = z3
      generalize (2 : ℝ) ^ P.su = z4
      generalize (2 : ℝ) ^ P.sx = z5
      ring
    rw [e]
    linarith
  linarith
set_option maxRecDepth 100000 in
theorem tabOK_of {T : List IntWave} {C : StepConst} {cn : KConst} {a10 : ℕ} {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT : ℝ} {M J b m en ed rest : ℕ}
    (hcn : cn.Is C) (h10 : C.a10 = (a10 : ℝ) / 1000) (heT : eT = (en : ℝ) / ed) (groups : G.groups = wavesOf (groupsW T))
    (h : smallOK P cn a10 G xs M J b m en ed rest = true)
    (tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW T) td)
    (gsum : ∀ i : ℕ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10) : TabOK T C P G circ xs eT (3 / 10) rest := by
  subst heT
  simp only [smallOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hP := good_of h1
  obtain ⟨p1, p2⟩ := pos_of hP h3
  have hd : 0 < ed := by
    simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3.1.1.1.1.1.1.1.1
  have hK : (G.groups.map List.length).sum = (groupsW T).flatten.length := by
    rw [groups, List.length_flatten]
    unfold wavesOf
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun g _ => by simp
  rw [hK] at h4
  obtain ⟨r1, r2⟩ := rest_of hcn h10 hd h4
  exact ⟨hP, groups, ⟨M, pow_of hP h2⟩, tab, gsum, p1, p2, by norm_num, r1, r2⟩
set_option maxRecDepth 100000 in
theorem tabOK_R {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT : ℝ} {M J b m en ed rest : ℕ} (heT : eT = (en : ℝ) / ed)
    (groups : G.groups = wavesOf (groupsW tableR)) (h : smallOK P kR 859 G xs M J b m en ed rest = true)
    (tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW tableR) td)
    (gsum : ∀ i : ℕ, ((groupsW tableR).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10) : TabOK tableR constR P G circ xs eT (3 / 10) rest :=
  tabOK_of kR_is (by norm_num [constR]) heT groups h tab gsum
set_option maxRecDepth 100000 in
theorem tabOK_A {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT : ℝ} {M J b m en ed rest : ℕ} (heT : eT = (en : ℝ) / ed)
    (groups : G.groups = wavesOf (groupsW tableA)) (h : smallOK P kA 772 G xs M J b m en ed rest = true)
    (tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW tableA) td)
    (gsum : ∀ i : ℕ, ((groupsW tableA).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10) : TabOK tableA constA P G circ xs eT (3 / 10) rest :=
  tabOK_of kA_is (by norm_num [constA]) heT groups h tab gsum
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.LineABounds
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.LineAH
noncomputable section
def cS (b a : ℝ) : ℝ := circR a * Real.sin (a + b)
def cH (b a : ℝ) : ℝ := 2 * circR a ^ 2 * Real.sin b
def cK (b a : ℝ) : ℝ := 8 * circR a ^ 3 * Real.cos a * Real.sin b
def cL (s a : ℝ) : ℝ := Real.cos (s + 1 * a) + Real.sin s * circR a
def cP (s a : ℝ) : ℝ := -Real.sin (a + s) - 2 * circR a ^ 2 * Real.cos a * Real.sin s
def cQ (s a : ℝ) : ℝ := -Real.cos (a + s) + 4 * circR a ^ 3 * (1 + Real.cos a ^ 2) * Real.sin s
theorem circR_mul {a : ℝ} (h : 0 < Real.sin a) : 2 * circR a * Real.sin a = 1 := by
  rw [circR]
  field_simp
theorem circR_pos {a : ℝ} (h : 0 < Real.sin a) : 0 < circR a := by
  rw [circR]
  positivity
theorem circR_path {I : Set ℝ} (hI : ∀ a ∈ I, 0 < Real.sin a) :
    Path2 I circR (fun a : ℝ => -(2 * circR a ^ 2 * Real.cos a)) (fun a : ℝ => 4 * circR a ^ 3 * (1 + Real.cos a ^ 2)) := by
  have h1 : ∀ a ∈ I, HasDerivAt circR (-(2 * circR a ^ 2 * Real.cos a)) a := by
    intro a ha
    have hs := hI a ha
    have h := (hasDerivAt_const a (1 : ℝ)).div ((Real.hasDerivAt_sin a).const_mul 2) (by positivity : 2 * Real.sin a ≠ 0)
    refine HasDerivAt.congr_deriv (f := circR) h ?_
    rw [circR]
    field_simp
    ring
  refine ⟨h1, fun a ha => ?_⟩
  have h := (((((h1 a ha).pow 2).const_mul 2).mul (Real.hasDerivAt_cos a))).neg
  refine HasDerivAt.congr_deriv (f := fun a : ℝ => -(2 * circR a ^ 2 * Real.cos a)) h ?_
  have e1 := circR_mul (hI a ha)
  have e2 := Real.sin_sq_add_cos_sq a
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  linear_combination (-(2 * circR a ^ 2 * Real.sin a)) * e1 + (4 * circR a ^ 3) * e2
theorem cS_path (b : ℝ) {I : Set ℝ} (hI : ∀ a ∈ I, 0 < Real.sin a) :
    Path2 I (cS b) (fun a : ℝ => -cH b a) (cK b) := by
  have hR := circR_path hI
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h := (hR.d1 a ha).mul (((hasDerivAt_id a).add_const b).sin)
    refine HasDerivAt.congr_deriv (f := cS b) h ?_
    have e1 := circR_mul (hI a ha)
    have e2 := Real.sin_sq_add_cos_sq a
    simp only [cH, id, Real.sin_add, Real.cos_add]
    linear_combination (-(Real.cos b * Real.cos a * circR a) + Real.sin b * circR a * Real.sin a) * e1 -
      (2 * circR a ^ 2 * Real.sin b) * e2
  · have h := ((((hR.d1 a ha).pow 2).const_mul 2).mul_const (Real.sin b)).neg
    refine HasDerivAt.congr_deriv (f := fun a : ℝ => -cH b a) h ?_
    simp only [cK, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
theorem cL_path (s : ℝ) {I : Set ℝ} (hI : ∀ a ∈ I, 0 < Real.sin a) : Path2 I (cL s) (cP s) (cQ s) := by
  have h := (Path2.cos (Path2.lin (I := I) s 1)).add ((circR_path hI).const_smul (Real.sin s))
  refine (h.congr' fun a => ?_).congr_deriv (fun a => ?_) fun a => ?_
  · simp only [cL, smul_eq_mul]
  · simp only [cP, smul_eq_mul, one_mul, add_comm s a]
    ring
  · simp only [cQ, smul_eq_mul, one_mul, add_comm s a]
    ring
theorem cL_eq (s : ℝ) {a : ℝ} (h : 0 < Real.sin a) : cL s a = circR a * Real.sin (2 * a + s) := by
  have e1 := circR_mul h
  rw [cL, one_mul, show 2 * a + s = a + (s + a) by ring, Real.sin_add a, Real.sin_add s, Real.cos_add s]
  linear_combination (-(Real.cos s * Real.cos a) + Real.sin s * Real.sin a) * e1 - (circR a * Real.sin s) * Real.sin_sq_add_cos_sq a
theorem cS_eq (b : ℝ) {a : ℝ} (h : 0 < Real.sin a) : cS b a = Real.cos b / 2 + circR a * Real.cos a * Real.sin b := by
  have e1 := circR_mul h
  rw [cS, Real.sin_add]
  linear_combination (Real.cos b / 2) * e1
theorem sin_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ π / 2) : Real.sin x ≤ Real.sin y :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h
theorem base {a₀ a : ℝ} (h0 : π / 6 ≤ a₀) (h : a₀ ≤ a) (h1 : a ≤ π / 3) :
    0 < Real.sin a ∧ 0 ≤ Real.cos a ∧ Real.cos a ≤ Real.cos a₀ ∧ 0 < circR a ∧ circR a ≤ circR a₀ ∧ circR a₀ ≤ 1 := by
  have hpi := Real.pi_pos
  have s0 : 1 / 2 ≤ Real.sin a₀ := by
    rw [← Real.sin_pi_div_six]
    exact sin_mono (by linarith) h0 (by linarith)
  have s1 : Real.sin a₀ ≤ Real.sin a := sin_mono (by linarith) h (by linarith)
  have s2 : 0 < Real.sin a := by linarith
  refine ⟨s2, Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩, Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h,
    circR_pos s2, ?_, ?_⟩
  · rw [circR, circR]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [circR, div_le_one (by linarith)]
    linarith
section Short
variable {a₀ a b u : ℝ} (h0 : π / 6 ≤ a₀) (h : a₀ ≤ a) (h1 : a ≤ π / 3) (hb : 0 ≤ b) (hu : b ≤ u) (hau : a₀ + u < π / 2)
include h0 h h1 hb hu hau
theorem cS_le : 0 ≤ cS b a ∧ cS b a ≤ circR a₀ * Real.sin (a₀ + u) := by
  have hpi := Real.pi_pos
  obtain ⟨s, c, cc, r, rr, -⟩ := base h0 h h1
  obtain ⟨s', -, -, r', -, -⟩ := base h0 le_rfl (h.trans h1)
  have sb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  constructor
  · rw [cS]
    exact mul_nonneg r.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · have e1 : cS b a ≤ cS b a₀ := by
      rw [cS_eq b s, cS_eq b s']
      gcongr
    refine e1.trans ?_
    rw [cS]
    exact mul_le_mul_of_nonneg_left (sin_mono (by linarith) (by linarith) hau.le) r'.le
theorem cS_lt : 0 < 1 - (circR a₀ * Real.sin (a₀ + u)) ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, -, r, -, r1⟩ := base h0 le_rfl (h.trans h1)
  have h2 : Real.sin (a₀ + u) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hau
  have h3 : 0 ≤ Real.sin (a₀ + u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h4 : circR a₀ * Real.sin (a₀ + u) < 1 := lt_of_le_of_lt (mul_le_of_le_one_left h3 r1) h2
  have h5 : 0 ≤ circR a₀ * Real.sin (a₀ + u) := mul_nonneg r.le h3
  nlinarith
theorem cH_le : 0 ≤ cH b a ∧ cH b a ≤ 2 * circR a₀ ^ 2 * Real.sin u := by
  have hpi := Real.pi_pos
  obtain ⟨s, c, cc, r, rr, -⟩ := base h0 h h1
  have sb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have su : Real.sin b ≤ Real.sin u := sin_mono hb hu (by linarith)
  rw [cH]
  exact ⟨by positivity, by gcongr⟩
theorem cK_le : 0 ≤ cK b a ∧ cK b a ≤ 8 * circR a₀ ^ 3 * Real.cos a₀ * Real.sin u := by
  have hpi := Real.pi_pos
  obtain ⟨s, c, cc, r, rr, -⟩ := base h0 h h1
  have sb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have su : Real.sin b ≤ Real.sin u := sin_mono hb hu (by linarith)
  have c0 : 0 ≤ Real.cos a₀ := c.trans cc
  have r0 : 0 ≤ circR a₀ := r.le.trans rr
  rw [cK]
  exact ⟨by positivity, by gcongr⟩
end Short
section Long
variable {a₀ a₁ a s s₀ s₁ : ℝ} (h0 : π / 6 ≤ a₀) (h : a₀ ≤ a) (h1 : a ≤ a₁) (hs : 0 ≤ s₀) (hs0 : s₀ ≤ s) (hs1 : s ≤ s₁)
  (h3 : 3 * a₁ + s₁ ≤ π)
include h0 h h1 hs hs0 hs1 h3
theorem cL_le : cL s a ≤ circR a₀ * (if 2 * a₀ + s₀ ≤ π / 2 ∧ π / 2 ≤ 2 * a₀ + s₁ then 1 else
    max (Real.sin (2 * a₀ + s₀)) (Real.sin (2 * a₀ + s₁))) := by
  have hpi := Real.pi_pos
  obtain ⟨p, c, cc, r, rr, -⟩ := base h0 h (by linarith)
  obtain ⟨p', -, -, r', -, -⟩ := base h0 le_rfl (by linarith)
  have ss : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e1 : cL s a ≤ cL s a₀ := by
    rw [cL, cL]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ s + 1 * a₀) (by linarith : s + 1 * a ≤ π) (by linarith)
    gcongr
  refine e1.trans ?_
  rw [cL_eq s p']
  refine mul_le_mul_of_nonneg_left ?_ r'.le
  split_ifs with hc
  · exact Real.sin_le_one _
  · rcases le_total (2 * a₀ + s₁) (π / 2) with h4 | h4
    · exact (sin_mono (by linarith) (by linarith) h4).trans (le_max_right _ _)
    · have h5 : π / 2 ≤ 2 * a₀ + s₀ := by
        by_contra h6
        exact hc ⟨(not_le.1 h6).le, h4⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [← Real.sin_pi_sub (2 * a₀ + s), ← Real.sin_pi_sub (2 * a₀ + s₀)]
      exact sin_mono (by linarith) (by linarith) (by linarith)
theorem cP_le : |cP s a| ≤ (if a₁ + s₁ ≤ π / 2 then Real.sin (a₁ + s₁) else 1) +
    2 * circR a₀ ^ 2 * Real.cos a₀ * Real.sin (min s₁ (π / 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨p, c, cc, r, rr, -⟩ := base h0 h (by linarith)
  have ss : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 ≤ Real.cos a₀ := c.trans cc
  have ss1 : Real.sin s ≤ Real.sin (min s₁ (π / 2)) := sin_mono (by linarith) (le_min hs1 (by linarith)) (min_le_right _ _)
  have p1 : 0 ≤ Real.sin (a + s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have p2 : Real.sin (a + s) ≤ if a₁ + s₁ ≤ π / 2 then Real.sin (a₁ + s₁) else 1 := by
    split_ifs with h4
    · exact sin_mono (by linarith) (by linarith) h4
    · exact Real.sin_le_one _
  have p3 : 2 * circR a ^ 2 * Real.cos a * Real.sin s ≤ 2 * circR a₀ ^ 2 * Real.cos a₀ * Real.sin (min s₁ (π / 2)) := by gcongr
  have p4 : 0 ≤ 2 * circR a ^ 2 * Real.cos a * Real.sin s := by positivity
  rw [cP, abs_le]
  constructor <;> linarith
theorem cQ_le : |cQ s a| ≤ max (Real.cos (a₀ + s₀))
    (4 * circR a₀ ^ 3 * (1 + Real.cos a₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (a₁ + s₁)) := by
  have hpi := Real.pi_pos
  obtain ⟨p, c, cc, r, rr, -⟩ := base h0 h (by linarith)
  have ss : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 ≤ Real.cos a₀ := c.trans cc
  have ss1 : Real.sin s ≤ Real.sin (min s₁ (π / 2)) := sin_mono (by linarith) (le_min hs1 (by linarith)) (min_le_right _ _)
  have q1 : Real.cos (a + s) ≤ Real.cos (a₀ + s₀) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have q2 : Real.cos (a₁ + s₁) ≤ Real.cos (a + s) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have r0 : 0 ≤ circR a₀ := r.le.trans rr
  have q3 : 4 * circR a ^ 3 * (1 + Real.cos a ^ 2) * Real.sin s ≤
      4 * circR a₀ ^ 3 * (1 + Real.cos a₀ ^ 2) * Real.sin (min s₁ (π / 2)) := by gcongr
  have q4 : 0 ≤ 4 * circR a ^ 3 * (1 + Real.cos a ^ 2) * Real.sin s := by positivity
  rw [cQ, abs_le]
  constructor
  · have := le_max_left (Real.cos (a₀ + s₀)) (4 * circR a₀ ^ 3 * (1 + Real.cos a₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (a₁ + s₁))
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    linarith
end Long
end
end E99Hoop.Sound.LineAH
end

section -- E99Hoop.Sound.LineAMotion
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.LineAH
noncomputable section
theorem norm_frame (x y t : ℝ) : ‖x • e t + y • J (e t)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, J_zero_coord, J_one_coord]
  linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq t
theorem cost_le {C : StepConst} (h0 : 0 ≤ C.s0) (hl : 0 ≤ C.l0) (h11 : 0 ≤ C.a11) (h02 : 0 ≤ C.a02) (h01 : 0 ≤ C.a01)
    {c c1 c2 d d1 d2 c' H K D H' K' n1 n2 : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hc' : 0 < 1 - c' ^ 2) (hH : |c1| ≤ H) (hk : 0 ≤ c2) (hK : c2 ≤ K)
    (hd : 0 ≤ d) (hD : d ≤ D) (hH' : |d1| ≤ H') (hk' : 0 ≤ d2) (hK' : d2 ≤ K') (e1 : n1 ^ 2 = d ^ 2 + d1 ^ 2)
    (e2 : n2 ^ 2 = (d2 - d) ^ 2 + 4 * d1 ^ 2) :
    C.s0 * (2 * (1 + (-(c1 / √(1 - c ^ 2))) ^ 2)) + 8 * C.a02 * n1 ^ 2 +
      4 * C.a11 * √(2 * (1 + (-(c1 / √(1 - c ^ 2))) ^ 2) * (2 * n1 ^ 2 + 2 * (1 + (-(c1 / √(1 - c ^ 2))) ^ 2) / 4)) +
      C.l0 * |-((c2 + c * (c1 ^ 2 / (1 - c ^ 2))) / √(1 - c ^ 2))| + 4 * C.a01 * n2 ≤ sideCost C c' H K D H' K' := by
  have g : 1 - c' ^ 2 ≤ 1 - c ^ 2 := by nlinarith
  have g0 : 0 < 1 - c ^ 2 := lt_of_lt_of_le hc' g
  have r0 : 0 < √(1 - c' ^ 2) := Real.sqrt_pos.2 hc'
  have r1 : √(1 - c' ^ 2) ≤ √(1 - c ^ 2) := Real.sqrt_le_sqrt g
  have s1 : c1 ^ 2 ≤ H ^ 2 := by
    rw [← sq_abs]
    gcongr
  have s2 : d1 ^ 2 ≤ H' ^ 2 := by
    rw [← sq_abs]
    gcongr
  have hK0 : 0 ≤ K := hk.trans hK
  have hc0 : 0 ≤ c' := hc.trans hcc
  have hε : c1 ^ 2 / (1 - c ^ 2) ≤ H ^ 2 / (1 - c' ^ 2) := by gcongr
  have hε0 : 0 ≤ c1 ^ 2 / (1 - c ^ 2) := by positivity
  have b1 : (-(c1 / √(1 - c ^ 2))) ^ 2 = c1 ^ 2 / (1 - c ^ 2) := by rw [neg_sq, div_pow, Real.sq_sqrt g0.le]
  have b2 : |-((c2 + c * (c1 ^ 2 / (1 - c ^ 2))) / √(1 - c ^ 2))| ≤ (K + c' * (H ^ 2 / (1 - c' ^ 2))) / √(1 - c' ^ 2) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    gcongr
  have v1 : n1 ^ 2 ≤ D ^ 2 + H' ^ 2 := by
    rw [e1]
    gcongr
  have v2 : n2 ≤ √(max D K' ^ 2 + 4 * H' ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [e2]
    have h5 : (d2 - d) ^ 2 ≤ max D K' ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · linarith [le_max_left D K']
      · linarith [le_max_right D K']
    linarith
  rw [b1]
  simp only [sideCost]
  generalize c1 ^ 2 / (1 - c ^ 2) = ε at *
  generalize H ^ 2 / (1 - c' ^ 2) = ε' at *
  have hn := sq_nonneg n1
  have hε1 : 0 ≤ ε' := hε0.trans hε
  gcongr
theorem short_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m₃ : R2d) {ρ σ τ : ℝ} (hρ : ρ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hτ : τ ^ 2 = 1) (t₀ θ₀ : ℝ) {I : Set ℝ} {c c1 c2 d d1 d2 : ℝ → ℝ} (hc : Path2 I c c1 c2) (hd : Path2 I d d1 d2) {c' H K D H' K' : ℝ}
    (hc' : 0 < 1 - c' ^ 2) (h1 : ∀ s ∈ I, 0 ≤ c s ∧ c s ≤ c') (h2 : ∀ s ∈ I, |c1 s| ≤ H) (h3 : ∀ s ∈ I, 0 ≤ c2 s ∧ c2 s ≤ K)
    (k1 : ∀ s ∈ I, 0 ≤ d s ∧ d s ≤ D) (k2 : ∀ s ∈ I, |d1 s| ≤ H') (k3 : ∀ s ∈ I, 0 ≤ d2 s ∧ d2 s ≤ K') :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws (m₃ + (ρ * d s) • e (θ₀ + τ * s)) (t₀ + σ * s) (Real.arccos (c s))) F1 F2 ∧
      ∀ s ∈ I, |F2 s| ≤ sideCost C c' H K D H' K' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := StepBounds.nonneg hC
  have hs0 : 0 ≤ C.s0 := by rw [StepConst.s0]; positivity
  have hl0 : 0 ≤ C.l0 := by rw [StepConst.l0]; positivity
  have hB := arccos_path hc fun s hs => by
    obtain ⟨h5, h6⟩ := h1 s hs
    refine (sq_lt_one_iff_abs_lt_one (c s)).1 ?_
    nlinarith
  have hm := (Path2.const (I := I) m₃).add ((hd.const_smul ρ).smul (Path2.e (Path2.lin (I := I) θ₀ τ)))
  obtain ⟨F1, F2, hF, hb, -⟩ := sideVal_path hC hm (Path2.lin (I := I) t₀ σ) hB
  refine ⟨F1, F2, hF.congr' fun s => rfl, fun s hs => (hb s).trans ?_⟩
  have e1 : ‖(0 : R2d) + ((ρ • d s) • τ • J (e (θ₀ + τ * s)) + (ρ • d1 s) • e (θ₀ + τ * s))‖ ^ 2 = d s ^ 2 + d1 s ^ 2 := by
    rw [zero_add, add_comm, smul_smul, norm_frame]
    simp only [smul_eq_mul]
    linear_combination (d1 s ^ 2 + d s ^ 2 * τ ^ 2) * hρ + d s ^ 2 * hτ
  have e2 : ‖(0 : R2d) + ((ρ • d s) • ((0 : ℝ) • J (e (θ₀ + τ * s)) - τ ^ 2 • e (θ₀ + τ * s)) + (2 * ρ • d1 s) • τ • J (e (θ₀ + τ * s)) +
      (ρ • d2 s) • e (θ₀ + τ * s))‖ ^ 2 = (d2 s - d s) ^ 2 + 4 * d1 s ^ 2 := by
    have e3 : (0 : R2d) + ((ρ • d s) • ((0 : ℝ) • J (e (θ₀ + τ * s)) - τ ^ 2 • e (θ₀ + τ * s)) + (2 * ρ • d1 s) • τ • J (e (θ₀ + τ * s)) +
        (ρ • d2 s) • e (θ₀ + τ * s)) = (ρ * (d2 s - d s)) • e (θ₀ + τ * s) + (2 * ρ * d1 s * τ) • J (e (θ₀ + τ * s)) := by
      rw [hτ]
      simp only [smul_eq_mul]
      module
    rw [e3, norm_frame]
    linear_combination ((d2 s - d s) ^ 2 + 4 * d1 s ^ 2 * τ ^ 2) * hρ + 4 * d1 s ^ 2 * hτ
  have key := cost_le hs0 hl0 n3 n4 n5 (h1 s hs).1 (h1 s hs).2 hc' (h2 s hs) (h3 s hs).1 (h3 s hs).2 (k1 s hs).1 (k1 s hs).2 (k2 s hs)
    (k3 s hs).1 (k3 s hs).2 e1 e2
  rw [hσ]
  exact key
theorem excess_path (s : ℝ) {I : Set ℝ} {c h c2 d k d2 : ℝ → ℝ} (hc : Path2 I c (fun a : ℝ => -h a) c2) (hd : Path2 I d (fun a : ℝ => -k a) d2)
    {c' H K D H' K' μ : ℝ} (h1 : ∀ a ∈ I, 0 ≤ c a ∧ c a ≤ c') (h2 : ∀ a ∈ I, 0 ≤ h a ∧ h a ≤ H) (h3 : ∀ a ∈ I, 0 ≤ c2 a ∧ c2 a ≤ K)
    (k1 : ∀ a ∈ I, 0 ≤ d a ∧ d a ≤ D) (k2 : ∀ a ∈ I, 0 ≤ k a ∧ k a ≤ H') (k3 : ∀ a ∈ I, 0 ≤ d2 a ∧ d2 a ≤ K')
    (hs : ∀ a ∈ I, 0 ≤ Real.sin (s + 2 * a)) (hμ : ∀ a ∈ I, μ ≤ Real.cos (s + 2 * a)) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun a : ℝ => 2 * (c a * d a * Real.sin (s + 2 * a)) - √3 / 4) F1 F2 ∧
      ∀ a ∈ I, F2 a ≤ 2 * (K * D + 2 * H * H' + c' * K') + 8 * (H * D + c' * H') * max 0 (-μ) := by
  have hp := (((hc.mul hd).mul (Path2.sin (Path2.lin (I := I) s 2))).const_smul 2).sub (Path2.const (I := I) (√3 / 4))
  refine ⟨_, _, hp.congr' fun a => rfl, fun a ha => ?_⟩
  obtain ⟨a1, a2⟩ := h1 a ha
  obtain ⟨a3, a4⟩ := h2 a ha
  obtain ⟨a5, a6⟩ := h3 a ha
  obtain ⟨b1, b2⟩ := k1 a ha
  obtain ⟨b3, b4⟩ := k2 a ha
  obtain ⟨b5, b6⟩ := k3 a ha
  have s0 := hs a ha
  have s1 := Real.sin_le_one (s + 2 * a)
  have hm : -Real.cos (s + 2 * a) ≤ max 0 (-μ) := (neg_le_neg (hμ a ha)).trans (le_max_right _ _)
  have hm0 : 0 ≤ max 0 (-μ) := le_max_left _ _
  simp only [smul_eq_mul]
  generalize Real.sin (s + 2 * a) = S at *
  generalize Real.cos (s + 2 * a) = X at *
  generalize max 0 (-μ) = Y at *
  have c0 := a1.trans a2
  have c1 := a3.trans a4
  have c2' := a5.trans a6
  have d0 := b1.trans b2
  have d1 := b3.trans b4
  have d2' := b5.trans b6
  have z1 : (c2 a * d a + 2 * h a * k a + c a * d2 a) * S ≤ (K * D + 2 * H * H' + c' * K') * 1 := by gcongr
  have z2 : (h a * d a + c a * k a) * -X ≤ (H * D + c' * H') * Y :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans (by gcongr)
  have z3 : 0 ≤ c a * d a * S := by positivity
  linarith
end
end E99Hoop.Sound.LineAH
end

section -- E99Hoop.Sound.TipBounds
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.TipH
noncomputable section
def Ip : Set ℝ := Set.Icc 0 (1 / 1000)
def kap (s : ℝ) : ℝ := Real.cos (π / 3 - s / 3) / Real.sin (π / 3 - s / 3)
def kap1 (s : ℝ) : ℝ := (1 + kap s ^ 2) / 3
def kap2 (s : ℝ) : ℝ := 2 / 3 * kap s * kap1 s
def hc (t s : ℝ) : ℝ := (Real.cos (s * t) + kap s * Real.sin (s * t)) / 2
def hc1 (t s : ℝ) : ℝ := (-(t * Real.sin (s * t)) + kap1 s * Real.sin (s * t) + kap s * t * Real.cos (s * t)) / 2
def hc2 (t s : ℝ) : ℝ :=
  (-(t ^ 2 * Real.cos (s * t)) + kap2 s * Real.sin (s * t) + 2 * kap1 s * t * Real.cos (s * t) - kap s * t ^ 2 * Real.sin (s * t)) / 2
theorem ang_bounds {s : ℝ} (hs : s ∈ Ip) : 0.8657 ≤ Real.sin (π / 3 - s / 3) ∧ Real.sin (π / 3 - s / 3) ≤ 0.86603 ∧
    0.5 ≤ Real.cos (π / 3 - s / 3) ∧ Real.cos (π / 3 - s / 3) ≤ 0.50029 := by
  obtain ⟨h0, h1⟩ := hs
  have x0 : 0 ≤ s / 3 := by linarith
  have x1 : s / 3 ≤ 1 / 3000 := by linarith
  have hpi := Real.pi_gt_three
  have a1 : 0 ≤ Real.sin (s / 3) := Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
  have a2 : Real.sin (s / 3) ≤ 1 / 3000 := (Real.sin_le x0).trans x1
  have a3 : Real.cos (s / 3) ≤ 1 := Real.cos_le_one _
  have a4 : 0.9999 ≤ Real.cos (s / 3) := by
    have := Real.one_sub_sq_div_two_le_cos (x := s / 3)
    nlinarith
  have r0 : (1.73205 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have r1 : √3 ≤ 1.732051 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have c0 : 0.5 ≤ Real.cos (π / 3 - s / 3) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ π / 3 - s / 3) (by linarith : π / 3 ≤ π) (by linarith)
    rw [Real.cos_pi_div_three] at h
    linarith
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  refine ⟨?_, ?_, c0, ?_⟩
  · nlinarith
  · nlinarith
  · rw [Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    nlinarith
theorem kap_bounds {s : ℝ} (hs : s ∈ Ip) : 0.577 ≤ kap s ∧ kap s ≤ 0.578 ∧ 0.4443 ≤ kap1 s ∧ kap1 s ≤ 0.4447 ∧ 0 ≤ kap2 s ∧ kap2 s ≤ 0.172 := by
  obtain ⟨h1, h2, h3, h4⟩ := ang_bounds hs
  have h5 : 0 < Real.sin (π / 3 - s / 3) := by linarith
  have k0 : 0.577 ≤ kap s := by
    rw [kap, le_div_iff₀ h5]
    linarith
  have k1 : kap s ≤ 0.578 := by
    rw [kap, div_le_iff₀ h5]
    linarith
  have k2 : 0.4443 ≤ kap1 s := by
    rw [kap1]
    nlinarith
  have k3 : kap1 s ≤ 0.4447 := by
    rw [kap1]
    nlinarith
  refine ⟨k0, k1, k2, k3, ?_, ?_⟩
  · rw [kap2]
    have : 0 ≤ kap s := by linarith
    have : 0 ≤ kap1 s := by linarith
    positivity
  · have := mul_le_mul k1 k3 (by linarith) (by norm_num)
    rw [kap2]
    linarith
theorem kap_path : Path2 Ip kap kap1 kap2 := by
  have h0 : ∀ s ∈ Ip, HasDerivAt kap (kap1 s) s := by
    intro s hs
    have h5 : Real.sin (π / 3 - s / 3) ≠ 0 := by
      have := (ang_bounds hs).1
      intro h
      rw [h] at this
      norm_num at this
    have ha : HasDerivAt (fun x : ℝ => π / 3 - x / 3) (-(1 / 3)) s := ((hasDerivAt_id s).div_const 3).const_sub (π / 3)
    refine (ha.cos.div ha.sin h5).congr_deriv ?_
    rw [kap1, kap]
    generalize Real.sin (π / 3 - s / 3) = S at *
    generalize Real.cos (π / 3 - s / 3) = X
    field_simp
    ring
  refine ⟨h0, fun s hs => ?_⟩
  refine ((((h0 s hs).pow 2).const_add 1).div_const 3).congr_deriv ?_
  rw [kap2]
  simp
  ring
theorem hc_path (t : ℝ) : Path2 Ip (hc t) (hc1 t) (hc2 t) := by
  have hu : Path2 Ip (fun s : ℝ => s * t) (fun _ : ℝ => t) (fun _ : ℝ => 0) := (Path2.lin 0 t).congr' fun s => by ring
  have h := (hu.cos.add (kap_path.mul hu.sin)).const_smul (1 / 2 : ℝ)
  refine (h.congr' fun s => ?_).congr_deriv (fun s => ?_) fun s => ?_
  · simp only [hc, smul_eq_mul]
    ring
  · simp only [hc1, smul_eq_mul]
    ring
  · simp only [hc2, smul_eq_mul]
    ring
theorem hc_eq {s : ℝ} (hs : s ∈ Ip) (t : ℝ) : circR (π / 3 - s / 3) * Real.sin (π / 3 - s / 3 + s * t) = hc t s := by
  have h5 : Real.sin (π / 3 - s / 3) ≠ 0 := by
    have := (ang_bounds hs).1
    intro h
    rw [h] at this
    norm_num at this
  rw [hc, kap, circR, Real.sin_add]
  generalize Real.sin (π / 3 - s / 3) = S at *
  generalize Real.cos (π / 3 - s / 3) = X
  field_simp
theorem alg1 {t S X k l : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (S0 : 0 ≤ S) (S3 : S ≤ 1 / 1000 * t) (X0 : 0.9999995 ≤ X) (X1 : X ≤ 1)
    (k0 : 0.577 ≤ k) (k1 : k ≤ 0.578) (l0 : 0.4443 ≤ l) (l1 : l ≤ 0.4447) :
    0.2879 * t ≤ (-(t * S) + l * S + k * t * X) / 2 ∧ (-(t * S) + l * S + k * t * X) / 2 ≤ 0.2893 * t := by
  have lS0 : 0 ≤ l * S := mul_nonneg (by linarith) S0
  have lS1 : l * S ≤ 0.4447 * S := mul_le_mul_of_nonneg_right l1 S0
  have tS0 : 0 ≤ t * S := mul_nonneg t0 S0
  have tS1 : t * S ≤ 1 * S := mul_le_mul_of_nonneg_right t1 S0
  have kX0 : 0.577 * 0.9999995 ≤ k * X := mul_le_mul k0 X0 (by norm_num) (by linarith)
  have kX1 : k * X ≤ 0.578 * 1 := mul_le_mul k1 X1 (by linarith) (by norm_num)
  have a0 := mul_le_mul_of_nonneg_right kX0 t0
  have a1 := mul_le_mul_of_nonneg_right kX1 t0
  rw [show k * t * X = k * X * t by ring]
  constructor <;> linarith
theorem alg2 {t S X k l m : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (S0 : 0 ≤ S) (S3 : S ≤ 1 / 1000 * t) (X0 : 0.9999995 ≤ X) (X1 : X ≤ 1)
    (k0 : 0.577 ≤ k) (k1 : k ≤ 0.578) (l0 : 0.4443 ≤ l) (l1 : l ≤ 0.4447) (m0 : 0 ≤ m) (m1 : m ≤ 0.172) :
    0.4442 * t - 0.5003 * t ^ 2 ≤ (-(t ^ 2 * X) + m * S + 2 * l * t * X - k * t ^ 2 * S) / 2 ∧
      (-(t ^ 2 * X) + m * S + 2 * l * t * X - k * t ^ 2 * S) / 2 ≤ 0.4449 * t - 0.4999 * t ^ 2 := by
  have tt : 0 ≤ t ^ 2 := sq_nonneg t
  have mS0 : 0 ≤ m * S := mul_nonneg m0 S0
  have mS1 : m * S ≤ 0.172 * S := mul_le_mul_of_nonneg_right m1 S0
  have lX0 : 0.4443 * 0.9999995 ≤ l * X := mul_le_mul l0 X0 (by norm_num) (by linarith)
  have lX1 : l * X ≤ 0.4447 * 1 := mul_le_mul l1 X1 (by linarith) (by norm_num)
  have a0 := mul_le_mul_of_nonneg_right lX0 t0
  have a1 := mul_le_mul_of_nonneg_right lX1 t0
  have b0 := mul_le_mul_of_nonneg_left X0 tt
  have b1 := mul_le_mul_of_nonneg_left X1 tt
  have kS0 : 0 ≤ k * S := mul_nonneg (by linarith) S0
  have kS1 : k * S ≤ 0.578 * (1 / 1000) := mul_le_mul k1 (by linarith) S0 (by norm_num)
  have d0 := mul_le_mul_of_nonneg_right kS0 tt
  have d1 := mul_le_mul_of_nonneg_right kS1 tt
  rw [show 2 * l * t * X = 2 * (l * X * t) by ring, show k * t ^ 2 * S = k * S * t ^ 2 by ring]
  constructor <;> linarith
theorem rate_bounds {s t : ℝ} (hs : s ∈ Ip) (t0 : 0 ≤ t) (t1 : t ≤ 1) : (0.5 ≤ hc t s ∧ hc t s ≤ 0.5003) ∧
    (0.2879 * t ≤ hc1 t s ∧ hc1 t s ≤ 0.2893 * t) ∧
      0.4442 * t - 0.5003 * t ^ 2 ≤ hc2 t s ∧ hc2 t s ≤ 0.4449 * t - 0.4999 * t ^ 2 := by
  obtain ⟨k0, k1, l0, l1, m0, m1⟩ := kap_bounds hs
  obtain ⟨s0, s1⟩ := hs
  have u0 : 0 ≤ s * t := mul_nonneg s0 t0
  have u1 : s * t ≤ 1 / 1000 * t := mul_le_mul_of_nonneg_right s1 t0
  have u2 : s * t ≤ 1 / 1000 := by linarith
  have hpi := Real.pi_gt_three
  have S0 : 0 ≤ Real.sin (s * t) := Real.sin_nonneg_of_nonneg_of_le_pi u0 (by linarith)
  have S1 : Real.sin (s * t) ≤ s * t := Real.sin_le u0
  have X1 : Real.cos (s * t) ≤ 1 := Real.cos_le_one _
  have X2 := Real.one_sub_sq_div_two_le_cos (x := s * t)
  have u3 : (s * t) ^ 2 ≤ 1 / 1000 * (s * t) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right u2 u0
  have X0 : 0.9999995 ≤ Real.cos (s * t) := by linarith
  have S2 : 0.99 * (s * t) ≤ Real.sin (s * t) := by
    rcases u0.eq_or_lt with h | h
    · rw [← h]
      simp
    · have h1 := Real.sin_gt_sub_cube h
      have h3 : (s * t) ^ 3 ≤ 1 / 100 * (s * t) := by
        calc (s * t) ^ 3 = (s * t) ^ 2 * (s * t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) u0
      linarith
  have S3 : Real.sin (s * t) ≤ 1 / 1000 * t := S1.trans u1
  refine ⟨?_, alg1 t0 t1 S0 S3 X0 X1 k0 k1 l0 l1, alg2 t0 t1 S0 S3 X0 X1 k0 k1 l0 l1 m0 m1⟩
  have kS0 : 0.577 * Real.sin (s * t) ≤ kap s * Real.sin (s * t) := mul_le_mul_of_nonneg_right k0 S0
  have kS1 : kap s * Real.sin (s * t) ≤ 0.578 * Real.sin (s * t) := mul_le_mul_of_nonneg_right k1 S0
  rw [hc]
  constructor <;> linarith
theorem hc_lt_one {s t : ℝ} (hs : s ∈ Ip) (t0 : 0 ≤ t) (t1 : t ≤ 1) : |hc t s| < 1 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := rate_bounds hs t0 t1
  rw [abs_lt]
  constructor <;> linarith
theorem arc_bounds {s t : ℝ} (hs : s ∈ Ip) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (-(hc1 t s / √(1 - hc t s ^ 2))) ^ 2 ≤ 0.1117 * t ^ 2 ∧
      |-((hc2 t s + hc t s * (hc1 t s ^ 2 / (1 - hc t s ^ 2))) / √(1 - hc t s ^ 2))| ≤ 0.52 * t - 0.51 * t ^ 2 + 0.002 := by
  obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, e0, e1⟩ := rate_bounds hs t0 t1
  generalize hc t s = c at *
  generalize hc1 t s = d at *
  generalize hc2 t s = f at *
  have q0 : 0.7496 ≤ 1 - c ^ 2 := by nlinarith
  have q1 : 1 - c ^ 2 ≤ 0.75 := by nlinarith
  have q : 0 < 1 - c ^ 2 := by linarith
  have r0 : 0.8657 ≤ √(1 - c ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have tt1 : t ^ 2 ≤ t := by nlinarith
  have dd1 : d ^ 2 ≤ (0.2893 * t) ^ 2 := pow_le_pow_left₀ (le_trans (by positivity) d0) d1 2
  have dd0 : (0.2879 * t) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) d0 2
  have b1 : d ^ 2 / (1 - c ^ 2) ≤ 0.1117 * t ^ 2 := by
    rw [div_le_iff₀ q]
    nlinarith [sq_nonneg t]
  have b0 : 0.1105 * t ^ 2 ≤ d ^ 2 / (1 - c ^ 2) := by
    rw [le_div_iff₀ q]
    nlinarith [sq_nonneg t]
  constructor
  · rw [neg_sq, div_pow, Real.sq_sqrt q.le]
    exact b1
  · generalize d ^ 2 / (1 - c ^ 2) = b at *
    generalize √(1 - c ^ 2) = r at *
    have hr : 0 < r := by linarith
    have tt := sq_nonneg t
    have hb : 0 ≤ b := le_trans (by positivity) b0
    have cb1 : c * b ≤ 0.5003 * (0.1117 * t ^ 2) := mul_le_mul c1 b1 hb (by norm_num)
    have cb0 : 0.5 * (0.1105 * t ^ 2) ≤ c * b := mul_le_mul c0 b0 (by positivity) (by linarith)
    have hT : 0 ≤ 0.52 * t - 0.51 * t ^ 2 + 0.002 := by linarith
    rw [abs_neg, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r0 hT)
    rw [abs_le]
    constructor <;> linarith
end
end E99Hoop.Sound.TipH
end
