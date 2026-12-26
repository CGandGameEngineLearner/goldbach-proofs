import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part051
import Conjectures.Erdos.P99.Part054
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part060
import Conjectures.Erdos.P99.Part061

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

section -- E99Hoop.Slim.W4.PackG
namespace E99Hoop.Slim.W4
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
set_option maxRecDepth 100000 in
def pn (n : ℕ) (w : ℕ → ℕ → ℤ) : ℤ := pz 1024 n fun j => pz 42 24 (w j)
set_option maxRecDepth 100000 in
theorem pn_congr {n : ℕ} {w w' : ℕ → ℕ → ℤ} (h : ∀ j < n, ∀ y < 24, w j y = w' j y) : pn n w = pn n w' := pz_congr fun j hj => pz_congr (h j hj)
set_option maxRecDepth 100000 in
theorem pn_add (n : ℕ) (w w' : ℕ → ℕ → ℤ) : pn n (fun j y => w j y + w' j y) = pn n w + pn n w' := by
  unfold pn; rw [← pz_add]; exact pz_congr fun j _ => pz_add _ _ _ _
set_option maxRecDepth 100000 in
theorem pn_sub (n : ℕ) (w w' : ℕ → ℕ → ℤ) : pn n (fun j y => w j y - w' j y) = pn n w - pn n w' := by
  unfold pn; rw [← pz_sub]; exact pz_congr fun j _ => pz_sub _ _ _ _
set_option maxRecDepth 100000 in
theorem pn_smul (n : ℕ) (a : ℤ) (w : ℕ → ℕ → ℤ) : pn n (fun j y => a * w j y) = a * pn n w := by
  unfold pn; rw [← pz_smul]; exact pz_congr fun j _ => pz_smul _ _ _ _
set_option maxRecDepth 100000 in
theorem pn_const (n : ℕ) (a : ℤ) : pn n (fun _ _ => a) = a * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
  have h : pn n (fun _ _ => a) = pz 1024 n (fun _ => a * ((rep 42 24 : ℕ) : ℤ)) := pz_congr fun j _ => pz_const (by norm_num) _ _
  rw [h, pz_const (by norm_num)]; ring
set_option maxRecDepth 100000 in
theorem rep42 : ((rep 42 24 : ℕ) : ℤ) * (2 ^ 42 - 1) = 2 ^ 1008 - 1 := rep_mul (w := 42) (by norm_num) 24
set_option maxRecDepth 100000 in
theorem rep1024 (n : ℕ) : ((rep 1024 n : ℕ) : ℤ) * (2 ^ 1024 - 1) = 2 ^ (1024 * n) - 1 := rep_mul (w := 1024) (by norm_num) n
set_option maxRecDepth 100000 in
theorem abs_block {w : ℕ → ℤ} (h : ∀ y < 24, |w y| < 2 ^ 42) : |pz 42 24 w| ≤ 2 ^ 1008 - 1 := by
  have h1 := abs_pz_le (w := 42) (by norm_num) (M := 2 ^ 42 - 1) fun y hy => Int.le_sub_one_of_lt (h y hy)
  have h2 : ((2 : ℤ) ^ 42 - 1) * (rep 42 24 : ℕ) = 2 ^ 1008 - 1 := by rw [← rep42]; ring
  linarith
set_option maxRecDepth 100000 in
theorem abs_pn {n : ℕ} {w : ℕ → ℕ → ℤ} (h : ∀ j < n, ∀ y < 24, |w j y| < 2 ^ 42) : |pn n w| < 2 ^ (1024 * n) := by
  have hb : ∀ j < n, |pz 42 24 (w j)| ≤ 2 ^ 1024 - 1 := fun j hj => by
    have h3 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (abs_block (h j hj)).trans (sub_le_sub_right h3 1)
  have h1 := abs_pz_le (w := 1024) (by norm_num) hb
  have h2 : ((2 : ℤ) ^ 1024 - 1) * (rep 1024 n : ℕ) = 2 ^ (1024 * n) - 1 := by rw [← rep1024]; ring
  show |pz 1024 n fun j => pz 42 24 (w j)| < _
  linarith
set_option maxRecDepth 100000 in
theorem cosC_ok : ∀ q < 4, (nthL (SI.mk false 0) cosC q).z = pz 42 24 (fun y => (cosF q y).z) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sinC_ok : ∀ q < 4, (nthL (SI.mk false 0) sinC q).z = pz 42 24 (fun y => (sinF false q y).z) := by decide +kernel
set_option maxRecDepth 100000 in
theorem pz_neg (w n : ℕ) (f : ℕ → ℤ) : pz w n (fun i => -f i) = -pz w n f := by simp only [pz, neg_mul, Finset.sum_neg_distrib]
set_option maxRecDepth 100000 in
theorem cN_z (t : Tn) (hq : t.q < 4) : (cN t).z = pz 42 24 (fun y => (fN t y).z) := by
  obtain ⟨k, cs, b, q⟩ := t
  cases b <;> cases cs
  · exact sinC_ok q hq
  · exact cosC_ok q hq
  · show (negS (nthL (SI.mk false 0) sinC q)).z = pz 42 24 (fun y => (negS (sinF false q y)).z)
    simp only [negS_z, pz_neg]; rw [sinC_ok q hq]
  · show (negS (nthL (SI.mk false 0) cosC q)).z = pz 42 24 (fun y => (negS (cosF q y)).z)
    simp only [negS_z, pz_neg]; rw [cosC_ok q hq]
set_option maxRecDepth 100000 in
theorem fN_le (t : Tn) (y : ℕ) : |(fN t y).z| ≤ 2 ^ 15 := by
  obtain ⟨k, cs, b, q⟩ := t
  cases b <;> cases cs
  · exact sinF_le _ _ _
  · exact cosF_le _ _
  · show |(negS (sinF false q y)).z| ≤ _; rw [negS_z, abs_neg]; exact sinF_le _ _ _
  · show |(negS (cosF q y)).z| ≤ _; rw [negS_z, abs_neg]; exact cosF_le _ _
set_option maxRecDepth 100000 in
theorem fN_flip (t : Tn) (y : ℕ) : (fN (flipT t) y).z = -(fN t y).z := by
  obtain ⟨k, cs, b, q⟩ := t
  cases b
  · show (negS _).z = _; rw [negS_z]; rfl
  · show _ = -(negS _).z; rw [negS_z, neg_neg]; rfl
set_option maxRecDepth 100000 in
theorem shl_z (s : SI) (e : ℕ) : (SI.mk s.ng (Nat.shiftLeft s.v e)).z = s.z * 2 ^ e := by
  rcases s with ⟨_ | _, v⟩ <;> simp [SI.z, Nat.shiftLeft_eq]
set_option maxRecDepth 100000 in
theorem teN_m (m0 : ℕ) (t : Tn) : (teN m0 t).m = Nat.shiftLeft m0 (Nat.mul 32 t.k) := by simp only [teN]
set_option maxRecDepth 100000 in
theorem teN_c (m0 : ℕ) (t : Tn) : (teN m0 t).c = SI.mk (cN t).ng (Nat.shiftLeft (cN t).v (Nat.sub 1024 (Nat.mul 32 t.k))) := by simp only [teN]
set_option maxRecDepth 100000 in
theorem land_slotN {n k x : ℕ} (hn : 0 < n) {u : ℕ → ℤ} (hx : IsPack 32 (32 * n) x u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 32) (hk : k < 32) :
    ((Nat.land x (Nat.shiftLeft (cmOf n).m0 (Nat.mul 32 k)) : ℕ) : ℤ) = 2 ^ (32 * k) * pz 1024 n (fun j => u (32 * j + k)) := by
  have e : Nat.land x (Nat.shiftLeft (cmOf n).m0 (Nat.mul 32 k)) = 2 ^ (32 * k) * ((x >>> (32 * k)) &&& ((2 ^ 32 - 1) * rep (32 * 32) n)) := by
    show x &&& ((4294967295 * repS 1024 n) <<< (32 * k)) = _
    rw [repS_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ (32 * k)), LPack.and_shift]
    norm_num
  have h2 := hx.drop h0 h1 k
  have h3 := h2.pick (k := 32) (s := 0) (m := 32) (c := n) (by norm_num) (by norm_num) (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega) (by norm_num)
    (fun i hi => by simpa using h1 (k + 32 * i) (by omega))
  rw [Nat.shiftRight_zero] at h3
  unfold IsPack at h3
  rw [e, Nat.cast_mul, h3, Nat.cast_pow, Nat.cast_ofNat, pz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show u (k + 32 * i) / 2 ^ 0 * _ = _
  rw [pow_zero, Int.ediv_one, add_comm k (32 * i)]
set_option maxRecDepth 100000 in
theorem te_valN {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (32 * n) x u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 32) {t : Tn}
    (hk : t.k < 32) (hq : t.q < 4) : ((Nat.land x (teN (cmOf n).m0 t).m : ℕ) : ℤ) * (teN (cmOf n).m0 t).c.z =
      2 ^ 1024 * pn n (fun j y => u (32 * j + t.k) * (fN t y).z) := by
  rw [teN_m, teN_c, land_slotN hn hx h0 h1 hk, shl_z, cN_z t hq, Nat.sub_eq, Nat.mul_eq]
  have h : pn n (fun j y => u (32 * j + t.k) * (fN t y).z) = pz 42 24 (fun y => (fN t y).z) * pz 1024 n (fun j => u (32 * j + t.k)) := by
    rw [← pz_smul]
    exact pz_congr fun j _ => by rw [pz_smul, mul_comm]
  rw [h, show (2 : ℤ) ^ 1024 = 2 ^ (32 * t.k) * 2 ^ (1024 - 32 * t.k) by rw [← pow_add]; congr 1; omega]
  ring
set_option maxRecDepth 100000 in
theorem te_leN {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (32 * n) x u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 23) {t : Tn}
    (hk : t.k < 32) (hq : t.q < 4) : Nat.land x (teN (cmOf n).m0 t).m * (teN (cmOf n).m0 t).c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := by
  have h := te_valN hn hx h0 (fun i hi => (h1 i hi).trans (by norm_num)) hk hq
  have h2 : (((Nat.land x (teN (cmOf n).m0 t).m * (teN (cmOf n).m0 t).c.v : ℕ)) : ℤ) = |((Nat.land x (teN (cmOf n).m0 t).m : ℕ) : ℤ) * (teN (cmOf n).m0 t).c.z| := by
    rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul]
  have hr : 2 ^ 38 * rep 42 24 ≤ 2 ^ 1005 := by decide +kernel
  have hr' : (2 : ℤ) ^ 38 * (rep 42 24 : ℕ) ≤ 2 ^ 1005 := by exact_mod_cast hr
  have h3 : |pn n (fun j y => u (32 * j + t.k) * (fN t y).z)| ≤ 2 ^ 1005 * (rep 1024 n : ℕ) := by
    refine abs_pz_le (w := 1024) (by norm_num) fun j hj => ?_
    have hj' : 32 * j + t.k < 32 * n := by omega
    refine (abs_pz_le (w := 42) (by norm_num) (M := 2 ^ 38) fun y _ => ?_).trans hr'
    rw [abs_mul, abs_of_nonneg (h0 _ hj')]
    calc u (32 * j + t.k) * |(fN t y).z| ≤ 2 ^ 23 * 2 ^ 15 := mul_le_mul (h1 _ hj').le (fN_le _ _) (abs_nonneg _) (by positivity)
      _ = 2 ^ 38 := by norm_num
  have h4 : (((Nat.land x (teN (cmOf n).m0 t).m * (teN (cmOf n).m0 t).c.v : ℕ)) : ℤ) ≤ ((2 ^ 1024 * (2 ^ 1005 * rep 1024 n) : ℕ) : ℤ) := by
    rw [h2, h, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 1024), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast h4
set_option maxRecDepth 100000 in
def rvN (d : ℕ → ℕ → ℤ) (T : List Tn) (j y : ℕ) : ℤ := (T.map fun t : Tn => d t.k j * (fN t y).z).sum
variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {T : List Tn}
set_option maxRecDepth 100000 in
theorem zb_pack (hn : 0 < n) : IsPack 32 (32 * n) (cmOf n).zb (fun D => if D % 32 < 30 then 2 ^ 22 else 0) := by
  have h1 := rep_pack (w := 32 * 32) (by norm_num) n
  have h2 := (const_pack (w := 32) (by norm_num) 30 4194304).pad (m := 32) (by norm_num)
  have h3 := h1.nest h2
  have e : (cmOf n).zb = rep (32 * 32) n * (4194304 * rep 32 30) := by
    show Nat.mul 4194304 (Nat.mul (repS 32 30) (repS 1024 n)) = _
    rw [repS_eq, repS_eq]; show 4194304 * (rep 32 30 * rep 1024 n) = rep 1024 n * (4194304 * rep 32 30); ring
  rw [e]
  refine h3.congr fun D _ => ?_
  simp only [one_mul]
  split_ifs <;> norm_num
set_option maxRecDepth 100000 in
theorem a0_val (n : ℕ) : ((cmOf n).a0 : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + (2 ^ 41 + 2 ^ 18) * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ))) := by
  have e : (cmOf n).a0 = (64 * 2 ^ (1024 * n) + 2199023517696 * (rep 42 24 * rep 1024 n)) * 2 ^ 1024 := by
    show Nat.shiftLeft (Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 2199023517696 (Nat.mul (repS 42 24) (repS 1024 n)))) 1024 = _
    rw [repS_eq, repS_eq]
    show ((64 * (1 <<< (1024 * n)) + 2199023517696 * (rep 42 24 * rep 1024 n)) <<< 1024 : ℕ) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  rw [e]
  generalize rep 42 24 = o
  generalize rep 1024 n = R
  generalize 1024 * n = m
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, mul_comm]
  norm_num
set_option maxRecDepth 100000 in
theorem a0_ge (n : ℕ) : 32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) ≤ (cmOf n).a0 := by
  have h1 := rep1024 n
  have hRp : (0 : ℤ) ≤ (rep 1024 n : ℕ) := Int.natCast_nonneg _
  have hop : (0 : ℤ) ≤ (rep 42 24 : ℕ) := Int.natCast_nonneg _
  have h2 := a0_val n
  have key : ((32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) : ℕ) : ℤ) ≤ ((cmOf n).a0 : ℤ) := by
    rw [h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    clear h2
    generalize ((rep 1024 n : ℕ) : ℤ) = R at *
    generalize ((rep 42 24 : ℕ) : ℤ) = o at *
    generalize (2 : ℤ) ^ (1024 * n) = U at *
    have h3 : (0 : ℤ) ≤ (2 ^ 41 + 2 ^ 18) * (o * R) := mul_nonneg (by norm_num) (mul_nonneg hop hRp)
    have h4 : (32 * 2 ^ 1005 : ℤ) ≤ 64 * (2 ^ 1024 - 1) := by
      have hp : (2 : ℤ) ^ 1005 * 2 ≤ 2 ^ 1024 := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hpos : (1 : ℤ) ≤ 2 ^ 1005 := one_le_pow₀ (by norm_num)
      have hsub : (2 : ℤ) ^ 1005 ≤ 2 ^ 1024 - 1 :=
        le_sub_iff_add_le.2 (((add_le_add (le_refl _) hpos).trans_eq (mul_two _).symm).trans hp)
      have h0 : (0 : ℤ) ≤ 2 ^ 1024 - 1 := (zero_le_one.trans hpos).trans hsub
      exact (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℤ) ≤ 32)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (32 : ℤ) ≤ 64) h0)
    have h5 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * (2 ^ 1024 - 1) * R := mul_le_mul_of_nonneg_right h4 hRp
    have h6 : 64 * ((2 : ℤ) ^ 1024 - 1) * R = 64 * (U - 1) := by rw [← h1]; ring
    have h7 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * U + (2 ^ 41 + 2 ^ 18) * (o * R) :=
      (h5.trans_eq h6).trans (by linarith only [h3])
    calc 32 * ((2 : ℤ) ^ 1024 * (2 ^ 1005 * R)) = 2 ^ 1024 * (32 * 2 ^ 1005 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (pow_nonneg (by norm_num) _)
  exact_mod_cast key
set_option maxRecDepth 100000 in
theorem pn_list (n : ℕ) (S : List Tn) (h : Tn → ℕ → ℕ → ℤ) : (S.map fun t => pn n (h t)).sum = pn n fun j y => (S.map fun t => h t j y).sum := by
  induction S with
  | nil => simp [pn, pz]
  | cons t S ih => simp only [List.map_cons, List.sum_cons]; rw [ih, ← pn_add]
set_option maxRecDepth 100000 in
theorem row_neg (hn : 0 < n) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    ((T.map flipT).map (teN (cmOf n).m0)).map (fun t => ((Nat.land (cmOf n).zb t.m : ℕ) : ℤ) * t.c.z) = T.map fun t => 2 ^ 1024 * pn n (fun _ y => -(2 ^ 22 * (fN t y).z)) := by
  have hzb := zb_pack hn
  have hzb0 : ∀ i < 32 * n, (0 : ℤ) ≤ (if i % 32 < 30 then 2 ^ 22 else 0) := fun i _ => by split_ifs <;> norm_num
  have hzb1 : ∀ i < 32 * n, (if i % 32 < 30 then (2 : ℤ) ^ 22 else 0) < 2 ^ 32 := fun i _ => by split_ifs <;> norm_num
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have hk' : (flipT t).k < 30 := hk t ht
  have h3 : ((Nat.land (cmOf n).zb (teN (cmOf n).m0 (flipT t)).m : ℕ) : ℤ) * (teN (cmOf n).m0 (flipT t)).c.z =
      2 ^ 1024 * pn n (fun j y => (if (32 * j + (flipT t).k) % 32 < 30 then 2 ^ 22 else 0) * (fN (flipT t) y).z) :=
    te_valN hn hzb hzb0 hzb1 (hk'.trans (by norm_num)) (hq t ht)
  have key : pn n (fun j y => (if (32 * j + (flipT t).k) % 32 < 30 then 2 ^ 22 else 0) * (fN (flipT t) y).z) = pn n (fun _ y => -(2 ^ 22 * (fN t y).z)) :=
    pn_congr fun j _ y _ => by rw [if_pos (by omega), fN_flip]; ring
  simp only [Function.comp_apply]
  rw [h3, key]
set_option maxRecDepth 100000 in
theorem row_pos (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    (T.map (teN (cmOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z) = T.map fun t => 2 ^ 1024 * pn n (fun j y => (d t.k j + 2 ^ 22) * (fN t y).z) := by
  rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have h3 := te_valN hn hZ hu0 (fun i hi => (hu1 i hi).trans (by norm_num)) ((hk t ht).trans (by norm_num)) (hq t ht)
  have key : pn n (fun j y => u (32 * j + t.k) * (fN t y).z) = pn n (fun j y => (d t.k j + 2 ^ 22) * (fN t y).z) :=
    pn_congr fun j hj y _ => by rw [hd _ (hk t ht) j hj]
  simp only [Function.comp_apply]
  rw [h3, key]
set_option maxRecDepth 100000 in
theorem row_acc (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30)
    (hq : ∀ t ∈ T, t.q < 4) : ((rowN (cmOf n) Z T : ℕ) : ℤ) = ((cmOf n).a0 : ℤ) + (((T.map flipT).map (teN (cmOf n).m0)).map (fun t => ((Nat.land (cmOf n).zb t.m : ℕ) : ℤ) * t.c.z)).sum +
      ((T.map (teN (cmOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z)).sum := by
  have hzb := zb_pack hn
  have hzb0 : ∀ i < 32 * n, (0 : ℤ) ≤ (if i % 32 < 30 then 2 ^ 22 else 0) := fun i _ => by split_ifs <;> norm_num
  have hzb1 : ∀ i < 32 * n, (if i % 32 < 30 then (2 : ℤ) ^ 22 else 0) < 2 ^ 23 := fun i _ => by split_ifs <;> norm_num
  have l1 : ∀ t ∈ (T.map flipT).map (teN (cmOf n).m0), Nat.land (cmOf n).zb t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact te_leN hn hzb hzb0 hzb1 (t := flipT s') ((hk s' hs').trans (by norm_num)) (hq s' hs')
  have l2 : ∀ t ∈ T.map (teN (cmOf n).m0), Nat.land Z t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_leN hn hZ hu0 hu1 ((hk s hs).trans (by norm_num)) (hq s hs)
  have hB32 := a0_ge n
  have e : rowN (cmOf n) Z T = accT Z (T.map (teN (cmOf n).m0)) (accT (cmOf n).zb ((T.map flipT).map (teN (cmOf n).m0)) (cmOf n).a0) := by
    unfold rowN
    rw [mapL_eq, mapL_eq, mapL_eq]
  have n1 : ((T.map flipT).map (teN (cmOf n).m0)).length = T.length := by rw [List.length_map, List.length_map]
  have n2 : (T.map (teN (cmOf n).m0)).length = T.length := List.length_map _
  rw [e]
  generalize 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) = B at l1 l2 hB32
  generalize (T.map flipT).map (teN (cmOf n).m0) = L1 at l1 n1 ⊢
  generalize T.map (teN (cmOf n).m0) = L2 at l2 n2 ⊢
  generalize (cmOf n).a0 = a0 at hB32 ⊢
  have h16 : T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
  have h1 := accT_int (Z := (cmOf n).zb) (B := B) L1 a0 l1 (by rw [n1]; omega)
  have h1' := h1.2
  rw [n1] at h1'
  have h2 := accT_int (Z := Z) (B := B) L2 (accT (cmOf n).zb L1 a0) l2 (by
    rw [n2]
    generalize accT (cmOf n).zb L1 a0 = acc1 at h1' ⊢
    generalize T.length * B = TB at h1' h16 ⊢
    omega)
  rw [h2.1, h1.1]
set_option maxRecDepth 100000 in
theorem rowN_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    ((rowN (cmOf n) Z T : ℕ) : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 18 + rvN d T j y)) := by
  have hc := pn_const n (2 ^ 41 + 2 ^ 18)
  have hsum : pn n (fun j y => (T.map fun t => -(2 ^ 22 * (fN t y).z)).sum) + pn n (fun j y => (T.map fun t => (d t.k j + 2 ^ 22) * (fN t y).z).sum) = pn n (rvN d T) := by
    rw [← pn_add]
    refine pn_congr fun j _ y _ => ?_
    rw [rvN, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    ring
  rw [row_acc hn hZ hu0 hu1 hT hk hq, a0_val, row_neg hn hk hq, row_pos hn hZ hu0 hu1 hd hk hq, list_mul_sum, list_mul_sum, pn_list, pn_list, pn_add, hc]
  generalize (2 : ℤ) ^ 1024 = Q
  linear_combination Q * hsum
set_option maxRecDepth 100000 in
theorem cut_blocks {n Y μ : ℕ} (hμ : μ < 2 ^ 1005) {B : ℕ → ℤ} (hY : IsPack 1024 n Y B) (h0 : ∀ j < n, 0 ≤ B j) (h1 : ∀ j < n, B j < 2 ^ 1024) :
    IsPack 1024 n ((Y >>> 19) &&& (μ * rep 1024 n)) (fun j => (((B j).toNat >>> 19 &&& μ : ℕ) : ℤ)) := by
  have hμ' : μ < 2 ^ 1024 := hμ.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hN := natsum_pack 1024 n fun j => (B j).toNat >>> 19 &&& μ
  have e : (Y >>> 19) &&& (μ * rep 1024 n) = ∑ i ∈ Finset.range n, ((B i).toNat >>> 19 &&& μ) * 2 ^ (1024 * i) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, natsum_bit (by norm_num) _ n (fun j _ => Nat.and_le_right.trans_lt hμ'),
      (const_pack (w := 1024) (by norm_num) n μ).testBit (by norm_num) (fun _ _ => Int.natCast_nonneg _) (fun _ _ => by exact_mod_cast hμ'), Nat.testBit_and,
      Nat.testBit_shiftRight, Int.toNat_natCast]
    by_cases hb : μ.testBit (i % 1024) = true
    · have hr : i % 1024 < 1005 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (hμ.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hb
        exact Bool.false_ne_true hb
      rw [hY.testBit (by norm_num) h0 h1, show (19 + i) / 1024 = i / 1024 by omega, show (19 + i) % 1024 = 19 + i % 1024 by omega, hb]
      simp only [Bool.and_true]
      generalize decide (i / 1024 < n) = p
      generalize (B (i / 1024)).toNat.testBit (19 + i % 1024) = q
      cases p <;> cases q <;> rfl
    · have hb' : μ.testBit (i % 1024) = false := by simpa using hb
      rw [hb']; simp only [Bool.and_false]
  rw [e]
  exact hN
set_option maxRecDepth 100000 in
theorem cutN_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℕ → ℤ} (hr : ∀ j < n, ∀ y < 24, |r j y| ≤ 2 ^ 40)
    (hx : (x : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 18 + r j y))) :
    ((cutN (cmOf n) g x : ℕ) : ℤ) = g * 2 ^ (1024 * n) + pn n (fun j y => (r j y + 2 ^ 18) / 2 ^ 19) := by
  set e : ℕ → ℕ → ℤ := fun j y => 2 ^ 41 + 2 ^ 18 + r j y with he
  have he0 : ∀ j < n, ∀ y < 24, 0 ≤ e j y ∧ e j y < 2 ^ 42 := fun j hj y hy => by
    have := abs_le.1 (hr j hj y hy)
    simp only [he]
    constructor <;> linarith [this.1, this.2]
  set B : ℕ → ℤ := fun j => if j < n then pz 42 24 (e j) else 64 with hB
  have hb0 : ∀ j < n, 0 ≤ pz 42 24 (e j) := fun j hj => Finset.sum_nonneg fun y hy => mul_nonneg (he0 j hj y (Finset.mem_range.1 hy)).1 (by positivity)
  have hb1 : ∀ j < n, pz 42 24 (e j) < 2 ^ 1024 := fun j hj => by
    have h1 := abs_block fun y hy => abs_lt.2 ⟨by linarith [(he0 j hj y hy).1], (he0 j hj y hy).2⟩
    have h2 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact lt_of_le_of_lt ((abs_le.1 h1).2.trans (sub_le_sub_right h2 1)) (sub_lt_self _ zero_lt_one)
  have hB0 : ∀ j < n + 1, 0 ≤ B j := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb0 j h
    · simp only [hB, if_neg h]; norm_num
  have hB1 : ∀ j < n + 1, B j < 2 ^ 1024 := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb1 j h
    · simp only [hB, if_neg h]; exact lt_of_lt_of_le (by norm_num : (64 : ℤ) < 2 ^ 7) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hY : pz 1024 (n + 1) B = 64 * 2 ^ (1024 * n) + pn n e := by
    rw [pz, Finset.sum_range_succ, ← pz, add_comm]
    congr 1
    · simp only [hB, lt_irrefl, if_false]
    · exact pz_congr fun j hj => by simp only [hB, if_pos hj]
  have hY0 : 0 ≤ pz 1024 (n + 1) B := Finset.sum_nonneg fun i hi => mul_nonneg (hB0 i (Finset.mem_range.1 hi)) (by positivity)
  obtain ⟨Y, hYn⟩ := Int.eq_ofNat_of_zero_le hY0
  have hxY : x = 2 ^ 1024 * Y := by
    have : (x : ℤ) = ((2 ^ 1024 * Y : ℕ) : ℤ) := by rw [hx, ← hY, hYn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast this
  have hYp : IsPack 1024 (n + 1) Y B := hYn.symm
  have hsh : x >>> 1043 = Y >>> 19 := by
    rw [hxY, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 1043 = 2 ^ 1024 * 2 ^ 19 by rw [← pow_add], Nat.mul_div_mul_left _ _ (by positivity)]
  have hu1 : rep 1024 (n + 1) = rep 1024 n + 2 ^ (1024 * n) := by
    have h1 := rep_pack (w := 1024) (by norm_num) (n + 1)
    have h2 := rep_pack (w := 1024) (by norm_num) n
    unfold IsPack at h1 h2
    have : ((rep 1024 (n + 1) : ℕ) : ℤ) = ((rep 1024 n + 2 ^ (1024 * n) : ℕ) : ℤ) := by
      rw [h1, Finset.sum_range_succ, ← h2]; push_cast; ring
    exact_mod_cast this
  have hml : (cmOf n).ml = 8388607 * rep 42 24 * rep 1024 (n + 1) := by
    show Nat.mul 8388607 (Nat.mul (repS 42 24) (Nat.add (repS 1024 n) (Nat.shiftLeft 1 (Nat.mul 1024 n)))) = _
    rw [repS_eq, repS_eq, hu1]
    show 8388607 * (rep 42 24 * (rep 1024 n + 1 <<< (1024 * n))) = _
    rw [Nat.shiftLeft_eq, one_mul]; ring
  have hm := cut_blocks (n := n + 1) (μ := 8388607 * rep 42 24) (by decide +kernel) hYp hB0 hB1
  have hbl : ∀ j < n, (((B j).toNat >>> 19 &&& (8388607 * rep 42 24) : ℕ) : ℤ) = pz 42 24 (fun y => e j y / 2 ^ 19) := fun j hj => by
    have hp : IsPack 42 24 (B j).toNat (e j) := by
      show (((B j).toNat : ℕ) : ℤ) = pz 42 24 (e j)
      rw [Int.toNat_of_nonneg (hB0 j (by omega))]; simp only [hB, if_pos hj]
    have h2 := hp.mask (s := 19) (m := 23) (by norm_num) (fun y hy => (he0 j hj y hy).1) (fun y hy => (he0 j hj y hy).2) (by norm_num) (fun y hy => (he0 j hj y hy).2)
    exact h2
  have hlast : (((B n).toNat >>> 19 &&& (8388607 * rep 42 24) : ℕ) : ℤ) = 0 := by
    have h64 : (B n).toNat = 64 := by simp only [hB, lt_irrefl, if_false]; rfl
    rw [h64, show 64 >>> 19 = 0 from rfl, Nat.zero_and]; rfl
  have hR := rep1024 n
  have hkf : (((cmOf n).kf g : ℕ) : ℤ) = g * 2 ^ (1024 * n) - 2 ^ 22 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
    have e1 : (cmOf n).kf g = g * 2 ^ (1024 * n) - 4194304 * (rep 42 24 * rep 1024 n) := by
      show Nat.sub (Nat.mul g (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 4194304 (Nat.mul (repS 42 24) (repS 1024 n))) = _
      rw [repS_eq, repS_eq]
      show g * (1 <<< (1024 * n)) - 4194304 * (rep 42 24 * rep 1024 n) = _
      rw [Nat.shiftLeft_eq, one_mul]
    have hle : 4194304 * (rep 42 24 * rep 1024 n) ≤ g * 2 ^ (1024 * n) := by
      have hr : 4194304 * rep 42 24 ≤ 2 ^ 1024 - 1 := by decide +kernel
      have h3 : ((4194304 * (rep 42 24 * rep 1024 n) : ℕ) : ℤ) ≤ ((g * 2 ^ (1024 * n) : ℕ) : ℤ) := by
        have h4 : ((4194304 * rep 42 24 : ℕ) : ℤ) ≤ 2 ^ 1024 - 1 := by
          have := (Nat.cast_le (α := ℤ)).2 hr
          rw [Nat.cast_sub (Nat.one_le_two_pow)] at this
          exact_mod_cast this
        have h5 : ((4194304 * rep 42 24 : ℕ) : ℤ) * (rep 1024 n : ℕ) ≤ (2 ^ 1024 - 1) * (rep 1024 n : ℕ) := mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg _)
        have h6 : (2 : ℤ) ^ (1024 * n) ≤ g * 2 ^ (1024 * n) :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast hg)
        have h7 : ((2 : ℤ) ^ 1024 - 1) * (rep 1024 n : ℕ) = 2 ^ (1024 * n) - 1 := by rw [← hR]; ring
        push_cast at h5 ⊢
        linarith
      exact_mod_cast h3
    rw [e1, Nat.cast_sub hle]
    push_cast; ring
  have e1 : cutN (cmOf n) g x = ((Y >>> 19) &&& (8388607 * rep 42 24 * rep 1024 (n + 1))) + (cmOf n).kf g := by
    show ((x >>> 1043) &&& (cmOf n).ml) + (cmOf n).kf g = _
    rw [hsh, hml]
  have hc := pn_const n (2 ^ 22)
  unfold IsPack at hm
  rw [e1, Nat.cast_add, hkf, hm, Finset.sum_range_succ]
  beta_reduce
  rw [hlast, zero_mul, add_zero]
  have e2 : ∑ j ∈ Finset.range n, (((B j).toNat >>> 19 &&& (8388607 * rep 42 24) : ℕ) : ℤ) * 2 ^ (1024 * j) = pn n (fun j y => e j y / 2 ^ 19) :=
    Finset.sum_congr rfl fun j hj => by rw [hbl j (Finset.mem_range.1 hj)]
  have e3 : pn n (fun j y => e j y / 2 ^ 19) = pn n (fun j y => (r j y + 2 ^ 18) / 2 ^ 19) + pn n (fun _ _ => 2 ^ 22) := by
    rw [← pn_add]
    refine pn_congr fun j hj y hy => ?_
    simp only [he]
    rw [show (2 : ℤ) ^ 41 + 2 ^ 18 + r j y = r j y + 2 ^ 18 + 2 ^ 22 * 2 ^ 19 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
  rw [e2, e3, hc]
  ring
end E99Hoop.Slim.W4
end

section -- E99Hoop.Slim.S02.KMain
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert
noncomputable section
variable {K : List ℕ} {s : List ℤ} {Q : Par} {k : CP}
theorem F_pos' (h : GoodF Q k) : 0 < k.F := by have := h.h9; omega
theorem m_sX (h : GoodF Q k) : Q.sX + k.sm = k.sg + Q.se := by have := h.good.sX_add; have := h.h3; omega
theorem m_cut (h : GoodF Q k) {g1 g2 e1 e2 : ℤ} {G1 G2 E1 E2 : ℝ} (hg1 : |(g1 : ℝ) - 2 ^ k.sg * G1| ≤ 2 ^ k.sg / 2 ^ k.sm / 16)
    (hg2 : |(g2 : ℝ) - 2 ^ k.sg * G2| ≤ 2 ^ k.sg / 2 ^ k.sm / 16) (hG1 : |G1| ≤ 27 / 20 * 2 ^ Q.L / 16) (hG2 : |G2| ≤ 27 / 20 * 2 ^ Q.L / 16)
    (he1 : |(e1 : ℝ) - 2 ^ Q.se * E1| ≤ 1281) (he2 : |(e2 : ℝ) - 2 ^ Q.se * E2| ≤ 1281) (hE1 : |E1| ≤ 2) (hE2 : |E2| ≤ 2) :
    |(((g1 * e1 + g2 * e2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX : ℤ) : ℝ) - 2 ^ k.sm * (G1 * E1 + G2 * E2)| ≤ 1 := by
  have f := Tab.floor_err (g1 * e1 + g2 * e2) (k := Q.sX) (by have := h.good.sX_lo; omega)
  have eX : (2 : ℝ) ^ Q.sX * 2 ^ k.sm = 2 ^ k.sg * 2 ^ Q.se := by rw [← pow_add, ← pow_add, m_sX h]
  have sM : (2 : ℝ) ^ k.sm * 2 ^ Q.L * 4096 ≤ 2 ^ Q.se := by
    calc (2 : ℝ) ^ k.sm * 2 ^ Q.L * 4096 = 2 ^ (k.sm + Q.L + 12) := by rw [pow_add, pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h.h5
  have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ k.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
  have L1 : (1 : ℝ) ≤ 2 ^ Q.L := one_le_pow₀ (by norm_num)
  have A0 : (0 : ℝ) < 2 ^ k.sg := by positivity
  have X0 : (0 : ℝ) < 2 ^ Q.sX := by positivity
  generalize (2 : ℝ) ^ k.sg = A at *
  generalize (2 : ℝ) ^ Q.se = S at *
  generalize (2 : ℝ) ^ k.sm = M at *
  generalize (2 : ℝ) ^ Q.L = Λ at *
  generalize (2 : ℝ) ^ Q.sX = X at *
  have M0 : 0 < M := by linarith [show (0 : ℝ) < 2 ^ 20 by positivity]
  have S1 : 4096 * 2 ^ 20 ≤ S := by nlinarith
  have key : ∀ {g e : ℤ} {G E : ℝ}, |(g : ℝ) - A * G| ≤ A / M / 16 → |G| ≤ 27 / 20 * Λ / 16 → |(e : ℝ) - S * E| ≤ 1281 → |E| ≤ 2 →
      |(g : ℝ) * e - A * S * (G * E)| ≤ 3 / 16 * X := by
    intro g e G E a b c d
    have e1 : |(e : ℝ)| ≤ 2 * S + 1281 := by
      have h1 := abs_add_le ((e : ℝ) - S * E) (S * E)
      rw [sub_add_cancel, abs_mul, abs_of_pos (by linarith : 0 < S)] at h1
      nlinarith
    have hX : X = A * S / M := by rw [eq_div_iff M0.ne', eX]
    rw [show (g : ℝ) * e - A * S * (G * E) = (g - A * G) * e + A * G * (e - S * E) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos A0]
    have h1 := mul_le_mul a e1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left b A0.le) c (abs_nonneg _) (by positivity)
    have h3 : 3 / 16 * X - (A / M / 16 * (2 * S + 1281) + A * (27 / 20 * Λ / 16) * 1281) = A / M * (S / 16 - 1281 / 16 - 27 / 320 * 1281 * (M * Λ)) := by
      rw [hX]; field_simp; ring
    have h4 : 0 ≤ A / M * (S / 16 - 1281 / 16 - 27 / 320 * 1281 * (M * Λ)) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have k1 := key hg1 hG1 he1 hE1
  have k2 := key hg2 hG2 he2 hE2
  have h5 : |((g1 * e1 + g2 * e2 : ℤ) : ℝ) / X - M * (G1 * E1 + G2 * E2)| ≤ 3 / 8 := by
    rw [show ((g1 * e1 + g2 * e2 : ℤ) : ℝ) / X - M * (G1 * E1 + G2 * E2) = (((g1 : ℝ) * e1 - A * S * (G1 * E1)) + ((g2 : ℝ) * e2 - A * S * (G2 * E2))) / X by
      rw [← eX]; push_cast; field_simp; ring, abs_div, abs_of_pos X0, div_le_iff₀ X0]
    linarith [abs_add_le ((g1 : ℝ) * e1 - A * S * (G1 * E1)) ((g2 : ℝ) * e2 - A * S * (G2 * E2))]
  have h6 := abs_sub_le _ _ _ |>.trans (add_le_add f h5)
  linarith
theorem m_zero (h : GoodF Q k) {g1 g2 e1 e2 : ℤ} (hg1 : 2 * |g1| ≤ 3 * 2 ^ Q.sm) (hg2 : 2 * |g2| ≤ 3 * 2 ^ Q.sm) (he1 : |e1| ≤ 1281) (he2 : |e2| ≤ 1281) :
    (g1 * e1 + g2 * e2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX = 0 := by
  have hX := h.good.sX_add
  have h8 := h.h8
  have e : (2 : ℤ) ^ Q.sX = 2 * 2 ^ (Q.sX - 1) := pow_pred (by omega)
  have b : (3843 : ℤ) * 2 ^ Q.sm < 2 ^ (Q.sX - 1) := by
    calc (3843 : ℤ) * 2 ^ Q.sm < 2 ^ 13 * 2 ^ Q.sm := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ (13 + Q.sm) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have key : ∀ {g e : ℤ}, 2 * |g| ≤ 3 * 2 ^ Q.sm → |e| ≤ 1281 → 2 * |g * e| ≤ 3843 * 2 ^ Q.sm := fun {g e} a b => by
    rw [abs_mul]; nlinarith [abs_nonneg g, abs_nonneg e]
  have k1 := key hg1 he1
  have k2 := key hg2 he2
  have k3 := abs_le.1 (abs_add_le (g1 * e1) (g2 * e2) |>.trans (by linarith : _ ≤ (3843 : ℤ) * 2 ^ Q.sm))
  exact Int.ediv_eq_zero_of_lt (by linarith [k3.1]) (by rw [e]; linarith [k3.2])
theorem m_n (h : GoodF Q k) : Q.n / 6 * 6 = Q.n := Nat.div_mul_cancel h.six
theorem m_sin (h : GoodF Q k) {r j : ℕ} (hx : ¬Q.mm * (Q.n / 6) ∣ r + Q.mm * j) : Real.sin (3 * nodeB Q r j) ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 h0
  have e1 : Q.nn = 6 * (Q.mm * (Q.n / 6)) := by rw [h.good.nn_eq]; nth_rewrite 1 [← m_n h]; ring
  have p0 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
  have e2 : (Q.nn : ℝ) = 6 * ((Q.mm * (Q.n / 6) : ℕ) : ℝ) := by exact_mod_cast e1
  refine hx (Int.natCast_dvd_natCast.1 ⟨z, ?_⟩)
  have h3 : (z : ℝ) * Q.nn = 6 * ((r + Q.mm * j : ℕ) : ℝ) := by
    unfold nodeB at hz
    have := Real.pi_ne_zero
    field_simp at hz
    linarith
  rw [e2] at h3
  have h4 : ((r + Q.mm * j : ℕ) : ℝ) = ((Q.mm * (Q.n / 6) : ℕ) : ℝ) * z := by linarith
  exact Int.cast_injective (α := ℝ) (by rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; exact h4)
theorem m_pole (h : GoodF Q k) (a : ℕ) : nodeB Q 0 (Q.n / 6 * a) = π / 3 * a := by
  have p0 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
  have e1 : 6 * (0 + Q.mm * (Q.n / 6 * a)) = Q.nn * a := by rw [h.good.nn_eq]; nth_rewrite 2 [← m_n h]; ring
  have e2 : 6 * ((0 + Q.mm * (Q.n / 6 * a) : ℕ) : ℝ) = Q.nn * a := by exact_mod_cast e1
  unfold nodeB
  rw [div_eq_iff p0.ne']
  linear_combination π / 3 * e2
theorem m_sparse {F h : ℕ} (hF : 0 < F) (hh : 0 < h) : IsPack F (h * 6) (rep (F * h) 6) (fun j => if j % h = 0 then 1 else 0) := by
  have h1 : IsPack F h 1 (fun j => if j = 0 then 1 else 0) := by simp [IsPack, hh]
  have h2 := IsPack.nest (rep_pack (w := h * F) (by positivity) 6) h1
  rw [mul_one, mul_comm h F] at h2
  exact h2.congr fun i _ => by simp
theorem m_row (h : GoodF Q k) (hsX : k.sm ≤ Q.sx) {r : ℕ} {w : IntWave} {x : ℤ} {l : List ℕ} {v u : ℕ → ℤ} (hj : IsPack k.F Q.n (join Q k l) (fun j => v j + Q.bX))
    (hp : r = 0 → IsPack k.F (Q.n / 6 * 6) (poleR K k (Q.n / 6) w x) (fun j => if j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) + 2 ^ k.sm else 0))
    (hv : ∀ j < Q.n, -2 ^ k.sm ≤ v j + if r = 0 ∧ j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) else 0) :
    IsPack k.F Q.n (rowO K Q k (Q.n / 6) r w x l) (fun j => (v j + if r = 0 ∧ j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) else 0) + 2 ^ k.sm) := by
  have hF : 0 < k.F := by have := h.h9; omega
  have hh : 0 < Q.n / 6 := by have := m_n h; have := h.good.n_pos; omega
  have hb : 2 ^ k.sm ≤ Q.bX := Nat.pow_le_pow_right (by norm_num) (hsX.trans h.good.bx_sx)
  have c1 : IsPack k.F Q.n ((Q.bX - 2 ^ k.sm) * rep k.F (Q.n / 6 * 6)) (fun _ => (Q.bX : ℤ) - 2 ^ k.sm) := by
    rw [m_n h]
    exact (const_pack hF Q.n (Q.bX - 2 ^ k.sm)).congr fun _ _ => by push_cast [Nat.cast_sub hb]; ring
  cases r with
  | zero =>
    have s1 := (m_sparse hF hh).smul (2 ^ k.sm)
    have s2 := hp rfl
    rw [m_n h] at s1 s2
    refine IsPack.congr (x := rowO K Q k (Q.n / 6) 0 w x l) ((hj.add s2).sub (c1.add s1) fun j hj' => ?_) fun j hj' => ?_
    · have := hv j hj'
      by_cases c : j % (Q.n / 6) = 0 <;> simp only [c, true_and, if_true, if_false] at this ⊢ <;> push_cast <;> linarith
    · by_cases c : j % (Q.n / 6) = 0 <;> simp only [c, true_and, if_true, if_false] <;> push_cast <;> ring
  | succ r =>
    refine IsPack.congr (x := rowO K Q k (Q.n / 6) (r + 1) w x l) (hj.sub c1 fun j hj' => ?_) fun j hj' => ?_
    · have := hv j hj'
      simp only [Nat.succ_ne_zero, false_and, if_false] at this
      linarith
    · simp only [Nat.succ_ne_zero, false_and, if_false]
      ring
theorem m_wave (h : GoodF Q k) (hsm : k.sm ≤ 62) {r : ℕ} (hr : r < Q.mm) {w : IntWave} (hw : WOK K s w) (hG : ∀ β : ℝ, ‖gw (S04.chg s w.toCoef) β‖ ≤ 3 / 10) {es : List Pr} {e : ℕ → ℤ × ℤ}
    (hes : es.length = Q.nc ∧ ∀ z < Q.nc, IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).re (fun l => (e (Q.c * z + l)).1 + 2 ^ (Q.se + 1)) ∧
      IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).im (fun l => (e (Q.c * z + l)).2 + 2 ^ (Q.se + 1)))
    (he : ∀ j < Q.n, 16 * |(e j).1| ≤ 17 * 2 ^ Q.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ Q.se)
    (hd : ∀ j < Q.n, |((e j).1 : ℝ) - 2 ^ Q.se * Real.cos (phase 1 (nodeB Q r j) w.p.natAbs (wv w))| ≤ 1281 ∧
      |((e j).2 : ℝ) - 2 ^ Q.se * Real.sin (phase 1 (nodeB Q r j) w.p.natAbs (wv w))| ≤ 1281) :
    ∃ td : ℕ → ℤ × ℤ, (IsPack k.F Q.n (waveF K Q k (Q.n / 6) r (baseQ Q k r) w es).re (fun j => (td j).1 + 2 ^ k.sm) ∧
        IsPack k.F Q.n (waveF K Q k (Q.n / 6) r (baseQ Q k r) w es).im (fun j => (td j).2 + 2 ^ k.sm)) ∧
      ∀ j < Q.n, |((td j).1 : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).re| ≤ 1 ∧ |((td j).2 : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).im| ≤ 1 := by
  have hh : 0 < Q.n / 6 := by have := m_n h; have := h.good.n_pos; omega
  obtain ⟨g1, p1, q1⟩ := rowG_spec h hr hw (f := fI) hw.sI
  obtain ⟨g2, p2, q2⟩ := rowG_spec h hr hw (f := fN) hw.sN
  obtain ⟨j1, j2⟩ := join_spec h (G := ⟨rowG Q k (Q.n / 6) (baseQ Q k r) (coefs fI w) (mu K k w), rowG Q k (Q.n / 6) (baseQ Q k r) (coefs fN w) (mu K k w)⟩)
    (fun j hj => ⟨(q1 j hj).1, (q2 j hj).1⟩) p1 p2 hes he
  obtain ⟨u1, P1, U1⟩ := poleR_spec (h := Q.n / 6) hh (F_pos' h) hsm hw (x := w.c.1) fun a ha => by
    have h1 := (Complex.abs_re_le_norm _).trans (hG (π / 3 * a)); rw [(gw_pole hw ha).1] at h1; simp at h1; linarith
  obtain ⟨u2, P2, U2⟩ := poleR_spec (h := Q.n / 6) hh (F_pos' h) hsm hw (x := w.c.2) fun a ha => by
    have h1 := (Complex.abs_im_le_norm _).trans (hG (π / 3 * a)); rw [(gw_pole hw ha).1] at h1; simp at h1; linarith
  set v1 : ℕ → ℤ := fun j => (g1 j * ((e j).1 - 2 ^ Q.se) - g2 j * (e j).2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX with hv1
  set v2 : ℕ → ℤ := fun j => (g1 j * (e j).2 + g2 j * ((e j).1 - 2 ^ Q.se) + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX with hv2
  have all : ∀ j < Q.n, |((v1 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u1 (j / (Q.n / 6)) else 0 : ℤ) : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).re| ≤ 1 ∧
      |((v2 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u2 (j / (Q.n / 6)) else 0 : ℤ) : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).im| ≤ 1 := by
    intro j hj
    obtain ⟨d1, d2⟩ := hd j hj
    obtain ⟨m1, a1, b1⟩ := q1 j hj
    obtain ⟨m2, a2, b2⟩ := q2 j hj
    have e1 : ∀ φ : ℝ, |((e j).1 : ℝ) - 2 ^ Q.se * Real.cos φ| ≤ 1281 → |(((e j).1 - 2 ^ Q.se : ℤ) : ℝ) - 2 ^ Q.se * (Real.cos φ - 1)| ≤ 1281 := fun φ hφ => by
      refine le_of_eq_of_le (congrArg _ ?_) hφ; push_cast; ring
    by_cases c : r = 0 ∧ j % (Q.n / 6) = 0
    · obtain ⟨rfl, c0⟩ := c
      have hja : Q.n / 6 * (j / (Q.n / 6)) = j := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero c0)
      have ha : j / (Q.n / 6) < 6 := (Nat.div_lt_iff_lt_mul hh).2 (by have := m_n h; omega)
      rw [if_pos ⟨rfl, c0⟩, if_pos ⟨rfl, c0⟩]
      generalize j / (Q.n / 6) = a at *
      rw [← hja, m_pole h] at d1 d2 ⊢
      obtain ⟨V, one⟩ := gw_pole hw ha
      have o1 : Real.cos (phase 1 (π / 3 * a) w.p.natAbs (wv w)) = 1 := by rw [← Complex.exp_ofReal_mul_I_re, one, Complex.one_re]
      have o2 : Real.sin (phase 1 (π / 3 * a) w.p.natAbs (wv w)) = 0 := by rw [← Complex.exp_ofReal_mul_I_im, one, Complex.one_im]
      rw [hja] at d1 d2 ⊢
      rw [o1, mul_one] at d1
      rw [o2, mul_zero, sub_zero] at d2
      have d1' : |(e j).1 - 2 ^ Q.se| ≤ 1281 := by exact_mod_cast d1
      have d2' : |(e j).2| ≤ 1281 := by exact_mod_cast d2
      have z1 : v1 j = 0 := by
        have := m_zero h (g1 := g1 j) (g2 := -g2 j) m1 (by rwa [abs_neg]) d1' d2'
        rw [hv1]; simpa only [neg_mul, ← sub_eq_add_neg] using this
      have z2 : v2 j = 0 := m_zero h m1 m2 d2' d1'
      rw [z1, z2, zero_add, zero_add, V]
      simpa using And.intro (U1 a ha) (U2 a ha)
    · rw [if_neg c, if_neg c, add_zero, add_zero]
      have hs : Real.sin (3 * nodeB Q r j) ≠ 0 := m_sin h fun hdv => c <| by
        have h1 : r = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_left (Dvd.intro _ rfl)).1 (dvd_trans (Dvd.intro _ rfl) hdv)) hr
        subst h1
        rw [zero_add] at hdv
        exact ⟨rfl, Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left h.good.mm_pos hdv)⟩
      set φ : ℝ := phase 1 (nodeB Q r j) w.p.natAbs (wv w) with hφ
      have s1 : |Real.cos φ - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]
      have s2 : |Real.sin φ| ≤ 2 := (Real.abs_sin_le_one φ).trans (by norm_num)
      rw [gw_wave hw hs, ← hφ]
      constructor
      · have := m_cut h (g1 := g1 j) (g2 := -g2 j) (G2 := -gpart K fN w (nodeB Q r j)) a1
          (by rw [← abs_neg]; refine le_of_eq_of_le (congrArg _ ?_) a2; push_cast; ring) b1 (by rwa [abs_neg]) (e1 φ d1) d2 s1 s2
        refine le_of_eq_of_le (congrArg _ (congrArg₂ _ ?_ ?_)) this
        · rw [hv1]; simp only [neg_mul, ← sub_eq_add_neg]
        · congr 1
          simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          ring
      · have := m_cut h (g1 := g1 j) (g2 := g2 j) a1 a2 b1 b2 d2 (e1 φ d1) s2 s1
        refine le_of_eq_of_le (congrArg _ (congrArg₂ _ rfl ?_)) this
        congr 1
        simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        ring
  have lo : ∀ (z : ℤ) (y : ℝ), |(z : ℝ) - 2 ^ k.sm * y| ≤ 1 → |y| ≤ 3 / 10 → -2 ^ k.sm ≤ z := by
    intro z y h1 h2
    have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ k.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
    have h3 : (-2 ^ k.sm : ℝ) ≤ z := by nlinarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
    exact_mod_cast h3
  refine ⟨fun j => (v1 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u1 (j / (Q.n / 6)) else 0, v2 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u2 (j / (Q.n / 6)) else 0), ⟨?_, ?_⟩, all⟩
  · exact m_row h h.h11 j1 (fun _ => P1) fun j hj => lo _ _ (all j hj).1 ((Complex.abs_re_le_norm _).trans (hG _))
  · exact m_row h h.h11 j2 (fun _ => P2) fun j hj => lo _ _ (all j hj).2 ((Complex.abs_im_le_norm _).trans (hG _))
theorem getD_mem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem l d hi]
  exact List.getElem_mem hi
def iw0 : IntWave := ⟨0, 0, (0, 0), [], []⟩
theorem re_im_le (z : ℂ) : |z.re| + |z.im| ≤ 3 / 2 * ‖z‖ := by
  have h1 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (|z.re| - |z.im|)]
def GB (s : List ℤ) (T : List IntWave) : Prop := ∀ (β : ℝ) (p i : ℕ), p < 5 → i < ((groupsI T).getD p []).length →
  ‖gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) β‖ ≤ 3 / 10
theorem k_num (s : List ℤ) (T : List IntWave) {p : ℕ} : waveNum (wavesOf (groupsC s T)) p = ((groupsI T).getD p []).length := by
  unfold waveNum wavesOf
  have h : ∀ (Ws : List (List WaveCoef)) (f : WaveCoef → PairCert.Wave), ((Ws.map fun g : List WaveCoef => g.map f).getD p []).length = (Ws.getD p []).length := by
    intro Ws f
    have := List.getD_map Ws [] (n := p) (fun g : List WaveCoef => g.map f)
    rw [List.map_nil] at this
    rw [this, List.length_map]
  rw [h, groupsC_getD, List.length_map]
theorem k_at (s : List ℤ) (T : List IntWave) {p i : ℕ} (hi : i < ((groupsI T).getD p []).length) :
    waveAt (groupsC s T) p i = S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef := by
  unfold waveAt
  rw [groupsC_getD, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
theorem k_GB {T : List IntWave} (h : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) : GB s T := by
  intro β p i hp hi
  refine le_trans (List.single_le_sum (fun x hx => ?_) _ ?_) (h β)
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _
  · rw [groupsC_flatten, List.map_map]
    refine List.mem_map.2 ⟨((groupsI T).getD p []).getD i iw0, ?_, rfl⟩
    exact List.mem_flatten.2 ⟨_, getD_mem _ [] (by simpa [groupsI] using hp), getD_mem _ iw0 hi⟩
theorem m_ang (h : GoodF Q k) (r j : ℕ) : 2 * π * j / Q.n + ang (r * 2 ^ (20 - Q.L)) = nodeB Q r j := by
  have e1 : (2 : ℝ) ^ (20 - Q.L) * 2 ^ Q.L = 2 ^ 20 := by rw [← pow_add]; congr 1; have := h.L_hi; omega
  have e2 : (Q.nn : ℝ) = 12 * 2 ^ Q.L := by unfold Par.nn; push_cast; ring
  have e3 : (Q.nn : ℝ) = Q.mm * Q.n := by exact_mod_cast h.good.nn_eq
  have n0 : (0 : ℝ) < Q.n := by exact_mod_cast h.good.n_pos
  have m0 : (0 : ℝ) < Q.mm := by exact_mod_cast h.good.mm_pos
  have h1 : 2 * π * j / Q.n = 2 * π * (Q.mm * j) / Q.nn := by rw [e3]; field_simp
  have h2 : ang (r * 2 ^ (20 - Q.L)) = 2 * π * r / Q.nn := by unfold ang; rw [e2, ← e1]; push_cast; field_simp; ring
  rw [h1, h2, nodeB]
  push_cast
  ring
theorem m_circ (G : Glob) (gs : List (List IntWave)) : circK K Q k G gs = mapL (classF K Q k G gs (coR Q k) (siR Q k) Q.nn Q.mm (Q.n / 6)) (iota 0 Q.mm) := rfl
theorem circK_ok {T : List IntWave} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK K s w) (hWs : WavesOK (groupsC s T))
    (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (h : GoodF Q k) (hsm : k.sm ≤ 62) {G : Glob} {M : ℕ} (hG : PowOK Q G M)
    (hg : G.groups = wavesOf (groupsC s T)) :
    ∃ td : Dig, ∀ r < Q.mm, ((circK K Q k G (groupsI T)).getD r []).length = 5 ∧ ∀ p < 5, (((circK K Q k G (groupsI T)).getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, (IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td r p i j).1 + 2 ^ k.sm) ∧
          IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td r p i j).2 + 2 ^ k.sm)) ∧
        ∀ j < Q.n, |((td r p i j).1 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).re| ≤ 1 ∧
          |((td r p i j).2 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).im| ≤ 1 := by
  have hGB := k_GB hS
  have gl : (groupsI T).length = 5 := by simp [groupsI]
  have wn : ∀ p, waveNum G.groups p = ((groupsI T).getD p []).length := fun p => by rw [hg, k_num]
  have hn := h.good.n_pos
  have hq : ∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5 := by
    rw [hg]
    intro g hg' w hw
    obtain ⟨g', h1, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨w', h2, rfl⟩ := List.mem_map.1 hw
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 h1
    exact Nat.lt_succ_of_le ((hWs.2 p (hWs.1 ▸ hp)).2 w' (by rw [List.getD_eq_getElem _ _ hp]; exact h2)).2
  have se : (1 : ℝ) + 2 ^ Q.se * (2560 / 2 ^ Q.su) ≤ 1281 := by
    have s1 : (2 : ℝ) ^ Q.se * 2 ≤ 2 ^ Q.su := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) h.good.se_hi
    have : (2 : ℝ) ^ Q.se * (2560 / 2 ^ Q.su) ≤ 1280 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    linarith
  have key : ∀ r < Q.mm, ((circK K Q k G (groupsI T)).getD r []).length = 5 ∧ ∀ p < 5, (((circK K Q k G (groupsI T)).getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, ∃ td : ℕ → ℤ × ℤ, (IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td j).1 + 2 ^ k.sm) ∧
          IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td j).2 + 2 ^ k.sm)) ∧
        ∀ j < Q.n, |((td j).1 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).re| ≤ 1 ∧
          |((td j).2 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).im| ≤ 1 := by
    intro r hr
    have h1 : r * 2 ^ (20 - Q.L) * Q.n < 12582912 := by
      have e0 : 2 ^ (20 - Q.L) * 2 ^ Q.L = 2 ^ 20 := by rw [← pow_add]; congr 1; have := h.L_hi; omega
      calc r * 2 ^ (20 - Q.L) * Q.n = 2 ^ (20 - Q.L) * (r * Q.n) := by ring
        _ < 2 ^ (20 - Q.L) * (Q.mm * Q.n) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hr hn) (by positivity)
        _ = 12 * (2 ^ (20 - Q.L) * 2 ^ Q.L) := by rw [← h.good.nn_eq, Par.nn]; ring
        _ = 12582912 := by rw [e0]; norm_num
    have h6 : 6 ≤ Q.n := Nat.le_of_dvd hn h.six
    obtain ⟨ed, ⟨L5, E1⟩, E2, E3⟩ := eStage Q G M 1 (offF Q (r * 2 ^ (20 - Q.L))) h.good hG (by norm_num) le_rfl (offF_ok h.su_hi (by nlinarith))
      ((Nat.le_div_iff_mul_le hn).2 h1.le) (by rw [hg]; simp [wavesOf, groupsC, groupsI]) hq
    generalize hEt : eTable Q.con G.groups _ = Et at L5 E1
    have cr : (circK K Q k G (groupsI T)).getD r [] = zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveF K Q k (Q.n / 6) r (baseQ Q k r)) g e) (groupsI T) Et := by
      rw [m_circ, mapL_eq, getD_mapX _ _ _ 0 _ (by rw [len_iota]; exact hr), getD_iota _ _ _ hr, ← hEt]
      rfl
    refine ⟨by rw [cr, zipL_eq, List.length_zipWith, gl, L5]; rfl, fun p hp => ?_⟩
    obtain ⟨Lp, Ei⟩ := E1 p hp
    rw [wn] at Lp Ei
    have c2 : ((circK K Q k G (groupsI T)).getD r []).getD p [] = zipL (waveF K Q k (Q.n / 6) r (baseQ Q k r)) ((groupsI T).getD p []) (Et.getD p []) := by
      rw [cr, zipL_eq, getD_zip' _ _ _ p [] [] [] (by rw [gl]; exact hp) (by rw [L5]; exact hp)]
    refine ⟨by rw [c2, zipL_eq, List.length_zipWith, Lp, min_self], fun i hi => ?_⟩
    have hi' : i < waveNum G.groups p := by rw [wn]; exact hi
    have mw := getD_mem ((groupsI T).getD p []) iw0 hi
    have ww : (G.groups.getD p []).getD i ⟨0, true⟩ = wv (((groupsI T).getD p []).getD i iw0) := by rw [hg, Round.wavesOf_at, k_at s T hi]; rfl
    have wp : (((groupsI T).getD p []).getD i iw0).p = p := ((hWs.2 p hp).2 _ (by rw [groupsC_getD]; exact List.mem_map.2 ⟨_, mw, rfl⟩)).1
    rw [c2, zipL_eq, getD_zip' _ _ _ i iw0 [] _ hi (by rw [Lp]; exact hi)]
    refine m_wave h hsm hr (hT p hp _ mw) (fun β => hGB β p i hp hi) (Ei i hi) (E2 p hp i hi') fun j hj => ?_
    have e3 := E3 p hp i hi' j hj
    rw [ww, show (offF Q (r * 2 ^ (20 - Q.L))).f = r * 2 ^ (20 - Q.L) from rfl, m_ang h] at e3
    rw [wp, Int.natAbs_natCast]
    exact ⟨e3.1.trans se, e3.2.trans se⟩
  choose! td htd using fun r hr p hp i hi => ((key r hr).2 p hp).2 i hi
  exact ⟨td, fun r hr => ⟨(key r hr).1, fun p hp => ⟨((key r hr).2 p hp).1, fun i hi => htd r hr p hp i hi⟩⟩⟩
theorem m_bd {Ws : List (List WaveCoef)} (hWs : WavesOK Ws) (hS : ∀ β : ℝ, (Ws.flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) {P : Par} (h20 : 20 ≤ P.sm) {td : Dig}
    (hd : CircOK P Ws td) : CircBd P (wavesOf Ws) td := by
  intro r hr j hj
  set β : ℝ := 2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn with hβ
  have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) h20
  have key : ∀ x y : ℝ, |x - 2 ^ P.sm * y| ≤ 1 → |x| ≤ 2 ^ P.sm * |y| + 1 := fun x y hxy => by
    have := abs_add_le (x - 2 ^ P.sm * y) (2 ^ P.sm * y)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P.sm)] at this
    linarith
  have h1 : ∀ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length, (|((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)|) ≤
      2 ^ P.sm * (3 / 2 * ∑ i ∈ Finset.range (Ws.getD p []).length, ‖gw (waveAt Ws p i) β‖) + 18 := by
    intro p hp
    have hp5 := Finset.mem_range.1 hp
    have h2 : ∀ i ∈ Finset.range (Ws.getD p []).length, |((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)| ≤ 2 ^ P.sm * (3 / 2 * ‖gw (waveAt Ws p i) β‖) + 2 := fun i hi => by
      obtain ⟨a, b⟩ := hd r hr p hp5 i (Finset.mem_range.1 hi) j hj
      have := mul_le_mul_of_nonneg_left (re_im_le (gw (waveAt Ws p i) β)) (by positivity : (0 : ℝ) ≤ 2 ^ P.sm)
      linarith [key _ _ a, key _ _ b]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ((Ws.getD p []).length : ℝ) ≤ 9 := by exact_mod_cast (hWs.2 p hp5).1
    linarith
  have h3 := Finset.sum_le_sum h1
  have h4 := sum_groups Ws (fun w : WaveCoef => ‖gw w β‖) ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩
  rw [hWs.1] at h4
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h5 := mul_le_mul_of_nonneg_left (h4.le.trans (hS β)) (by positivity : (0 : ℝ) ≤ 2 ^ P.sm * (3 / 2))
  simp only [Round.wavesOf_num]
  have h6 : (2 : ℝ) * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length, (|((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)|) ≤ 2 ^ P.sm := by
    rw [nsmul_eq_mul] at h3
    unfold waveAt at h3
    norm_num only at M1 h3
    linarith
  exact_mod_cast h6
theorem circK_sound {T : List IntWave} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK K s w) (hWs : WavesOK (groupsC s T))
    (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (h : GoodF Q k) (hsm : k.sm ≤ 62) {G : Glob} {M : ℕ} (hG : PowOK Q G M)
    (hg : G.groups = wavesOf (groupsC s T)) {P : Par} (hP : P.F = k.F ∧ P.sm = k.sm ∧ P.c = Q.c ∧ P.nc = Q.nc ∧ P.L = Q.L) :
    ∃ td : Dig, CircHolds P (wavesOf (groupsC s T)) (circK K Q k G (groupsI T)) td ∧ CircBd P (wavesOf (groupsC s T)) td ∧ CircOK P (groupsC s T) td := by
  obtain ⟨td, H⟩ := circK_ok hT hWs hS h hsm hG hg
  obtain ⟨a1, a2, a3, a4, a5⟩ := hP
  have en : P.n = Q.n := by unfold Par.n; rw [a3, a4]
  have em : P.mm = Q.mm := by unfold Par.mm; rw [a3, a4, a5]
  have eN : P.nn = Q.nn := by unfold Par.nn; rw [a5]
  have ok : CircOK P (groupsC s T) td := by
    intro r hr p hp i hi j hj
    rw [groupsC_getD, List.length_map] at hi
    rw [en] at hj
    rw [em] at hr
    rw [k_at s T hi, a2, em, eN]
    exact (((H r hr).2 p hp).2 i hi).2 j hj
  refine ⟨td, ⟨?_, fun r hr => ?_⟩, m_bd hWs hS (by rw [a2]; exact h.sm_lo) ok, ok⟩
  · rw [em, m_circ, mapL_eq, List.length_map, len_iota]
  · rw [em] at hr
    refine ⟨(H r hr).1, fun p hp => ?_⟩
    rw [k_num, a1, a2, en]
    exact ⟨((H r hr).2 p hp).1, fun i hi => (((H r hr).2 p hp).2 i hi).1⟩
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.W3.ThreeTab
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.W3
noncomputable def K3.cast (K : K3 ℚ) : K3 ℝ := ⟨K.c30, K.c21, K.c12, K.c03, K.c20, K.c11, K.c02, K.c10, K.c01⟩
def kRq : K3 ℚ := ⟨1511 / 10, 6413 / 100, 323 / 10, 4433 / 100, 1164 / 100, 4947 / 1000, 6737 / 1000, 884 / 1000, 1205 / 1000⟩
def kAq : K3 ℚ := ⟨1243 / 10, 6571 / 100, 3799 / 100, 5481 / 100, 9668 / 1000, 5136 / 1000, 7852 / 1000, 793 / 1000, 1307 / 1000⟩
noncomputable section
def kR : K3 ℝ := kRq.cast
def kA : K3 ℝ := kAq.cast
theorem three_of {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (h : StepBounds ws C) (h5 : FiveLow (ws.map changed) C5)
    (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) :
    Three ws ⟨C5.c30, C.c21, C.c12, C.c03, C5.c20, C.c11, C.c02, C5.c10, C.c01⟩ := by
  have k := derivSum_le_changed ws hws
  exact ⟨fun t => (k _ _ t).trans (h5.k30 t), fun t => (k _ _ t).trans (h.k21 t), fun t => (k _ _ t).trans (h.k12 t),
    fun t => (k _ _ t).trans (h.k03 t), fun t => (k _ _ t).trans (h5.k20 t), fun t => (k _ _ t).trans (h.k11 t),
    fun t => (k _ _ t).trans (h.k02 t), fun t => (k _ _ t).trans (h5.k10 t), fun t => (k _ _ t).trans (h.k01 t)⟩
theorem three_R15 : Three (W15b198.tableR.map IntWave.toCoef) kR := by
  have h5 : FiveLow ((W15b198.tableR.map IntWave.toCoef).map changed) low5R15 := by
    rw [FB_.R15.tab_split]
    exact FiveLow.split _ _ FB_.R15.isSum FB_.R15N5.low
  have h := three_of FB15.stepBounds_R15 h5 deg4_R15
  have e : (⟨low5R15.c30, constR15.c21, constR15.c12, constR15.c03, low5R15.c20, constR15.c11, constR15.c02, low5R15.c10, constR15.c01⟩ : K3 ℝ) = kR := by
    norm_num [kR, kRq, K3.cast, low5R15, constR15]
  rwa [e] at h
theorem three_A15 : Three (W15b198.tableA.map IntWave.toCoef) kA := by
  have h := three_of FB15.stepBounds_A15 FB_.A15N5.low deg4_A15
  have e : (⟨low5A15.c30, constA15.c21, constA15.c12, constA15.c03, low5A15.c20, constA15.c11, constA15.c02, low5A15.c10, constA15.c01⟩ : K3 ℝ) = kA := by
    norm_num [kA, kAq, K3.cast, low5A15, constA15]
  rwa [e] at h
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.S04.FB50A
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_
namespace E99Hoop.Slim.S04
namespace FB_.A15N50
def fl : List (FW × ℕ) := [
  (⟨.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 19696, .ofNat 6400, .ofNat 0, .ofNat 3697, .ofNat 0, .ofNat 2817, .ofNat 0, .ofNat 0, .negSucc 10741, .ofNat 0, .negSucc 3963, .ofNat 0, .negSucc 2563⟩, 16818187),
  (⟨.ofNat 1, .ofNat 1, .ofNat 21744, .negSucc 11178, .negSucc 3019, .ofNat 1342, .negSucc 1085, .ofNat 1744, .negSucc 499, .negSucc 99, .negSucc 9950, .negSucc 698, .negSucc 130, .ofNat 1836, .ofNat 817, .ofNat 1100⟩, 16859258),
  (⟨.ofNat 1, .ofNat 0, .ofNat 21744, .negSucc 11178, .ofNat 3020, .negSucc 1341, .ofNat 1086, .negSucc 1743, .ofNat 500, .ofNat 100, .negSucc 9950, .negSucc 698, .negSucc 130, .ofNat 1836, .ofNat 817, .ofNat 1100⟩, 16818187),
  (⟨.ofNat 1, .ofNat 2, .ofNat 240, .ofNat 364, .ofNat 510, .negSucc 1619, .ofNat 1345, .ofNat 1159, .ofNat 366, .ofNat 843, .negSucc 1764, .negSucc 1693, .negSucc 1310, .negSucc 960, .negSucc 552, .negSucc 433⟩, 16979738),
  (⟨.ofNat 1, .negSucc 0, .ofNat 240, .ofNat 364, .negSucc 509, .ofNat 1620, .negSucc 1344, .negSucc 1158, .negSucc 365, .negSucc 842, .negSucc 1764, .negSucc 1693, .negSucc 1310, .negSucc 960, .negSucc 552, .negSucc 433⟩, 16859258),
  (⟨.ofNat 2, .ofNat 1, .ofNat 5969, .ofNat 297, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 6627, .negSucc 6169, .negSucc 3254, .negSucc 498, .negSucc 859, .negSucc 611⟩, 16979738),
  (⟨.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1165, .negSucc 975, .ofNat 0, .negSucc 2148, .ofNat 0, .negSucc 1057, .ofNat 0, .ofNat 0, .negSucc 3138, .ofNat 0, .negSucc 1895, .ofNat 0, .negSucc 233⟩, 16938374),
  (⟨.ofNat 2, .ofNat 2, .ofNat 1874, .negSucc 1140, .ofNat 37, .negSucc 1697, .negSucc 728, .negSucc 802, .ofNat 122, .negSucc 168, .negSucc 5461, .negSucc 1477, .ofNat 654, .ofNat 1660, .negSucc 833, .ofNat 142⟩, 17101079),
  (⟨.ofNat 2, .ofNat 0, .ofNat 1874, .negSucc 1140, .negSucc 36, .ofNat 1698, .ofNat 729, .ofNat 803, .negSucc 121, .ofNat 169, .negSucc 5461, .negSucc 1477, .ofNat 654, .ofNat 1660, .negSucc 833, .ofNat 142⟩, 16938374),
  (⟨.ofNat 1, .ofNat 3, .ofNat 116, .negSucc 30, .ofNat 1511, .ofNat 1891, .negSucc 414, .negSucc 1296, .negSucc 116, .negSucc 271, .ofNat 2557, .negSucc 655, .ofNat 2115, .ofNat 1650, .negSucc 594, .negSucc 184⟩, 17178729),
  (⟨.ofNat 1, .negSucc 1, .ofNat 116, .negSucc 30, .negSucc 1510, .negSucc 1890, .ofNat 415, .ofNat 1297, .ofNat 117, .ofNat 272, .ofNat 2557, .negSucc 655, .ofNat 2115, .ofNat 1650, .negSucc 594, .negSucc 184⟩, 16979738),
  (⟨.ofNat 2, .ofNat 3, .ofNat 196, .ofNat 510, .negSucc 19, .ofNat 945, .negSucc 386, .negSucc 450, .ofNat 255, .ofNat 539, .ofNat 370, .negSucc 1632, .negSucc 110, .negSucc 730, .ofNat 452, .negSucc 306⟩, 17301492),
  (⟨.ofNat 2, .negSucc 0, .ofNat 196, .ofNat 510, .ofNat 20, .negSucc 944, .ofNat 387, .ofNat 451, .negSucc 254, .negSucc 538, .ofNat 370, .negSucc 1632, .negSucc 110, .negSucc 730, .ofNat 452, .negSucc 306⟩, 16979738),
  (⟨.ofNat 3, .ofNat 2, .ofNat 632, .ofNat 1419, .ofNat 1426, .negSucc 207, .ofNat 856, .ofNat 952, .ofNat 391, .ofNat 129, .ofNat 1082, .negSucc 5194, .ofNat 251, .negSucc 188, .ofNat 725, .negSucc 95⟩, 17301492),
  (⟨.ofNat 3, .ofNat 1, .ofNat 632, .ofNat 1419, .negSucc 1425, .ofNat 208, .negSucc 855, .negSucc 951, .negSucc 390, .negSucc 128, .ofNat 1082, .negSucc 5194, .ofNat 251, .negSucc 188, .ofNat 725, .negSucc 95⟩, 17178729)]
def n0 : List (ℤ × ℕ) := [
  (-950, 23982), (23032, 24219), (47251, 24219), (71297, 24046), (94947, 23650), (118090, 23516), (141606, 23647), (165253, 24278), (189531, 24756),
  (214287, 24756), (238178, 23891), (260884, 22706), (283531, 23297), (306828, 24231), (331059, 25771), (356830, 25771), (381219, 24389),
  (404907, 23754), (428661, 23898), (452559, 25116), (477675, 25392), (503067, 25392), (527011, 23944), (550501, 24007), (574508, 24862),
  (599370, 25253), (624623, 25253), (648465, 23842), (672298, 23878), (696176, 24161), (720337, 25172), (745509, 25172), (769632, 24123),
  (793654, 24022), (817160, 23506), (840237, 23685), (863922, 24356), (888278, 24356), (912274, 24495), (936769, 24495), (960108, 23339),
  (982743, 22635), (1005177, 22910), (1028087, 23272), (1051359, 24061), (1075420, 24724), (1100144, 24724), (1123720, 23576), (1146495, 22775),
  (1169065, 23238)]
def n1 : List (ℤ × ℕ) := [
  (1192303, 24296), (1216599, 25397), (1241996, 25397), (1266870, 24874), (1290559, 24211), (1314770, 24782), (1339552, 26350), (1365902, 26350),
  (1390830, 24928), (1415598, 24821), (1440419, 25280), (1465699, 25544), (1491243, 25544), (1515923, 24680), (1540574, 25061), (1565635, 25190),
  (1590825, 25245), (1616070, 25245), (1640876, 24806), (1665599, 25378), (1690977, 25378), (1716170, 25193), (1741116, 24965), (1766081, 25156),
  (1791237, 25827), (1817064, 25827), (1842736, 25672), (1866942, 24844), (1891786, 25113), (1916899, 26096), (1942995, 26096), (1968025, 25030),
  (1991984, 24273), (2016257, 24563), (2040820, 24833), (2065653, 24840), (2090493, 24840), (2113932, 23439), (2136868, 23067), (2159935, 23694),
  (2183629, 24765), (2208394, 24765), (2232536, 24142), (2255443, 22907), (2278327, 22884), (2300583, 22898), (2323481, 23503), (2346984, 23829),
  (2370813, 24518), (2395331, 24518)]
def n2 : List (ℤ × ℕ) := [
  (2419230, 23899), (2443099, 23869), (2466270, 23593), (2489863, 23998), (2513861, 24484), (2538345, 25243), (2563588, 25243), (2587657, 24069),
  (2610770, 23824), (2634594, 24116), (2658710, 24884), (2683594, 25042), (2708636, 25042), (2732498, 23862), (2756117, 23910), (2780027, 24735),
  (2804762, 25141), (2829903, 25141), (2853532, 23629), (2877152, 23739), (2900891, 23958), (2924849, 25048), (2949897, 25048), (2974722, 24825),
  (2998262, 23540), (3021222, 23221), (3044443, 23663), (3068106, 24772), (3092878, 24772), (3117096, 24218), (3140428, 23332), (3163660, 23505),
  (3187165, 23654), (3210819, 24162), (3234981, 24162), (3258807, 23826), (3282599, 24031), (3306630, 24031)]
set_option maxRecDepth 100000 in
theorem ok0 : all5F fl 1912388443963392 1864043488648350190796800 n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : all5F fl 1912388443963392 1864043488648350190796800 n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : all5F fl 1912388443963392 1864043488648350190796800 n2 = true := by decide +kernel
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2))
theorem ok : ∀ n ∈ nodes, node5F fl 1912388443963392 1864043488648350190796800 n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn
  · exact all5F_ok ok0 n hn
  · exact all5F_ok ok1 n hn
  · exact all5F_ok ok2 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem bound (t : ℝ) : derivSum ((W15b198.tableA.map IntWave.toCoef).map changed) 5 0 t ≤ 101050 :=
  k50_of_check spans_nodes (L := fl) rfl (by decide +kernel) ok 911897871 (by decide +kernel) (by decide +kernel) (by norm_num) t
end FB_.A15N50
theorem k50_A15 (t : ℝ) : derivSum ((W15b198.tableA.map IntWave.toCoef).map changed) 5 0 t ≤ 101050 := FB_.A15N50.bound t
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.FB50R
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_
namespace E99Hoop.Slim.S04
namespace FB_.R15N50
def fl : List (FW × ℕ) := [
  (⟨.negSucc 0, .ofNat 0, .ofNat 19184, .ofNat 8197, .negSucc 4813, .negSucc 1701, .negSucc 742, .negSucc 464, .ofNat 137, .negSucc 281, .negSucc 11022, .negSucc 7292, .negSucc 4825, .negSucc 820, .negSucc 588, .negSucc 152⟩, 16818187),
  (⟨.ofNat 1, .ofNat 1, .ofNat 19184, .ofNat 8197, .ofNat 4814, .ofNat 1702, .ofNat 743, .ofNat 465, .negSucc 136, .ofNat 282, .negSucc 11022, .negSucc 7292, .negSucc 4825, .negSucc 820, .negSucc 588, .negSucc 152⟩, 16859258),
  (⟨.ofNat 0, .ofNat 1, .ofNat 12744, .negSucc 8380, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 18307, .ofNat 2960, .negSucc 7551, .ofNat 1560, .negSucc 2649, .negSucc 747⟩, 16818187),
  (⟨.ofNat 0, .ofNat 1, .ofNat 12744, .negSucc 8380, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 18306, .ofNat 2961, .negSucc 7550, .ofNat 1560, .negSucc 2648, .negSucc 747⟩, 16818187),
  (⟨.negSucc 1, .negSucc 0, .ofNat 0, .ofNat 787, .ofNat 4969, .ofNat 0, .ofNat 991, .ofNat 0, .negSucc 959, .ofNat 0, .ofNat 0, .negSucc 5431, .ofNat 0, .negSucc 2368, .ofNat 0, .negSucc 1084⟩, 16979738),
  (⟨.negSucc 0, .ofNat 1, .ofNat 2457, .ofNat 1343, .negSucc 5, .negSucc 2833, .ofNat 1375, .ofNat 349, .ofNat 381, .negSucc 71, .negSucc 807, .negSucc 8281, .negSucc 1364, .negSucc 1818, .ofNat 635, .negSucc 583⟩, 16859258),
  (⟨.ofNat 1, .ofNat 2, .ofNat 2457, .ofNat 1343, .ofNat 6, .ofNat 2834, .negSucc 1374, .negSucc 348, .negSucc 380, .ofNat 72, .negSucc 807, .negSucc 8281, .negSucc 1364, .negSucc 1818, .ofNat 635, .negSucc 583⟩, 16979738),
  (⟨.negSucc 1, .ofNat 0, .ofNat 1326, .ofNat 250, .negSucc 583, .ofNat 536, .negSucc 638, .ofNat 205, .negSucc 193, .negSucc 197, .ofNat 1782, .negSucc 3911, .ofNat 769, .ofNat 170, .ofNat 203, .negSucc 8⟩, 16938374),
  (⟨.ofNat 2, .ofNat 2, .ofNat 1326, .ofNat 250, .ofNat 584, .negSucc 535, .ofNat 639, .negSucc 204, .ofNat 194, .ofNat 198, .ofNat 1782, .negSucc 3911, .ofNat 769, .ofNat 170, .ofNat 203, .negSucc 8⟩, 17101079),
  (⟨.ofNat 0, .ofNat 2, .ofNat 720, .negSucc 1225, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 9834, .negSucc 6967, .ofNat 596, .negSucc 3652, .ofNat 319, .negSucc 553⟩, 16938374),
  (⟨.negSucc 2, .negSucc 0, .negSucc 185, .ofNat 72, .negSucc 1586, .ofNat 269, .ofNat 1281, .ofNat 29, .ofNat 527, .ofNat 279, .negSucc 381, .ofNat 1674, .ofNat 1118, .negSucc 71, .negSucc 586, .negSucc 13⟩, 17178729),
  (⟨.ofNat 3, .ofNat 2, .negSucc 185, .ofNat 72, .ofNat 1587, .negSucc 268, .negSucc 1280, .negSucc 28, .negSucc 526, .negSucc 278, .negSucc 381, .ofNat 1674, .ofNat 1118, .negSucc 71, .negSucc 586, .negSucc 13⟩, 17301492),
  (⟨.negSucc 1, .ofNat 1, .ofNat 79, .ofNat 596, .ofNat 185, .negSucc 284, .ofNat 136, .ofNat 215, .negSucc 39, .ofNat 649, .ofNat 2516, .negSucc 1600, .negSucc 135, .negSucc 924, .negSucc 17, .ofNat 242⟩, 16979738),
  (⟨.ofNat 2, .ofNat 3, .ofNat 79, .ofNat 596, .negSucc 184, .ofNat 285, .negSucc 135, .negSucc 214, .ofNat 40, .negSucc 648, .ofNat 2516, .negSucc 1600, .negSucc 135, .negSucc 924, .negSucc 17, .ofNat 242⟩, 17301492),
  (⟨.negSucc 0, .ofNat 2, .ofNat 644, .ofNat 508, .ofNat 694, .ofNat 664, .negSucc 639, .ofNat 355, .ofNat 97, .negSucc 180, .ofNat 2021, .negSucc 2625, .ofNat 701, .negSucc 404, .negSucc 3, .ofNat 383⟩, 16979738),
  (⟨.ofNat 1, .ofNat 3, .ofNat 644, .ofNat 508, .negSucc 693, .negSucc 663, .ofNat 640, .negSucc 354, .negSucc 96, .ofNat 181, .ofNat 2021, .negSucc 2625, .ofNat 701, .negSucc 404, .negSucc 3, .ofNat 383⟩, 17178729)]
def n0 : List (ℤ × ℕ) := [
  (-950, 24961), (24011, 24961), (47490, 23479), (69912, 22422), (91654, 22214), (113868, 22632), (136500, 24135), (160635, 25393), (186028, 25393),
  (211377, 25349), (235339, 23962), (258842, 23603), (282445, 24007), (306452, 25560), (332012, 25822), (357834, 25822), (383152, 25318),
  (408153, 25400), (433553, 26004), (459557, 26901), (486458, 26901), (511880, 25422), (537240, 25873), (563113, 26367), (589480, 27660),
  (617140, 27660), (642785, 25645), (667586, 25517), (693103, 25862), (718965, 26625), (745590, 27038), (772628, 27038), (798450, 25822),
  (822770, 24320), (846705, 24212), (870917, 25407), (896324, 27570), (923894, 27570), (949374, 25480), (972636, 23262), (995570, 23327),
  (1018897, 24628), (1043525, 25684), (1069209, 26327), (1095536, 26327), (1120437, 24901), (1145295, 24858), (1169194, 23899), (1192895, 23701),
  (1215887, 23659)]
def n1 : List (ℤ × ℕ) := [
  (1239546, 25016), (1264562, 26151), (1290713, 26151), (1316094, 25381), (1340589, 24495), (1364507, 24478), (1388985, 25209), (1414194, 26496),
  (1440690, 26496), (1467129, 26439), (1492416, 25287), (1517238, 25415), (1542653, 26299), (1568952, 27042), (1595994, 27042), (1621244, 25250),
  (1645706, 25123), (1670829, 25858), (1696687, 27572), (1724259, 27572), (1750518, 26259), (1775328, 25444), (1800772, 25546), (1826318, 26812),
  (1853130, 26812), (1879561, 26431), (1904515, 24954), (1928984, 24478), (1953462, 24625), (1978087, 26007), (2004094, 26196), (2030290, 26196),
  (2054856, 24566), (2078355, 23621), (2101976, 23689), (2125665, 24441), (2150106, 25394), (2175500, 25654), (2201154, 25732), (2226886, 25732),
  (2252337, 25451), (2276442, 24105), (2299515, 23285), (2322800, 23680), (2346480, 25634), (2372114, 27139), (2399253, 27139), (2424333, 25080),
  (2448140, 24183), (2472323, 24697)]
def n2 : List (ℤ × ℕ) := [
  (2497020, 25900), (2522920, 27505), (2550425, 27505), (2576549, 26124), (2602312, 25763), (2627351, 25502), (2652853, 26423), (2679276, 27334),
  (2706610, 27334), (2732544, 25934), (2758047, 25845), (2783892, 26167), (2810059, 27114), (2837173, 27114), (2862330, 25157), (2887439, 25395),
  (2912834, 25816), (2938650, 26134), (2964784, 26134), (2989778, 24994), (3013658, 23880), (3036834, 23600), (3060434, 24284), (3084718, 25569),
  (3110287, 25569), (3135670, 25383), (3159402, 23732), (3181282, 21898), (3203180, 22216), (3225396, 23176), (3248572, 23925), (3272497, 25975),
  (3298472, 25975)]
set_option maxRecDepth 100000 in
theorem ok0 : all5F fl 1762240011173888 1759081514868942842101760 n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : all5F fl 1762240011173888 1759081514868942842101760 n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : all5F fl 1762240011173888 1759081514868942842101760 n2 = true := by decide +kernel
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2))
theorem ok : ∀ n ∈ nodes, node5F fl 1762240011173888 1759081514868942842101760 n = true := by
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn
  · exact all5F_ok ok0 n hn
  · exact all5F_ok ok1 n hn
  · exact all5F_ok ok2 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem bound (t : ℝ) : derivSum ((FB_.R15.tab.map IntWave.toCoef).map changed) 5 0 t ≤ 95360 :=
  k50_of_check spans_nodes (L := fl) rfl (by decide +kernel) ok 840301519 (by decide +kernel) (by decide +kernel) (by norm_num) t
end FB_.R15N50
theorem k50_R15 (t : ℝ) : derivSum ((W15b198.tableR.map IntWave.toCoef).map changed) 5 0 t ≤ 95360 := by
  rw [FB_.R15.tab_split]
  exact (derivSum_split_changed _ _ FB_.R15.isSum 5 0 t).trans (FB_.R15N50.bound t)
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.Tip5Num
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04.Tip5
noncomputable section
namespace TNum_
open Num_
set_option maxRecDepth 100000 in
theorem sTopN_eq (p : Pan) : sTopN p = sTop p := by
  unfold sTop sTopN Pan.toRec
  by_cases k0 : p.kind = 0
  · rw [ifN_true (by rw [k0]; rfl), if_pos k0]
    show p.g * (p.j₁ + p.k₁ + 2) = p.g * (p.j₁ + 1) + p.g * (p.k₁ + 1)
    ring
  · rw [ifN_false fun h => k0 (Nat.eq_of_beq_eq_true h), if_neg k0]
    by_cases k1 : p.kind = 1
    · rw [ifN_true (by rw [k1]; rfl), if_pos k1]
      show p.g * 5 = p.g * 2 + p.g * 3
      ring
    · rw [ifN_false fun h => k1 (Nat.eq_of_beq_eq_true h), if_neg k1]
      show p.g * (p.j₀ + p.k₀) = p.g * p.j₀ + p.g * p.k₀
      ring
set_option maxRecDepth 100000 in
theorem small_ang {x : ℕ} (h : 30 * x ≤ 1048576) : ang x ≤ π / 180 := by
  have h' : (30 : ℝ) * x ≤ 1048576 := by exact_mod_cast h
  have e : ang x = π / 180 * (30 * x / 1048576) := by
    unfold ang
    ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by norm_num)).2 h')
set_option maxRecDepth 100000 in
theorem large_ang {x : ℕ} (h : 4194304 ≤ 5 * x) : 2 * π / 15 ≤ ang x := by
  have h' : (4194304 : ℝ) ≤ 5 * x := by exact_mod_cast h
  have e : ang x = 2 * π / 15 * (5 * x / 4194304) := by
    unfold ang
    ring
  rw [e]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div (by norm_num)).2 h')
set_option maxRecDepth 100000 in
theorem regB_ok {K : TipK} {a S : ℕ} (h : regB K a S = true) : K.Reg (π / 6 + ang a) (ang S) := by
  unfold TipK.Reg
  unfold regB at h
  by_cases hz : K.zero = true
  · rw [if_pos hz]
    rw [hz] at h
    have h1 : andB (Nat.ble (Nat.mul 30 a) 1048576) (Nat.ble (Nat.mul 30 S) 1048576) = true := h
    rw [andB_iff, ble_iff, ble_iff] at h1
    exact ⟨by linarith [small_ang h1.1], small_ang h1.2⟩
  · rw [if_neg hz]
    rw [Bool.not_eq_true] at hz
    rw [hz] at h
    have h1 : Nat.ble 4194304 (Nat.mul 5 a) = true := h
    linarith [large_ang (ble_iff.1 h1)]
set_option maxRecDepth 100000 in
theorem bd_eq (K : TipK) {a : ℕ} (S : ℕ) (ha : a ≤ 1048576) : K.bd (π / 6 + ang a) (ang S) = ang (numT K a S) := by
  have e1 : K.da (π / 6 + ang a) = ang (ifN K.zero a (Nat.sub 1048576 a)) := by
    unfold TipK.da
    by_cases h : K.zero = true
    · rw [if_pos h, ifN_true h]
      ring
    · rw [if_neg h, ifN_false h]
      have e2 : ang (1048576 - a) + ang a = π / 6 := by rw [← ang_plus, Nat.sub_add_cancel ha, ang_30]
      have e3 : ang (Nat.sub 1048576 a) = ang (1048576 - a) := rfl
      rw [e3]
      linarith
  have e2 : numT K a S = K.ka * ifN K.zero a (Nat.sub 1048576 a) + K.kb * S := rfl
  rw [e2]
  unfold TipK.bd
  rw [e1]
  generalize ifN K.zero a (Nat.sub 1048576 a) = x
  unfold ang
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem e1T_ok (V : ℕ) {n : ℕ} (hn : 0 < n) : 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * ang V ≤ (e1T V n : ℝ) * uu := by
  have hu := uu_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have t : ((714047602499 * V * 2 ^ 140 : ℕ) : ℝ) / ((28800000000 * n ^ 4 : ℕ) : ℝ) ≤ (e1T V n : ℝ) :=
    succ_div (714047602499 * V * 2 ^ 140) (28800000000 * n ^ 4) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t hu.le)
  have hA : ang V ≤ 31416 / 60000 * ((V : ℝ) / 2 ^ 20) := by
    unfold ang
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (by positivity)
  have hX : 0 ≤ 35 / 1152 * ang V / (n : ℝ) ^ 4 := by
    have := ang_nonneg V
    positivity
  calc 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * ang V = (2 * π) ^ 4 * (35 / 1152 * ang V / (n : ℝ) ^ 4) := by ring
    _ ≤ 155854546 / 100000 * (35 / 1152 * ang V / (n : ℝ) ^ 4) := mul_le_mul_of_nonneg_right pi4 hX
    _ = 155854546 / 100000 * (35 / 1152) / (n : ℝ) ^ 4 * ang V := by ring
    _ ≤ 155854546 / 100000 * (35 / 1152) / (n : ℝ) ^ 4 * (31416 / 60000 * ((V : ℝ) / 2 ^ 20)) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = _ := by
        unfold uu
        push_cast
        ring
set_option maxRecDepth 100000 in
theorem err_okT {K : TipK} {a S n g kx ky ν M1 M3 m m' : ℕ} (ha : a ≤ 1048576) (hn : 0 < n)
    (h : m' * 2 ^ 100 + e1T (numT K a S) n + e2N (9 * kx + ν * ky) g (M1 + M3) ≤ m * 2 ^ 100) :
    (m' : ℝ) / 2 ^ 60 + errT (K.bd (π / 6 + ang a) (ang S)) ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) n (2 * ang g) ((kx : ℝ) / 1152) ((ν : ℝ) / 9) ((ky : ℝ) / 1152) ≤
      (m : ℝ) / 2 ^ 60 := by
  have hu := uu_pos
  have h1 : ((m' * 2 ^ 100 : ℕ) : ℝ) + (e1T (numT K a S) n : ℝ) + (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) ≤ ((m * 2 ^ 100 : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.2 h
  have h2 := mul_le_mul_of_nonneg_right h1 hu.le
  rw [add_mul, add_mul, units60, units60] at h2
  have t1 := e1T_ok (numT K a S) hn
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
  rw [bd_eq K S ha]
  unfold errT
  linarith
end TNum_
open Num_ TNum_
set_option maxRecDepth 100000 in
theorem panErrTB_ok {C : StepConst} {cn : KConst} (hc : cn.Is C) {K : TipK} {p : Pan} {n1 n3 m' : ℕ} (h : panErrTB cn K p n1 n3 m' = true) : p.ErrT C K m' := by
  unfold panErrTB at h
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
  unfold Pan.ErrT
  rw [p20, ← sTopN_eq p]
  exact ⟨hn, ble_iff.1 g2, g3', ble_iff.1 g4, ble_iff.1 g5, g6', regB_ok h1, (M1 : ℝ) / 2 ^ 100, (M3 : ℝ) / 2 ^ 100, by positivity, by positivity, s1, s3,
    err_okT g3' hn (ble_iff.1 h4)⟩
end
end E99Hoop.Slim.S04.Tip5
end

section -- E99Hoop.Slim.S04.Tip5
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Tip5
noncomputable section
open Geo_ Step_
theorem near_zero' {α b₁ b₂ : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) (hα : α ≤ π / 6 + π / 180)
    (hs : b₁ + b₂ ≤ π / 180) :
    TipNear (5381 / 5000) (13611 / 5000) (π / 6) α b₁ b₂ (3 * (α - π / 6) + 7 / 2 * (b₁ + b₂)) (7 * (α - π / 6) + 9 * (b₁ + b₂)) := by
  have hpi := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨hα3, -, hR, hR1, hRs, -⟩ := h.basic
  obtain ⟨s1, s2, s3⟩ := h.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have b1 : 0 ≤ b₁ := by linarith
  have b2 : 0 ≤ b₂ := by linarith
  have hsα : circR α * Real.sin α = 1 / 2 := by linarith
  have hR2 : circR α ^ 2 ≤ 1 := by nlinarith
  have hR3 : 97064 / 100000 ≤ circR α := by
    have k1 : Real.sin α ≤ 51512 / 100000 := by
      have k2 : Real.sin α = 1 / 2 * Real.cos (α - π / 6) + √3 / 2 * Real.sin (α - π / 6) := by
        rw [← Real.sin_pi_div_six, ← Real.cos_pi_div_six, ← Real.sin_add]
        congr 1
        ring
      have k3 := Real.cos_le_one (α - π / 6)
      have k4 := Real.sin_le (by linarith : 0 ≤ α - π / 6)
      have k5 : √3 ≤ 17321 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have k6 := Real.sqrt_nonneg 3
      have k7 := mul_le_mul_of_nonneg_left k4 k6
      have k8 := mul_le_mul k5 (by linarith : α - π / 6 ≤ 174534 / 10000000) (by linarith) (by norm_num : (0 : ℝ) ≤ 17321 / 10000)
      linarith
    have k9 := mul_le_mul_of_nonneg_left k1 hR.le
    linarith
  have hθ : |(b₂ - b₁) / 2| ≤ π / 360 := abs_le.2 ⟨by linarith, by linarith⟩
  have hv : 2 * ‖circR α • e 0 - circR (π / 6) • e ((b₂ - b₁) / 2)‖ ≤ 381 / 5000 := by
    have k := v_norm (R₀ := circR (π / 6)) (by rw [circR_thirty]; norm_num) (circR α) ((b₂ - b₁) / 2)
    have k1 : |circR α - circR (π / 6)| ≤ 2936 / 100000 := by
      rw [circR_thirty]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : circR (π / 6) * |(b₂ - b₁) / 2| ≤ π / 360 := by
      rw [circR_thirty, one_mul]
      exact hθ
    linarith
  have hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ circR α ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ (13611 / 5000 : ℝ) ^ 2 := by
    intro x y _ _ hx hy
    nlinarith [sq_nonneg (x - y)]
  have cY : 0 ≤ circR α * Real.cos (α + b₂) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cX : 0 ≤ circR α * Real.cos (α + b₁) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cF : circR α * Real.cos (π - (α + b₁) - (α + b₂)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hR.le (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
  have o1 := op_at hsα
  have o2 := op_at tipZ_mul
  have o3 := op_far hsα (by linarith) (by linarith)
  have o4 := op_far tipZ_mul (by linarith) (by linarith)
  refine near_core (c := 17321 / 10000) (D := α - π / 6 + (b₁ + b₂) / 2) (β₁ := b₁) (β₂ := b₂) (β₃ := α - π / 6 + (b₁ + b₂)) h tipZ_mul ?_ ?_ ?_ ?_ ?_
    ⟨radPos _ s2.1 s2.2 hR2 cY (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    ⟨radPos _ s1.1 s1.2 hR2 cX (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    (Or.inr ⟨radNeg _ s3.1 s3.2 hR2 cF (by norm_num) (by norm_num) hq, rad_shift (tipZF _) hv (by norm_num) (by norm_num)⟩) (by linarith) (by linarith)
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by norm_num))
    have k : (2 * (circR α * Real.cos α)) ^ 2 = 4 * circR α ^ 2 - 1 := by
      linear_combination 4 * circR α ^ 2 * Real.sin_sq_add_cos_sq α - (4 * (circR α * Real.sin α) + 2) * hsα
    rw [k]
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b2]
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b1]
  · have k := lip_one (R := circR α) (α := α) (x := π - (α + b₁) - (α + b₂)) (y := π - α - α) hR hR1 (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [o3, show π - (α + b₁) - (α + b₂) - (π - α - α) = -(b₁ + b₂) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ b₁ + b₂)] at k
    rw [o4]
    rw [abs_le] at k ⊢
    constructor <;> linarith [k.1, k.2]
namespace Main_
variable {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5}
theorem q_nonneg (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {Z : ℝ} (hZ : 0 ≤ Z) : 0 ≤ qB C C5 Z ∧ 0 ≤ qZ C C5 Z := by
  obtain ⟨-, c31, c22, c21, c13, c12, c11, c04, c03, c02, c01⟩ := hF.nonneg
  have c50 := (derivSum_nonneg ws 5 0 0).trans (h5.k50 0)
  have c41 := (derivSum_nonneg ws 4 1 0).trans (h5.k41 0)
  have c32 := (derivSum_nonneg ws 3 2 0).trans (h5.k32 0)
  have c23 := (derivSum_nonneg ws 2 3 0).trans (h5.k23 0)
  have c14 := (derivSum_nonneg ws 1 4 0).trans (h5.k14 0)
  have c05 := (derivSum_nonneg ws 0 5 0).trans (h5.k05 0)
  constructor
  · rw [qB]
    positivity
  · rw [qZ]
    positivity
theorem turn_of_near (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {Z₁ Z₂ α₀ α b₁ b₂ U W : ℝ} (z1 : 0 ≤ Z₁) (z2 : 0 ≤ Z₂)
    (h0 : ∀ (O v : R2d) (θ t : ℝ), three ws O v (circR α₀) α₀ α₀ θ t = 0) (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)))
    (hn : TipNear Z₁ Z₂ α₀ α b₁ b₂ U W) :
    TurnB ws α b₁ b₂ (U * (qB C C5 Z₁ + qB C C5 Z₂) + W * (qZ C C5 Z₁ + qZ C C5 Z₂)) := by
  intro O
  obtain ⟨θ, v, u₁, u₂, u₃, w₁, w₂, w₃, n1, n2, n3, hU, hW⟩ := hn
  obtain ⟨_, _, _,a1⟩ := side_chain ws O (mY (circR α) (α + b₂) 0) (dY (α + b₂) 0) (op (circR α) (α + b₂))
  obtain ⟨_, _, _,a2⟩ := side_chain ws O (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂)))
  obtain ⟨_, _, _,a3⟩ := side_chain ws O (mX (circR α) (α + b₁) 0) (dX (α + b₁) 0) (op (circR α) (α + b₁))
  obtain ⟨_, _, _,c1⟩ := side_chain ws O (mY (circR α₀) α₀ θ + v) (dY α₀ θ) (op (circR α₀) α₀)
  obtain ⟨_, _, _,c2⟩ := side_chain ws O (mF (circR α₀) α₀ α₀ θ + v) (dF α₀ α₀ θ) (op (circR α₀) (π - α₀ - α₀))
  obtain ⟨_, _, _,c3⟩ := side_chain ws O (mX (circR α₀) α₀ θ + v) (dX α₀ θ) (op (circR α₀) α₀)
  have k0 : TurnH.Chain4 (fun _ : ℝ => -excess α (α + b₁) (α + b₂)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => (0 : ℝ)) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0⟩
  refine ⟨_, _, _, _, (((((a1.add a2).add a3).add (((c1.add c2).add c3).const_mul (-1))).add k0).congr fun s => ?_), fun s => ?_⟩
  · have e1 := three_shape ws O s h
    have e2 := h0 O v θ s
    rw [three] at e1 e2
    rw [e1, add_zero, add_zero, add_zero]
    linarith only [e2]
  · obtain ⟨q1, q2⟩ := q_nonneg hF h5 z1
    obtain ⟨q3, q4⟩ := q_nonneg hF h5 z2
    have d1 := abs_le.1 (side_diff hF h5 O s n1)
    have d2 := abs_le.1 (side_diff hF h5 O s n2)
    have d3 := abs_le.1 (side_diff hF h5 O s n3)
    have m1 := mul_le_mul_of_nonneg_right hU (add_nonneg q1 q3)
    have m2 := mul_le_mul_of_nonneg_right hW (add_nonneg q2 q4)
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [d1.1, d2.1, d3.1, m1, m2]
    · linarith only [d1.2, d2.2, d3.2, m1, m2]
end Main_
open Main_
theorem ok_unit {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {K : TipK} (hK : K.zero = false)
    (h1 : 3 * (qB C C5 1 + qB C C5 (9 / 5)) + 7 * (qZ C C5 1 + qZ C C5 (9 / 5)) ≤ (K.ka : ℝ))
    (h2 : 7 / 6 * (qB C C5 1 + qB C C5 (9 / 5)) + 2 * (qZ C C5 1 + qZ C C5 (9 / 5)) ≤ (K.kb : ℝ)) : K.Ok ws := by
  intro α b₁ b₂ h hr O
  have hn : ¬K.zero = true := by simp [hK]
  rw [TipK.Reg, if_neg hn] at hr
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := turn_of_near hF h5 zero_le_one (by norm_num) (three_tip_unit ws) h (near_unit h hr) O
  refine ⟨F1, F2, F3, F4, hc, fun t => (hb t).trans ?_⟩
  rw [TipK.bd, TipK.da, if_neg hn]
  have m1 := mul_le_mul_of_nonneg_left h1 (by linarith [h.basic.1] : 0 ≤ π / 3 - α)
  have m2 := mul_le_mul_of_nonneg_left h2 (by linarith [h.2.1, h.2.2.1] : 0 ≤ b₁ + b₂)
  linarith only [m1, m2]
theorem ok_zero {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) {K : TipK} (hK : K.zero = true)
    (h1 : 3 * (qB C C5 (5381 / 5000) + qB C C5 (13611 / 5000)) + 7 * (qZ C C5 (5381 / 5000) + qZ C C5 (13611 / 5000)) ≤ (K.ka : ℝ))
    (h2 : 7 / 2 * (qB C C5 (5381 / 5000) + qB C C5 (13611 / 5000)) + 9 * (qZ C C5 (5381 / 5000) + qZ C C5 (13611 / 5000)) ≤ (K.kb : ℝ)) : K.Ok ws := by
  intro α b₁ b₂ h hr O
  rw [TipK.Reg, if_pos hK] at hr
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := turn_of_near hF h5 (by norm_num) (by norm_num) (three_tip_zero ws) h (near_zero' h hr.1 hr.2) O
  refine ⟨F1, F2, F3, F4, hc, fun t => (hb t).trans ?_⟩
  rw [TipK.bd, TipK.da, if_pos hK]
  have m1 := mul_le_mul_of_nonneg_left h1 (by linarith [h.1] : 0 ≤ α - π / 6)
  have m2 := mul_le_mul_of_nonneg_left h2 (by linarith [h.2.1, h.2.2.1] : 0 ≤ b₁ + b₂)
  linarith only [m1, m2]
def kRunit : TipK := ⟨false, 5000000, 1700000⟩
def kRzero : TipK := ⟨true, 10000000, 12500000⟩
def kAunit : TipK := ⟨false, 5800000, 1900000⟩
def kAzero : TipK := ⟨true, 12000000, 15000000⟩
theorem okRunit (h5 : FiveBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) const5R15N24) :
    kRunit.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) :=
  ok_unit four_R15N24 h5 rfl (by norm_num [qB, qZ, constR15N24, const5R15N24, kRunit]) (by norm_num [qB, qZ, constR15N24, const5R15N24, kRunit])
theorem okRzero (h5 : FiveBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) const5R15N24) :
    kRzero.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) :=
  ok_zero four_R15N24 h5 rfl (by norm_num [qB, qZ, constR15N24, const5R15N24, kRzero]) (by norm_num [qB, qZ, constR15N24, const5R15N24, kRzero])
theorem okAunit (h5 : FiveBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) const5A15N32) :
    kAunit.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) :=
  ok_unit four_A15N32 h5 rfl (by norm_num [qB, qZ, constA15N32, const5A15N32, kAunit]) (by norm_num [qB, qZ, constA15N32, const5A15N32, kAunit])
theorem okAzero (h5 : FiveBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) const5A15N32) :
    kAzero.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) :=
  ok_zero four_A15N32 h5 rfl (by norm_num [qB, qZ, constA15N32, const5A15N32, kAzero]) (by norm_num [qB, qZ, constA15N32, const5A15N32, kAzero])
end
end E99Hoop.Slim.S04.Tip5
end

section -- E99Hoop.Slim.W3.RayPath
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3
noncomputable section
def sq {F : Type} [Field F] [LinearOrder F] (x y : F) : F :=
  let r : F := max x y + 5 / 12 * min x y
  (r + (x ^ 2 + y ^ 2) / r) / 2
theorem sq_ok {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ sq x y ∧ x ^ 2 + y ^ 2 ≤ sq x y ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = max x y + 5 / 12 * min x y := ⟨_, rfl⟩
  have h0 : x ≤ r ∧ y ≤ r := by
    have h1 := le_max_left x y
    have h2 := le_max_right x y
    have h3 : 0 ≤ min x y := le_min hx hy
    constructor <;> linarith only [h1, h2, h3, hr]
  have e : sq x y = (r + (x ^ 2 + y ^ 2) / r) / 2 := by rw [sq, hr]
  have hr0 : 0 ≤ r := hx.trans h0.1
  rw [e]
  refine ⟨by positivity, ?_⟩
  rcases hr0.eq_or_lt with h | h
  · have ex : x = 0 := le_antisymm (h0.1.trans h.symm.le) hx
    have ey : y = 0 := le_antisymm (h0.2.trans h.symm.le) hy
    rw [ex, ey]
    calc (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
      _ ≤ _ := sq_nonneg _
  · have h1 : r * ((x ^ 2 + y ^ 2) / r) = x ^ 2 + y ^ 2 := by field_simp
    nlinarith only [h1, sq_nonneg (r - (x ^ 2 + y ^ 2) / r)]
structure RN (F : Type) where
  n1 : SB F
  n2 : SB F
  n3 : SB F
  q1 : F
  q2 : F
  q3 : F
  l3 : F
  t1p : F
  t1m : F
  t2p : F
  t2m : F
def x3F {F : Type} [Field F] (m n : SB F) (q : F) : F :=
  2 * ((m.H3 * n.U + 3 * (m.H2 * n.H1) + 3 * (m.H1 * n.H2) + m.U * n.H3) * 1 + 3 * ((m.H2 * n.U + 2 * (m.H1 * n.H1) + m.U * n.H2) * q) +
    3 * ((m.H1 * n.U + m.U * n.H1) * q ^ 2) + m.U * n.U * q ^ 3)
def sideP {F : Type} [Field F] [LinearOrder F] (K : K3 F) (n o : SB F) (q tp tm : F) : F :=
  let a : F := 2 * sq o.H1 (o.U * q)
  let C2 : F := o.H2 + 2 * o.H1 * q + o.U * q ^ 2
  let C3 : F := o.H3 + 3 * o.H2 * q + 3 * o.H1 * q ^ 2 + o.U * q ^ 3
  (pr K (tp + n.e2) (tm + n.e2) a (sq a (tm + n.e2)) n.e2 n.e3 C2 C3 + pr K (tm + n.e2) (tp + n.e2) a (sq a (tp + n.e2)) n.e2 n.e3 C2 C3) / 2
def rayP {F : Type} [Field F] [LinearOrder F] (K : K3 F) (x : RN F) : F :=
  pr K (x.l3 + x.n3.e2) (x.l3 + x.n3.e2) 0 (x.l3 + x.n3.e2) x.n3.e2 x.n3.e3 0 0 + sideP K x.n1 x.n2 x.q1 x.t1p x.t1m + sideP K x.n2 x.n1 x.q2 x.t2p x.t2m +
    x3F x.n1 x.n2 x.q3
structure RN.Ok (x : RN ℝ) (p₁ p₂ b₁ b₂ b₃ : ℝ) : Prop where
  q1 : |p₁| ≤ x.q1
  q2 : |p₂| ≤ x.q2
  q3 : |p₁ + p₂| ≤ x.q3
  l3 : |b₃| ≤ x.l3
  t1p : |-p₂ + b₁| ≤ x.t1p
  t1m : |-p₂ - b₁| ≤ x.t1m
  t2p : |p₁ + b₂| ≤ x.t2p
  t2m : |p₁ - b₂| ≤ x.t2m
namespace Ray3_
theorem chain_sin (c q : ℝ) : TurnH.Chain4 (fun s : ℝ => Real.sin (c + q * s)) (fun s : ℝ => q * Real.cos (c + q * s)) (fun s : ℝ => -(q ^ 2 * Real.sin (c + q * s)))
    (fun s : ℝ => -(q ^ 3 * Real.cos (c + q * s))) (fun s : ℝ => q ^ 4 * Real.sin (c + q * s)) := by
  have d : ∀ s : ℝ, HasDerivAt (fun x : ℝ => c + q * x) q s := fun s => (((hasDerivAt_id' s).const_mul q).const_add c).congr_deriv (mul_one q)
  have ds : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Real.sin (c + q * x)) (q * Real.cos (c + q * s)) s := fun s => (d s).sin.congr_deriv (by ring)
  have dc : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Real.cos (c + q * x)) (-(q * Real.sin (c + q * s))) s := fun s => (d s).cos.congr_deriv (by ring)
  exact ⟨ds, fun s => ((dc s).const_mul q).congr_deriv (by ring), fun s => ((ds s).const_mul (q ^ 2)).neg.congr_deriv (by ring),
    fun s => ((dc s).const_mul (q ^ 3)).neg.congr_deriv (by ring)⟩
theorem mb {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
theorem ab {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y := (abs_add_le _ _).trans (add_le_add hx hy)
theorem mc {x X : ℝ} (c : ℝ) (hc : 0 ≤ c) (hx : |x| ≤ X) : |c * x| ≤ c * X := by
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hx hc
theorem x3_le {m n : SB ℝ} {q f0 f1 f2 f3 g0 g1 g2 g3 k0 k1 k2 k3 : ℝ} (a0 : |f0| ≤ m.U) (a1 : |f1| ≤ m.H1) (a2 : |f2| ≤ m.H2) (a3 : |f3| ≤ m.H3)
    (b0 : |g0| ≤ n.U) (b1 : |g1| ≤ n.H1) (b2 : |g2| ≤ n.H2) (b3 : |g3| ≤ n.H3) (c0 : |k0| ≤ 1) (c1 : |k1| ≤ q) (c2 : |k2| ≤ q ^ 2) (c3 : |k3| ≤ q ^ 3) :
    |2 * ((f3 * g0 + 3 * (f2 * g1) + 3 * (f1 * g2) + f0 * g3) * k0 + 3 * ((f2 * g0 + 2 * (f1 * g1) + f0 * g2) * k1) + 3 * ((f1 * g0 + f0 * g1) * k2) +
      f0 * g0 * k3)| ≤ x3F m n q := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  exact mc 2 h2 (ab (ab (ab (mb (ab (ab (ab (mb a3 b0) (mc 3 h3 (mb a2 b1))) (mc 3 h3 (mb a1 b2))) (mb a0 b3)) c0)
    (mc 3 h3 (mb (ab (ab (mb a2 b0) (mc 2 h2 (mb a1 b1))) (mb a0 b2)) c1))) (mc 3 h3 (mb (ab (mb a1 b0) (mb a0 b1)) c2))) (mb (mb a0 b0) c3))
theorem mid_le {o : SB ℝ} {h0 h1 h2 h3 p q : ℝ} (a0 : |h0| ≤ o.U) (a1 : |h1| ≤ o.H1) (a2 : |h2| ≤ o.H2) (a3 : |h3| ≤ o.H3) (hp : |p| ≤ q) :
    0 ≤ 2 * sq o.H1 (o.U * q) ∧ 4 * (h1 ^ 2 + (h0 * p) ^ 2) ≤ (2 * sq o.H1 (o.U * q)) ^ 2 ∧
      |h2| + 2 * |h1| * |p| + |h0| * p ^ 2 ≤ o.H2 + 2 * o.H1 * q + o.U * q ^ 2 ∧
      |h3| + 3 * |h2| * |p| + 3 * |h1| * p ^ 2 + |h0| * |p| ^ 3 ≤ o.H3 + 3 * o.H2 * q + 3 * o.H1 * q ^ 2 + o.U * q ^ 3 := by
  have q0 : 0 ≤ q := (abs_nonneg _).trans hp
  have u0 : 0 ≤ o.U := (abs_nonneg _).trans a0
  have u1 : 0 ≤ o.H1 := (abs_nonneg _).trans a1
  have u2 : 0 ≤ o.H2 := (abs_nonneg _).trans a2
  obtain ⟨s0, s1⟩ := sq_ok u1 (mul_nonneg u0 q0)
  have hp2 : p ^ 2 ≤ q ^ 2 := by
    rw [← sq_abs p]
    exact pow_le_pow_left₀ (abs_nonneg p) hp 2
  refine ⟨by linarith only [s0], ?_, ?_, ?_⟩
  · have k1 : h1 ^ 2 ≤ o.H1 ^ 2 := by
      rw [← sq_abs h1]
      exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have k2 : (h0 * p) ^ 2 ≤ (o.U * q) ^ 2 := by
      rw [← sq_abs (h0 * p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (mb a0 hp) 2
    have k3 : (2 * sq o.H1 (o.U * q)) ^ 2 = 4 * sq o.H1 (o.U * q) ^ 2 := by ring
    rw [k3]
    linarith only [k1, k2, s1]
  · gcongr
  · gcongr
end Ray3_
open Ray3_ S18 S18.Far in
theorem ray_third {ws : List WaveCoef} {K : K3 ℝ} (hw : Three ws K) {α₀ Δ p₁ p₂ b₁ b₂ b₃ : ℝ} {x : RN ℝ}
    (s1 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s)) x.n1 b₁)
    (s2 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s)) x.n2 b₂)
    (s3 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) x.n3 b₃) (hx : x.Ok p₁ p₂ b₁ b₂ b₃)
    (hpos : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s) ∧ 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s) ∧
      0 < circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) (m : R2d) (ψ : ℝ) :
    ∃ G G1 G2 G3 G4 : ℝ → ℝ, TurnH.Chain4 G G1 G2 G3 G4 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      G s = circSum (tablePhi ws) (m - (circR (α₀ + Δ * s) * Real.cos (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) • e ψ) (ψ - (π - (α₀ + p₁ * s) - (α₀ + p₂ * s)))
          (α₀ + Δ * s) (α₀ + p₁ * s) (π - (α₀ + p₁ * s) - (α₀ + p₂ * s)) - excess (α₀ + Δ * s) (α₀ + p₁ * s) (α₀ + p₂ * s) ∧ |G3 s| ≤ rayP K x := by
  obtain ⟨h₁, h₁1, h₁2, h₁3, h₁4, B₁, B₁1, B₁2, B₁3, B₁4, cH1, cB1, k1⟩ := s1
  obtain ⟨h₂, h₂1, h₂2, h₂3, h₂4, B₂, B₂1, B₂2, B₂3, B₂4, cH2, cB2, k2⟩ := s2
  obtain ⟨h₃, h₃1, h₃2, h₃3, h₃4, B₃, B₃1, B₃2, B₃3, B₃4, cH3, cB3, k3⟩ := s3
  obtain ⟨F1, F2, F3, F4, cF, bF⟩ := sideCub ws K hw m 0 0 (ψ + π / 2) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) B₃ B₃1 B₃2 B₃3 B₃4
    (const_chain 0) cB3
  obtain ⟨G1, G2, G3, G4, cG, bG⟩ := sideCub ws K hw m (ψ + α₀ - π / 2) p₁ (ψ + (π - α₀) + π / 2) (-p₂) h₂ h₂1 h₂2 h₂3 h₂4 B₁ B₁1 B₁2 B₁3 B₁4 cH2 cB1
  obtain ⟨J1, J2, J3, J4, cJ, bJ⟩ := sideCub ws K hw m (ψ - α₀ + π / 2) (-p₂) (ψ + (π + α₀) + π / 2) p₁ h₁ h₁1 h₁2 h₁3 h₁4 B₂ B₂1 B₂2 B₂3 B₂4 cH1 cB2
  have cX := ((chain_prod (chain_prod cH1 cH2) (chain_sin (π - α₀ - α₀) (-(p₁ + p₂)))).const_mul (-2)).add (const_chain (√3 / 4))
  refine ⟨_, _, _, _, _, ((cF.add cG).add cJ).add cX, fun s h0 h1 => ⟨?_, ?_⟩⟩
  · obtain ⟨a1, a2, a3, -⟩ := k1 s h0 h1
    obtain ⟨d1, d2, d3, -⟩ := k2 s h0 h1
    obtain ⟨f1, f2, f3, -⟩ := k3 s h0 h1
    obtain ⟨u1, u2, u3⟩ := hpos s h0 h1
    simp only at a1 a2 a3 d1 d2 d3 f1 f2 f3
    have key : ∀ {c : ℝ}, 0 < c → |c| < 1 → |Real.arccos c| < π / 2 ∧ Real.cos (Real.arccos c) = c := fun {c} c0 c1 => by
      have h := abs_lt.1 c1
      refine ⟨?_, Real.cos_arccos h.1.le h.2.le⟩
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_lt_pi_div_two.2 c0
    obtain ⟨v1, w1⟩ := key u1 a3
    obtain ⟨v2, w2⟩ := key u2 d3
    obtain ⟨v3, w3⟩ := key u3 f3
    rw [TipH.circSum_moved ws m ψ v1 v2 v3 w1 w2 w3, ← a2, ← d2, ← f2, ← a1, ← d1, excess]
    have e1 : m - (0 : ℝ) • e (0 + 0 * s) = m := by rw [zero_smul, sub_zero]
    have e2 : 2 * circR (α₀ + Δ * s) ^ 2 * (Real.sin (α₀ + p₁ * s) * Real.sin (α₀ + p₂ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) =
        2 * (h₁ s * h₂ s * Real.sin (π - α₀ - α₀ + -(p₁ + p₂) * s)) := by
      rw [a1, d1, show π - α₀ - α₀ + -(p₁ + p₂) * s = π - (α₀ + p₁ * s) - (α₀ + p₂ * s) by ring]
      ring
    rw [e1, e2, show ψ + π / 2 + 0 * s = ψ + π / 2 by ring, show ψ + α₀ - π / 2 + p₁ * s = ψ + (α₀ + p₁ * s) - π / 2 by ring,
      show ψ + (π - α₀) + π / 2 + -p₂ * s = ψ + (π - (α₀ + p₂ * s)) + π / 2 by ring, show ψ - α₀ + π / 2 + -p₂ * s = ψ - (α₀ + p₂ * s) + π / 2 by ring,
      show ψ + (π + α₀) + π / 2 + p₁ * s = ψ + (π + (α₀ + p₁ * s)) + π / 2 by ring]
    ring
  · obtain ⟨-, -, -, a0, a1, a2, a3, x1, x2, x3⟩ := k1 s h0 h1
    obtain ⟨-, -, -, d0, d1, d2, d3, y1, y2, y3⟩ := k2 s h0 h1
    obtain ⟨-, -, -, -, -, -, -, z1, z2, z3⟩ := k3 s h0 h1
    simp only at a0 d0
    obtain ⟨hs1, -⟩ := k1 s h0 h1
    obtain ⟨hs2, -⟩ := k2 s h0 h1
    simp only at hs1 hs2
    rw [← hs1] at a0
    rw [← hs2] at d0
    have tr : ∀ {t b b' c t' : ℝ}, |t + b| ≤ t' → |b' - b| ≤ c → |t + b'| ≤ t' + c := fun {t b b' c t'} i1 i2 => by
      rw [show t + b' = t + b + (b' - b) by ring]
      exact ab i1 i2
    have tr' : ∀ {t b b' c t' : ℝ}, |t - b| ≤ t' → |b' - b| ≤ c → |t - b'| ≤ t' + c := fun {t b b' c t'} i1 i2 => by
      rw [show t - b' = t - b + -(b' - b) by ring]
      exact ab i1 (by rwa [abs_neg])
    have hE : |0 + B₃1 s| ≤ x.l3 + x.n3.e2 := tr (by rw [zero_add]; exact hx.l3) z1
    have hE' : |0 - B₃1 s| ≤ x.l3 + x.n3.e2 := tr' (by rw [zero_sub, abs_neg]; exact hx.l3) z1
    have E0 : 0 ≤ x.l3 + x.n3.e2 := (abs_nonneg _).trans hE
    have r1 := bF s _ _ _ _ 0 0 0 _ _ hE hE' z2 z3 le_rfl (by norm_num) (by norm_num) (by norm_num) E0 (by linarith) E0 (by linarith)
    obtain ⟨i0, i1, i2, i3⟩ := mid_le d0 d1 d2 d3 hx.q1
    have t1 := tr hx.t1p x1
    have t2 := tr' hx.t1m x1
    obtain ⟨j0, j1⟩ := sq_ok i0 ((abs_nonneg _).trans t2)
    obtain ⟨j2, j3⟩ := sq_ok i0 ((abs_nonneg _).trans t1)
    have r2 := bG s _ _ _ _ _ _ _ _ _ t1 t2 x2 x3 i0 i1 i2 i3 j0 j1 j2 j3
    obtain ⟨i0, i1, i2, i3⟩ := mid_le (p := -p₂) (q := x.q2) a0 a1 a2 a3 (by rw [abs_neg]; exact hx.q2)
    have t1 := tr hx.t2p y1
    have t2 := tr' hx.t2m y1
    obtain ⟨j0, j1⟩ := sq_ok i0 ((abs_nonneg _).trans t2)
    obtain ⟨j2, j3⟩ := sq_ok i0 ((abs_nonneg _).trans t1)
    have r3 := bJ s _ _ _ _ _ _ _ _ _ t1 t2 y2 y3 i0 i1 i2 i3 j0 j1 j2 j3
    have hq : |-(p₁ + p₂)| ≤ x.q3 := by
      rw [abs_neg]
      exact hx.q3
    have hs : ∀ t : ℝ, |Real.sin t| ≤ 1 := Real.abs_sin_le_one
    have hc : ∀ t : ℝ, |Real.cos t| ≤ 1 := Real.abs_cos_le_one
    have pw : ∀ n : ℕ, |(-(p₁ + p₂)) ^ n| ≤ x.q3 ^ n := fun n => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hq n
    have r4 := x3_le (q := x.q3) a0 a1 a2 a3 d0 d1 d2 d3 (hs (π - α₀ - α₀ + -(p₁ + p₂) * s))
      (k1 := -(p₁ + p₂) * Real.cos (π - α₀ - α₀ + -(p₁ + p₂) * s)) (by simpa using mb hq (hc (π - α₀ - α₀ + -(p₁ + p₂) * s)))
      (k2 := -((-(p₁ + p₂)) ^ 2 * Real.sin (π - α₀ - α₀ + -(p₁ + p₂) * s))) (by rw [abs_neg]; simpa using mb (pw 2) (hs (π - α₀ - α₀ + -(p₁ + p₂) * s)))
      (k3 := -((-(p₁ + p₂)) ^ 3 * Real.cos (π - α₀ - α₀ + -(p₁ + p₂) * s))) (by rw [abs_neg]; simpa using mb (pw 3) (hc (π - α₀ - α₀ + -(p₁ + p₂) * s)))
    rw [← abs_neg] at r4
    have r5 := ab (ab (ab r1 r2) r3) r4
    simp only [rayP, sideP]
    refine le_trans (le_of_eq (congrArg abs ?_)) (r5.trans (le_of_eq ?_))
    · ring
    · ring
theorem ray_claim {ws : List WaveCoef} {K : K3 ℝ} (hw : Three ws K) {α₀ Δ p₁ p₂ b₁ b₂ b₃ : ℝ} {x : RN ℝ}
    (s1 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s)) x.n1 b₁)
    (s2 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s)) x.n2 b₂)
    (s3 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) x.n3 b₃) (hx : x.Ok p₁ p₂ b₁ b₂ b₃)
    (hpos : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s) ∧ 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s) ∧
      0 < circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s)))
    (htip : ∀ (O : R2d) (ω : ℝ), circSum (tablePhi ws) O ω α₀ α₀ (π - α₀ - α₀) = excess α₀ α₀ α₀) {l m₀ m₁ κ L : ℝ} (l0 : 0 < l) (l1 : l < 1)
    (hL : (1 - l) ^ 2 / 24 * rayP K x ≤ L) (e0 : κ ^ 2 * L * l ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁)
    (c0 : Claim (tablePhi ws) (α₀ + Δ * l) (α₀ + p₁ * l) (α₀ + p₂ * l) m₀) (c1 : Claim (tablePhi ws) (α₀ + Δ * 1) (α₀ + p₁ * 1) (α₀ + p₂ * 1) m₁)
    {s : ℝ} (hs0 : l ≤ s) (hs1 : s ≤ 1) : Claim (tablePhi ws) (α₀ + Δ * s) (α₀ + p₁ * s) (α₀ + p₂ * s) 0 := by
  intro O ω
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = π - (α₀ + p₁ * s) - (α₀ + p₂ * s) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = ω + A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : R2d, M = O + (circR (α₀ + Δ * s) * Real.cos A) • e ψ := ⟨_, rfl⟩
  obtain ⟨G, G1, G2, G3, G4, cG, hG⟩ := ray_third hw s1 s2 s3 hx hpos M ψ
  have g0 : G 0 = 0 := by
    rw [(hG 0 le_rfl zero_le_one).1]
    simp only [mul_zero, add_zero]
    rw [htip, sub_self]
  have gl : G l ≤ -m₀ := by
    rw [(hG l l0.le l1.le).1]
    linarith [c0 (M - (circR (α₀ + Δ * l) * Real.cos (π - (α₀ + p₁ * l) - (α₀ + p₂ * l))) • e ψ) (ψ - (π - (α₀ + p₁ * l) - (α₀ + p₂ * l)))]
  have g1 : G 1 ≤ -m₁ := by
    rw [(hG 1 zero_le_one le_rfl).1]
    linarith [c1 (M - (circR (α₀ + Δ * 1) * Real.cos (π - (α₀ + p₁ * 1) - (α₀ + p₂ * 1))) • e ψ) (ψ - (π - (α₀ + p₁ * 1) - (α₀ + p₂ * 1)))]
  have hP : 0 ≤ rayP K x := (abs_nonneg _).trans (hG 0 le_rfl zero_le_one).2
  have h := interp3 G G1 G2 G3 G4 (rayP K x) l cG g0 l0 l1 (fun t t0 t1 => (hG t t0 t1).2) s hs0 hs1
  have hb := Cov_.bend (m₀ := m₀ / l) (m₁ := m₁) (L := L) (M := rayP K x / 3) (κ := κ) l1 hs0 hs1 (by positivity) (le_trans (le_of_eq (by ring)) hL)
    ((le_div_iff₀ l0).2 e0) e1
  have hs : 0 < s := l0.trans_le hs0
  have hd : 0 < 1 - l := by linarith
  have k1 : ((1 - s) * (G l / l) + (s - l) * G 1) / (1 - l) ≤ -(((1 - s) * (m₀ / l) + (s - l) * m₁) / (1 - l)) := by
    rw [← neg_div, div_le_div_iff_of_pos_right hd]
    have i1 : G l / l ≤ -(m₀ / l) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right gl l0.le
    have i2 := mul_le_mul_of_nonneg_left i1 (by linarith : 0 ≤ 1 - s)
    have i3 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ s - l)
    linarith
  have k2 := mul_le_mul_of_nonneg_left (k1.trans (by linarith : _ ≤ -(rayP K x / 3 * ((s - l) * (1 - s)) / 2))) hs.le
  have hGs : G s ≤ 0 := by
    refine h.trans ?_
    have i4 : rayP K x * (s * (s - l) * (1 - s)) / 6 = s * (rayP K x / 3 * ((s - l) * (1 - s)) / 2) := by ring
    rw [i4]
    linarith
  rw [(hG s hs.le hs1).1] at hGs
  rw [← hA] at hGs ⊢
  rw [show M - (circR (α₀ + Δ * s) * Real.cos A) • e ψ = O by rw [hM, add_sub_cancel_right], show ψ - A = ω by rw [hψ]; ring] at hGs
  linarith
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.W3.Half
open Real E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S04.V2
namespace E99Hoop.Slim.W3
noncomputable section
namespace Half_
theorem r3 : √3 ^ 2 = 3 ∧ 173205 / 100000 < √3 ∧ √3 < 173206 / 100000 :=
  ⟨Real.sq_sqrt (by norm_num), (Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
theorem kt6 : S18.kt (π / 6) = √3 := by
  rw [S18.kt, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring
theorem kt3 : S18.kt (π / 3) = √3 / 3 := by
  have h := r3
  rw [S18.kt, Real.cos_pi_div_three, Real.sin_pi_div_three, div_eq_iff (by linarith only [h.2.1])]
  linear_combination (-1 / 6) * h.1
theorem above {a : ℝ} (h0 : π / 6 ≤ a) (h1 : a ≤ π / 2) :
    1 / 2 ≤ Real.sin a ∧ 0 ≤ Real.cos a ∧ Real.cos a ≤ √3 / 2 ∧ 0 ≤ S18.kt a ∧ S18.kt a ≤ √3 := by
  have hpi := Real.pi_pos
  have x0 : 1 / 2 ≤ Real.sin a := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hpi]) h1 h0
  have y0 : 0 ≤ Real.cos a := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [hpi, h0]) h1
  have y1 : Real.cos a ≤ √3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hpi]) (by linarith only [hpi, h1]) h0
  have hx : 0 < Real.sin a := by linarith only [x0]
  refine ⟨x0, y0, y1, div_nonneg y0 hx.le, ?_⟩
  rw [S18.kt, div_le_iff₀ hx]
  have h2 := mul_le_mul_of_nonneg_left x0 (Real.sqrt_nonneg 3)
  linarith only [h2, y1]
theorem below {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 25) : 0 < Real.sin (π / 3 - d) ∧ 0 ≤ S18.kt (π / 3 - d) ∧ S18.kt (π / 3 - d) ≤ 634 / 1000 := by
  obtain ⟨-, r1, r2⟩ := r3
  have s1 : Real.sin d ≤ 1 / 25 := (Real.sin_le h0).trans h1
  have s0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, Real.pi_gt_three])
  have c0 : 9992 / 10000 ≤ Real.cos d := by
    have h2 := Real.one_sub_sq_div_two_le_cos (x := d)
    nlinarith only [h2, h0, h1]
  have c1 := Real.cos_le_one d
  have m1 : 173205 / 100000 * (9992 / 10000) ≤ √3 * Real.cos d := mul_le_mul r1.le c0 (by norm_num) (Real.sqrt_nonneg 3)
  have m2 : √3 * Real.sin d ≤ 173206 / 100000 * (1 / 25) := mul_le_mul r2.le s1 s0 (by norm_num)
  have m3 : 0 ≤ √3 * Real.sin d := mul_nonneg (Real.sqrt_nonneg 3) s0
  have hx : Real.sin (π / 3 - d) = √3 * Real.cos d / 2 - Real.sin d / 2 := by
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hy : Real.cos (π / 3 - d) = Real.cos d / 2 + √3 * Real.sin d / 2 := by
    rw [Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have x0 : 0 < Real.sin (π / 3 - d) := by
    rw [hx]
    linarith only [m1, s1]
  refine ⟨x0, div_nonneg (by rw [hy]; linarith only [m3, c0]) x0.le, ?_⟩
  rw [S18.kt, div_le_iff₀ x0, hx, hy]
  linarith only [m1, m2, c1, s1]
theorem i_half : (2 * √3 / 3) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) = 1 := by linear_combination (1 / 3) * r3.1
theorem i_pos : 0 < 2 * √3 / 3 := by linarith only [r3.2.1]
end Half_
open Half_
theorem shortZ_ok : ShortZStmt := by
  intro S D b Δ β hΔ0 hΔ hβ0 hβ hD hb hS0 hS
  obtain ⟨r2, r1, r0⟩ := r3
  have hpi := Real.pi_gt_three
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → _ := fun s s0 s1 => above (a := π / 6 + Δ * s) (by linarith only [mul_nonneg hΔ0 s0])
    (by linarith only [mul_le_of_le_one_right hΔ0 s1, hΔ, hD, hpi])
  have hx : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sin (π / 6 + Δ * s) ≠ 0 := fun s s0 s1 => by
    have h := (hs s s0 s1).1
    exact ne_of_gt (by linarith only [h])
  have v0 : chA (π / 6) Δ β 0 0 = 1 / 2 := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero]
  have v1 : chA (π / 6) Δ β 0 1 = √3 / 2 * β := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt6]
    ring
  have v2 : chA (π / 6) Δ β 0 2 = -((β ^ 2 + 8 * (Δ * β)) / 2) := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt6]
    linear_combination (-(Δ * β)) * r2
  have m0 := mul_nonneg hΔ0 hβ0
  have m1 : Δ * β ≤ D * b := mul_le_mul hΔ hβ hβ0 (hΔ0.trans hΔ)
  have m2 : β ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have m3 := sq_nonneg β
  refine side_of (c := chA (π / 6) Δ β) (i0 := 2 * √3 / 3) (isCh_A hx) (fun s s0 s1 => ?_) hS0 hS ?_ ?_ ?_ (fun s s0 s1 => ?_) i_pos ?_ ?_ ?_
  · show circR (π / 6 + Δ * s) * Real.sin (π / 6 + (Δ + β) * s) = _
    rw [show π / 6 + (Δ + β) * s = π / 6 + Δ * s + β * s by ring]
    exact (Chains.first (hx s s0 s1) (β * s)).1
  · rw [v0, abs_of_pos (by norm_num)]
  · rw [v1, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le hβ0, hβ, hβ0]
  · rw [v2, abs_neg, abs_of_nonneg (by linarith only [m0, m3])]
    linarith only [m1, m2]
  · obtain ⟨-, -, -, k0, k1⟩ := hs s s0 s1
    refine (chA3_le (P := D) (b := b) (K0 := 17321 / 10000) (K1 := 4) (K2 := 4157 / 300) (K3 := 80) (by rwa [abs_of_nonneg hΔ0]) hβ0 hβ s0 s1
      (kD_le k0 k1 (by linarith only [r0]) (by rw [r2]; norm_num) (by rw [r2]; linarith only [r0]) (by rw [r2]; norm_num))).trans (le_of_eq ?_)
    ring
  · rw [v0]
    exact i_half
  · rw [v1]
    linear_combination (-β / 3) * r2
  · rw [v0, v1, v2, show -((β ^ 2 + 8 * (Δ * β)) / 2) * (2 * √3 / 3) + 1 / 2 * (√3 / 2 * β) ^ 2 * (2 * √3 / 3) ^ 3 = -(8 / 3 * (√3 * (Δ * β))) by
      linear_combination (√3 * β ^ 2 / 27 * (√3 ^ 2 + 3)) * r2, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m0, m1, m0]
theorem sideU_ok : SideUStmt := by
  intro S W b g w β γ hw0 hw hβ0 hβ hγ0 hγ e hW hS0 hS
  obtain ⟨r2, r1, r0⟩ := r3
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < Real.sin (π / 3 + -w * s) ∧ 0 ≤ S18.kt (π / 3 + -w * s) ∧ S18.kt (π / 3 + -w * s) ≤ 634 / 1000 := fun s s0 s1 => by
    rw [show π / 3 + -w * s = π / 3 - w * s by ring]
    exact below (mul_nonneg hw0 s0) ((mul_le_of_le_one_right hw0 s1).trans (hw.trans hW))
  have hx : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sin (π / 3 + -w * s) ≠ 0 := fun s s0 s1 => (hs s s0 s1).1.ne'
  have v0 : chA (π / 3) (-w) β 0 0 = 1 / 2 := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero]
  have v1 : chA (π / 3) (-w) β 0 1 = √3 / 6 * β := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt3]
    ring
  have v2 : chA (π / 3) (-w) β 0 2 = 4 / 9 * (β * γ) - β ^ 2 / 18 := by
    simp only [chA, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, S18.kD, kt3]
    linear_combination (w * β / 9) * r2 + (4 * β / 9) * e
  have m0 := mul_nonneg hβ0 hγ0
  have m1 : β * γ ≤ b * g := mul_le_mul hβ hγ hγ0 (hβ0.trans hβ)
  have m2 : β ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have m3 := sq_nonneg β
  refine side_of (c := chA (π / 3) (-w) β) (i0 := 2 * √3 / 3) (isCh_A hx) (fun s s0 s1 => ?_) hS0 hS ?_ ?_ ?_ (fun s s0 s1 => ?_) i_pos ?_ ?_ ?_
  · show circR (π / 3 - w * s) * Real.sin (π / 3 + (β - w) * s) = _
    rw [show π / 3 + (β - w) * s = π / 3 + -w * s + β * s by ring, show π / 3 - w * s = π / 3 + -w * s by ring]
    exact (Chains.first (hx s s0 s1) (β * s)).1
  · rw [v0, abs_of_pos (by norm_num)]
  · rw [v1, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le hβ0, hβ, hβ0]
  · rw [v2]
    exact abs_le.2 ⟨by linarith only [m0, m1, m2, m3], by linarith only [m0, m1, m2, m3]⟩
  · obtain ⟨-, k0, k1⟩ := hs s s0 s1
    refine (chA3_le (P := W) (b := b) (K0 := 634 / 1000) (K1 := 1402 / 1000) (K2 := 1778 / 1000) (K3 := 619 / 100) (by rwa [abs_neg, abs_of_nonneg hw0]) hβ0 hβ s0 s1
      (kD_le k0 k1 le_rfl (by norm_num) (by norm_num) (by norm_num))).trans (le_of_eq ?_)
    ring
  · rw [v0]
    exact i_half
  · rw [v1]
    linear_combination (-β / 9) * r2
  · rw [v0, v1, v2, show (4 / 9 * (β * γ) - β ^ 2 / 18) * (2 * √3 / 3) + 1 / 2 * (√3 / 6 * β) ^ 2 * (2 * √3 / 3) ^ 3 = 8 / 27 * (√3 * (β * γ)) by
      linear_combination (√3 * β ^ 2 / 243 * (√3 ^ 2 + 3)) * r2, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m0, m1, m0]
namespace Half_
theorem circ_sin {a : ℝ} (h : Real.sin a ≠ 0) : circR a * Real.sin a = 1 / 2 := by
  unfold circR
  field_simp
theorem far_id {a : ℝ} (h : Real.sin a ≠ 0) (θ : ℝ) : circR a * Real.sin (2 * a + θ) = Real.cos a * Real.cos θ + (circR a - Real.sin a) * Real.sin θ := by
  have h1 := circ_sin h
  have h2 : Real.cos (2 * a) = 1 - 2 * Real.sin a ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [Real.sin_add, Real.sin_two_mul, h2]
  linear_combination (2 * Real.cos a * Real.cos θ - 2 * Real.sin a * Real.sin θ) * h1
theorem near {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 20) : 0 < Real.sin (π / 6 + d) ∧ |Real.sin (π / 6 + d)| ≤ 11 / 20 ∧ |Real.cos (π / 6 + d)| ≤ 13 / 15 ∧
    |gD (π / 6 + d) 0| ≤ 1 / 2 ∧ |gD (π / 6 + d) 1| ≤ 13 / 5 ∧ |gD (π / 6 + d) 2| ≤ 755 / 100 ∧ |gD (π / 6 + d) 3| ≤ 40 := by
  obtain ⟨r2, r1, r0⟩ := r3
  have hpi := Real.pi_gt_three
  obtain ⟨x0, y0, y1, k0, k1⟩ := above (a := π / 6 + d) (by linarith only [h0]) (by linarith only [h1, hpi])
  have x1 : Real.sin (π / 6 + d) ≤ 11 / 20 := by
    have s1 : Real.sin d ≤ 1 / 20 := (Real.sin_le h0).trans h1
    have s0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, hpi])
    have m : √3 * Real.sin d ≤ 173206 / 100000 * (1 / 20) := mul_le_mul r0.le s1 s0 (by norm_num)
    rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
    linarith only [m, Real.cos_le_one d]
  have hx : 0 < Real.sin (π / 6 + d) := by linarith only [x0]
  have R1 : circR (π / 6 + d) ≤ 1 := by
    rw [circR, div_le_one (by linarith only [hx])]
    linarith only [x0]
  have R0 : 10 / 11 ≤ circR (π / 6 + d) := by
    rw [circR, le_div_iff₀ (by linarith only [hx])]
    linarith only [x1]
  have e0 : gD (π / 6 + d) 0 = circR (π / 6 + d) - Real.sin (π / 6 + d) := rfl
  have e1 : gD (π / 6 + d) 1 = -(circR (π / 6 + d) * S18.kt (π / 6 + d)) - Real.cos (π / 6 + d) := rfl
  have e2 : gD (π / 6 + d) 2 = circR (π / 6 + d) * (1 + 2 * S18.kt (π / 6 + d) ^ 2) + Real.sin (π / 6 + d) := rfl
  have e3 : gD (π / 6 + d) 3 = -(circR (π / 6 + d) * S18.kt (π / 6 + d) * (5 + 6 * S18.kt (π / 6 + d) ^ 2)) + Real.cos (π / 6 + d) := rfl
  rw [e0, e1, e2, e3]
  generalize circR (π / 6 + d) = R at *
  generalize S18.kt (π / 6 + d) = k at *
  generalize Real.sin (π / 6 + d) = x at *
  generalize Real.cos (π / 6 + d) = y at *
  have R00 : 0 ≤ R := by linarith only [R0]
  have kk : k ^ 2 ≤ 3 := (pow_le_pow_left₀ k0 k1 2).trans_eq r2
  have p1 : R * k ≤ 1 * √3 := mul_le_mul R1 k1 k0 zero_le_one
  have p0 : 0 ≤ R * k := mul_nonneg R00 k0
  have q1 : R * (1 + 2 * k ^ 2) ≤ 1 * 7 := mul_le_mul R1 (by linarith only [kk]) (by positivity) zero_le_one
  have q0 : 0 ≤ R * (1 + 2 * k ^ 2) := by positivity
  have t1 : R * k * (5 + 6 * k ^ 2) ≤ 1 * √3 * 23 := mul_le_mul p1 (by linarith only [kk]) (by positivity) (by positivity)
  have t0 : 0 ≤ R * k * (5 + 6 * k ^ 2) := by positivity
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_le.2 ⟨by linarith only [hx], x1⟩
  · exact abs_le.2 ⟨by linarith only [y0], by linarith only [y1, r0]⟩
  · exact abs_le.2 ⟨by linarith only [R0, x1], by linarith only [R1, x0]⟩
  · exact abs_le.2 ⟨by linarith only [p1, y1, r0], by linarith only [p0, y0]⟩
  · exact abs_le.2 ⟨by linarith only [q0, hx], by linarith only [q1, x1]⟩
  · exact abs_le.2 ⟨by linarith only [t1, y0, r0], by linarith only [t0, y1, r0]⟩
end Half_
theorem farZ_ok : FarZStmt := by
  intro S D t l Δ σ hΔ0 hΔ hσ0 hσ hl hD ht hS0 hS
  obtain ⟨r2, r1, r0⟩ := r3
  have hs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → _ := fun s s0 s1 => near (d := Δ * s) (mul_nonneg hΔ0 s0) ((mul_le_of_le_one_right hΔ0 s1).trans (hΔ.trans hD))
  have hR : circR (π / 6) = 1 := by
    rw [circR, Real.sin_pi_div_six]
    norm_num
  have v0 : chB (π / 6) Δ σ 0 0 = √3 / 2 := by
    simp only [chB, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, Real.cos_pi_div_six, mul_one]
  have v1 : chB (π / 6) Δ σ 0 1 = (σ - Δ) / 2 := by
    simp only [chB, gD, S18.rD, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, Real.cos_pi_div_six, Real.sin_pi_div_six, hR]
    ring
  have v2 : chB (π / 6) Δ σ 0 2 = -(√3 / 2 * (Δ ^ 2 + 6 * (Δ * σ) + σ ^ 2)) := by
    simp only [chB, gD, S18.rD, mul_zero, add_zero, Real.sin_zero, Real.cos_zero, Real.cos_pi_div_six, Real.sin_pi_div_six, hR, kt6]
    ring
  have m0 := mul_nonneg hΔ0 hσ0
  have m1 : Δ * σ ≤ D * t := mul_le_mul hΔ hσ hσ0 (hΔ0.trans hΔ)
  have m2 : σ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hσ0 hσ 2
  have m3 : Δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hΔ0 hΔ 2
  have m4 : 0 ≤ Δ ^ 2 + 6 * (Δ * σ) + σ ^ 2 := by positivity
  have t4 : 0 ≤ t ^ 4 := by positivity
  refine side_of (c := chB (π / 6) Δ σ) (i0 := 2) (isCh_B fun s s0 s1 => (hs s s0 s1).1) (fun s s0 s1 => ?_) hS0 hS ?_ ?_ ?_ (fun s s0 s1 => ?_) two_pos ?_ ?_ ?_
  · show circR (π / 6 + Δ * s) * Real.sin (π / 3 + (2 * Δ + σ) * s) = _
    rw [show π / 3 + (2 * Δ + σ) * s = 2 * (π / 6 + Δ * s) + σ * s by ring]
    exact far_id (hs s s0 s1).1.ne' (σ * s)
  · rw [v0, abs_of_nonneg (by positivity)]
    linarith only [r0]
  · rw [v1, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith only [hl]
  · rw [v2, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m4, m1, m2, m3, m4]
  · obtain ⟨-, hX, hY, hg⟩ := hs s s0 s1
    refine (chB3_le (P := D) (t := t) (by rwa [abs_of_nonneg hΔ0]) hσ0 hσ s0 s1 hX hY hg).trans ?_
    linarith only [t4]
  · rw [v0]
    linear_combination (-1) * r2
  · rw [v1]
    ring
  · rw [v0, v1, v2, show -(√3 / 2 * (Δ ^ 2 + 6 * (Δ * σ) + σ ^ 2)) * 2 + √3 / 2 * ((σ - Δ) / 2) ^ 2 * 2 ^ 3 = -(8 * (√3 * (Δ * σ))) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r0.le m0, m1, m0]
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.S04.Dat.A000D
open E99Hoop.PairCert E99Hoop.Slim.S04
namespace E99Hoop.Slim.S04.Dat
def A000 : List (List PanE) := [
  [⟨⟨720896, 384, 16384, 0, 0, 3, 0, 3, 2032172366036992⟩, 1, 1, 1226230342877184⟩],
  [⟨⟨732160, 384, 16384, 0, 0, 3, 0, 3, 1974997761392640⟩, 1, 1, 1172904028930048⟩],
  [⟨⟨743424, 384, 16384, 0, 0, 3, 0, 3, 1954381918371840⟩, 1, 1, 1156411354513408⟩],
  [⟨⟨754688, 384, 16384, 0, 0, 3, 0, 3, 1965377034649600⟩, 1, 1, 1171254761488384⟩],
  [⟨⟨765952, 384, 16384, 0, 0, 3, 0, 3, 1961528743952384⟩, 1, 1, 1170979883581440⟩],
  [⟨⟨777216, 384, 16384, 0, 0, 3, 0, 3, 1921121691631616⟩, 1, 1, 1134421121957888⟩],
  [⟨⟨786432, 384, 16384, 0, 0, 3, 0, 3, 1840032709083136⟩, 1, 1, 1056218357432320⟩],
  [⟨⟨0, 384, 16384, 0, 0, 5, 12, 19, 12928057719390208⟩, 1, 1, 11582255486992384⟩],
  [⟨⟨17408, 384, 16384, 0, 0, 5, 12, 19, 12917062603112448⟩, 1, 2, 11577857440481280⟩],
  [⟨⟨34560, 384, 16384, 0, 0, 5, 12, 19, 12112220091580416⟩, 1, 3, 10808199301038080⟩],
  [⟨⟨52224, 384, 16384, 0, 0, 5, 12, 19, 10504734091771904⟩, 1, 3, 9233698650062848⟩],
  [⟨⟨69376, 384, 16384, 0, 0, 5, 12, 19, 8951124161724416⟩, 1, 3, 7711974557220864⟩]]
end E99Hoop.Slim.S04.Dat
end

section -- E99Hoop.Slim.S04.Dat.A001D
open E99Hoop.PairCert E99Hoop.Slim.S04
namespace E99Hoop.Slim.S04.Dat
def A001 : List (List PanE) := [
  [⟨⟨85760, 384, 16384, 0, 0, 5, 12, 19, 7456887859576832⟩, 1, 3, 6246325557395456⟩],
  [⟨⟨101120, 384, 16384, 0, 0, 5, 12, 19, 6948913487544320⟩, 1, 3, 5763639952801792⟩],
  [⟨⟨116480, 384, 16384, 0, 0, 5, 12, 19, 6035219324862464⟩, 1, 3, 4874135045931008⟩],
  [⟨⟨132096, 384, 16384, 0, 0, 5, 12, 19, 6479422022483968⟩, 1, 3, 5341427487735808⟩],
  [⟨⟨147456, 384, 16384, 0, 0, 5, 12, 19, 6049512976023552⟩, 1, 3, 4933508673830912⟩],
  [⟨⟨163840, 384, 16384, 0, 0, 5, 12, 19, 6566283441078272⟩, 1, 3, 5471169859813376⟩],
  [⟨⟨181248, 384, 16384, 0, 0, 5, 12, 19, 7113840231710720⟩, 1, 3, 6039617371373568⟩],
  [⟨⟨200192, 384, 16384, 0, 0, 5, 12, 19, 7715273092104192⟩, 1, 3, 6663040464322560⟩],
  [⟨⟨218624, 384, 16384, 0, 0, 5, 12, 19, 6500312743411712⟩, 1, 3, 5467871324930048⟩],
  [⟨⟨235520, 384, 16384, 0, 0, 5, 12, 19, 5221580720308224⟩, 1, 3, 4206731487870976⟩],
  [⟨⟨250880, 384, 16384, 0, 0, 5, 12, 19, 5029166185447424⟩, 1, 3, 4029160359985152⟩],
  [⟨⟨267264, 384, 16384, 0, 0, 5, 12, 19, 5468970836557824⟩, 1, 3, 4484358173884416⟩]]
end E99Hoop.Slim.S04.Dat
end
