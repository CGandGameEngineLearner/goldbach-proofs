import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.GraphCore
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-
MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a.Coverage

 
def IsC3Free {n : ℕ} (R : Fin n → Fin n → Bool) : Prop :=
  (∀ u v, R u v = true → R v u = false) ∧
  (∀ u v w, R u v = true → R v w = true → R w u = false)

 
def Iso {n : ℕ} (R₁ R₂ : Fin n → Fin n → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ u v, R₁ (σ u) (σ v) = R₂ u v

theorem Iso.trans {n : ℕ} {R₁ R₂ R₃ : Fin n → Fin n → Bool}
    (h1 : Iso R₁ R₂) (h2 : Iso R₂ R₃) : Iso R₁ R₃ := by
  rcases h1 with ⟨σ₁, hσ₁⟩
  rcases h2 with ⟨σ₂, hσ₂⟩
  exact ⟨σ₂.trans σ₁, fun u v => by simpa [Equiv.trans_apply] using (hσ₁ (σ₂ u) (σ₂ v)).trans (hσ₂ u v)⟩

theorem IsC3Free.comp_perm {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : IsC3Free R) (σ : Equiv.Perm (Fin n)) :
    IsC3Free (fun u v => R (σ u) (σ v)) :=
  ⟨fun u v => h.1 (σ u) (σ v), fun u v w => h.2 (σ u) (σ v) (σ w)⟩

 
def permAt (p i : Nat) : Nat :=
  match i with
  | 0 => Nat.mod p 8
  | 1 => Nat.mod (Nat.div p 8) 8
  | 2 => Nat.mod (Nat.div p 64) 8
  | 3 => Nat.mod (Nat.div p 512) 8
  | 4 => Nat.mod (Nat.div p 4096) 8
  | _ => Nat.mod (Nat.div p 32768) 8

def checkPermIn (n p : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => Nat.blt (permAt p i) n && checkPermIn n p i

def checkPermDistInner (p i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => (!Nat.beq (permAt p i) (permAt p j)) && checkPermDistInner p i j

def checkPermDist (p : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => checkPermDistInner p i i && checkPermDist p i

 
def checkPerm (n p : Nat) : Bool :=
  checkPermIn n p n && checkPermDist p n

theorem exists_perm_of_checkPerm {n p : Nat} (h : checkPerm n p = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (σ i).val = permAt p i.val := by
  simp only [checkPerm, Bool.and_eq_true] at h
  have hin : ∀ i : Nat, i < n → permAt p i < n := by
    suffices ∀ m, checkPermIn n p m = true → ∀ i, i < m → permAt p i < n from this n h.1
    intro m hm
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      simp only [checkPermIn, Bool.and_eq_true, Nat.blt_eq] at hm
      intro i hi
      by_cases him : i = m
      · subst him; exact hm.1
      · exact ih hm.2 i (by omega)
  have hdist : ∀ i j : Nat, j < i → i < n → permAt p i ≠ permAt p j := by
    suffices ∀ m, checkPermDist p m = true → ∀ i j, j < i → i < m → permAt p i ≠ permAt p j from
      this n h.2
    intro m hm
    induction m with
    | zero => intro i _ _ hi; omega
    | succ m ih =>
      simp only [checkPermDist, Bool.and_eq_true] at hm
      have hinner : ∀ k, checkPermDistInner p m k = true → ∀ j, j < k → permAt p m ≠ permAt p j := by
        intro k hk
        induction k with
        | zero => intro j hj; omega
        | succ k ihk =>
          simp only [checkPermDistInner, Bool.and_eq_true, Bool.not_eq_true'] at hk
          intro j hj
          by_cases hjk : j = k
          · subst hjk
            intro heq; rw [heq, Nat.beq_refl] at hk; cases hk.1
          · exact ihk hk.2 j (by omega)
      intro i j hji him
      by_cases hi : i = m
      · rw [hi]; exact hinner m hm.1 j (hi ▸ hji)
      · exact ih hm.2 i j hji (by omega)
  let f : Fin n → Fin n := fun i => ⟨permAt p i.val, hin i.val i.isLt⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : permAt p a.val = permAt p b.val := congrArg Fin.val hab
    by_contra hne
    have hvne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · exact hdist b.val a.val hlt b.isLt hval.symm
    · exact hdist a.val b.val hgt a.isLt hval
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun _ => rfl⟩

def tritAt (ext i : Nat) : Nat :=
  match i with
  | 0 => ext % 3
  | 1 => (ext / 3) % 3
  | 2 => (ext / 9) % 3
  | 3 => (ext / 27) % 3
  | _ => (ext / 81) % 3

def addBitIf1 (row bit t : Nat) : Nat :=
  if Nat.beq t 1 then row + bit else row

 
def extendG6 : Nat → G6 → Nat → G6
  | 1, g, ext =>
    let t0 := tritAt ext 0
    ⟨addBitIf1 g.r0 2 t0, (if Nat.beq t0 2 then 1 else 0), 0, 0, 0, 0⟩
  | 2, g, ext =>
    let t0 := tritAt ext 0; let t1 := tritAt ext 1
    let r2 := (if Nat.beq t0 2 then 1 else 0) + (if Nat.beq t1 2 then 2 else 0)
    ⟨addBitIf1 g.r0 4 t0, addBitIf1 g.r1 4 t1, r2, 0, 0, 0⟩
  | 3, g, ext =>
    let t0 := tritAt ext 0; let t1 := tritAt ext 1; let t2 := tritAt ext 2
    let r3 := (if Nat.beq t0 2 then 1 else 0) + (if Nat.beq t1 2 then 2 else 0) +
              (if Nat.beq t2 2 then 4 else 0)
    ⟨addBitIf1 g.r0 8 t0, addBitIf1 g.r1 8 t1, addBitIf1 g.r2 8 t2, r3, 0, 0⟩
  | 4, g, ext =>
    let t0 := tritAt ext 0; let t1 := tritAt ext 1; let t2 := tritAt ext 2; let t3 := tritAt ext 3
    let r4 := (if Nat.beq t0 2 then 1 else 0) + (if Nat.beq t1 2 then 2 else 0) +
              (if Nat.beq t2 2 then 4 else 0) + (if Nat.beq t3 2 then 8 else 0)
    ⟨addBitIf1 g.r0 16 t0, addBitIf1 g.r1 16 t1, addBitIf1 g.r2 16 t2, addBitIf1 g.r3 16 t3, r4, 0⟩
  | _, g, ext =>
    let t0 := tritAt ext 0; let t1 := tritAt ext 1; let t2 := tritAt ext 2
    let t3 := tritAt ext 3; let t4 := tritAt ext 4
    let r5 := (if Nat.beq t0 2 then 1 else 0) + (if Nat.beq t1 2 then 2 else 0) +
              (if Nat.beq t2 2 then 4 else 0) + (if Nat.beq t3 2 then 8 else 0) +
              (if Nat.beq t4 2 then 16 else 0)
    ⟨addBitIf1 g.r0 32 t0, addBitIf1 g.r1 32 t1, addBitIf1 g.r2 32 t2,
     addBitIf1 g.r3 32 t3, addBitIf1 g.r4 32 t4, r5⟩

def checkIsoV (src dst : G6) (p u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 => (src.edge (permAt p u) (permAt p v) == dst.edge u v) && checkIsoV src dst p u v

def checkIsoU (n : Nat) (src dst : G6) (p : Nat) : Nat → Bool
  | 0 => true
  | u + 1 => checkIsoV src dst p u n && checkIsoU n src dst p u

def checkIsoEdges (n : Nat) (src dst : G6) (p : Nat) : Bool :=
  checkIsoU n src dst p n

def checkWitness (n N : Nat) (getRep : Nat → G6) (eg : G6) (w : Nat) : Bool :=
  let payload := Nat.div w 2
  if Nat.beq (Nat.mod w 2) 0 then
    let a := Nat.mod payload 8
    let b := Nat.mod (Nat.div payload 8) 8
    let c := Nat.mod (Nat.div payload 64) 8
    Nat.blt a n && Nat.blt b n && Nat.blt c n &&
      eg.edge a b && eg.edge b c && eg.edge c a
  else
    let j := Nat.mod payload 8192
    let p := Nat.div payload 8192
    Nat.blt j N && checkPerm n p && checkIsoEdges n eg (getRep j) p

theorem checkIsoEdges_sound {n : Nat} {src dst : G6} {p : Nat}
    (h : checkIsoEdges n src dst p = true) :
    ∀ u v : Fin n, src.edge (permAt p u.val) (permAt p v.val) = dst.edge u.val v.val := by
  suffices ∀ m, checkIsoU n src dst p m = true →
      ∀ u, u < m → ∀ v, v < n → src.edge (permAt p u) (permAt p v) = dst.edge u v from
    fun u v => this n h u.val u.isLt v.val v.isLt
  intro m hm
  induction m with
  | zero => intro u hu; omega
  | succ m ih =>
    simp only [checkIsoU, Bool.and_eq_true] at hm
    have hv : ∀ k, checkIsoV src dst p m k = true →
        ∀ v, v < k → src.edge (permAt p m) (permAt p v) = dst.edge m v := by
      intro k hk
      induction k with
      | zero => intro v hv; omega
      | succ k ihk =>
        simp only [checkIsoV, Bool.and_eq_true, beq_iff_eq] at hk
        intro v hv
        by_cases hvk : v = k
        · subst hvk; exact hk.1
        · exact ihk hk.2 v (by omega)
    intro u hu v hvn
    by_cases hum : u = m
    · subst hum; exact hv n hm.1 v hvn
    · exact ih hm.2 u (by omega) v hvn

theorem checkWitness_sound {n N : Nat} {getRep : Nat → G6} {eg : G6} {w : Nat}
    (R : Fin n → Fin n → Bool)
    (hR : IsC3Free R)
    (hRel : ∀ u v : Fin n, eg.edge u.val v.val = R u v)
    (hw : checkWitness n N getRep eg w = true) :
    ∃ j : Fin N, Iso R (fun u v => (getRep j.val).edge u.val v.val) := by
  unfold checkWitness at hw
  dsimp only at hw
  split at hw
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hw
    rcases hw with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hbc⟩, hca⟩
    let fa : Fin n := ⟨Nat.mod (Nat.div w 2) 8, ha⟩
    let fb : Fin n := ⟨Nat.mod (Nat.div (Nat.div w 2) 8) 8, hb⟩
    let fc : Fin n := ⟨Nat.mod (Nat.div (Nat.div w 2) 64) 8, hc⟩
    have h1 : R fa fb = true := (hRel fa fb).symm.trans hab
    have h2 : R fb fc = true := (hRel fb fc).symm.trans hbc
    have h3 : R fc fa = true := (hRel fc fa).symm.trans hca
    have hfalse := hR.2 fa fb fc h1 h2
    rw [h3] at hfalse
    cases hfalse
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hw
    rcases hw with ⟨⟨hj, hperm⟩, hedges⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_checkPerm hperm
    refine ⟨⟨Nat.mod (Nat.div w 2) 8192, hj⟩, σ, fun u v => ?_⟩
    have h1 := checkIsoEdges_sound hedges u v
    rw [← hσ u, ← hσ v, hRel (σ u) (σ v)] at h1
    exact h1

def checkAllExt (k N : Nat) (getRep : Nat → G6) (g : G6) : Nat → List Nat → Bool
  | _, [] => true
  | ext, w :: ws => checkWitness (k + 1) N getRep (extendG6 k g ext) w && checkAllExt k N getRep g (ext + 1) ws

theorem checkAllExt_sound {k N : Nat} {getRep : Nat → G6} {g : G6}
    {ws : List Nat} {base : Nat}
    (h : checkAllExt k N getRep g base ws = true)
    {idx : Nat} (hidx : idx < ws.length) :
    ∃ w, checkWitness (k + 1) N getRep (extendG6 k g (base + idx)) w = true := by
  induction ws generalizing base idx with
  | nil => simp at hidx
  | cons w ws ih =>
    simp only [checkAllExt, Bool.and_eq_true] at h
    cases idx with
    | zero => exact ⟨w, by simpa using h.1⟩
    | succ idx' =>
      simp only [List.length_cons] at hidx
      obtain ⟨w', hw'⟩ := ih h.2 (idx := idx') (by omega)
      exact ⟨w', by rwa [show base + 1 + idx' = base + (idx' + 1) by omega] at hw'⟩

theorem checkAllExt_sound0 {k N : Nat} {getRep : Nat → G6} {g : G6}
    {ws : List Nat} (h : checkAllExt k N getRep g 0 ws = true)
    {ext : Nat} (hext : ext < ws.length) :
    ∃ w, checkWitness (k + 1) N getRep (extendG6 k g ext) w = true := by
  have h1 := checkAllExt_sound h hext
  rwa [Nat.zero_add] at h1

theorem checkAllExt_sound_off {k N : Nat} {getRep : Nat → G6} {g : G6}
    {ws : List Nat} {base ext : Nat}
    (h : checkAllExt k N getRep g base ws = true)
    (hlo : base ≤ ext) (hhi : ext - base < ws.length) :
    ∃ w, checkWitness (k + 1) N getRep (extendG6 k g ext) w = true := by
  have h1 := checkAllExt_sound h hhi
  rwa [show base + (ext - base) = ext by omega] at h1

def extCodeStd : (k : Nat) → (Fin (k + 1) → Fin (k + 1) → Bool) → Nat
  | 1, R => pairTrit (R 0 1) (R 1 0)
  | 2, R => pairTrit (R 0 2) (R 2 0) + 3 * pairTrit (R 1 2) (R 2 1)
  | 3, R => pairTrit (R 0 3) (R 3 0) + 3 * (pairTrit (R 1 3) (R 3 1) + 3 * pairTrit (R 2 3) (R 3 2))
  | 4, R => pairTrit (R 0 4) (R 4 0) + 3 * (pairTrit (R 1 4) (R 4 1) +
      3 * (pairTrit (R 2 4) (R 4 2) + 3 * pairTrit (R 3 4) (R 4 3)))
  | 5, R => pairTrit (R 0 5) (R 5 0) + 3 * (pairTrit (R 1 5) (R 5 1) +
      3 * (pairTrit (R 2 5) (R 5 2) + 3 * (pairTrit (R 3 5) (R 5 3) + 3 * pairTrit (R 4 5) (R 5 4))))
  | _, _ => 0

theorem extCodeStd_lt (k : Nat) (hk : 1 ≤ k ∧ k ≤ 5) (R : Fin (k + 1) → Fin (k + 1) → Bool) :
    extCodeStd k R < 3 ^ k := by
  have ht : ∀ a b, pairTrit a b < 3 := fun a b => by cases a <;> cases b <;> decide
  rcases hk with ⟨h1, h5⟩
  interval_cases k
  · exact ht (R 0 1) (R 1 0)
  · simp only [extCodeStd]; have := ht (R 0 2) (R 2 0); have := ht (R 1 2) (R 2 1); omega
  · simp only [extCodeStd]; have := ht (R 0 3) (R 3 0); have := ht (R 1 3) (R 3 1)
    have := ht (R 2 3) (R 3 2); omega
  · simp only [extCodeStd]; have := ht (R 0 4) (R 4 0); have := ht (R 1 4) (R 4 1)
    have := ht (R 2 4) (R 4 2); have := ht (R 3 4) (R 4 3); omega
  · simp only [extCodeStd]; have := ht (R 0 5) (R 5 0); have := ht (R 1 5) (R 5 1)
    have := ht (R 2 5) (R 5 2); have := ht (R 3 5) (R 5 3); have := ht (R 4 5) (R 5 4); omega

def validRows (k : Nat) (g : G6) : Bool :=
  let lim := match k with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | _ => 64
  (if Nat.blt 0 k then Nat.blt g.r0 lim else true) &&
  (if Nat.blt 1 k then Nat.blt g.r1 lim else true) &&
  (if Nat.blt 2 k then Nat.blt g.r2 lim else true) &&
  (if Nat.blt 3 k then Nat.blt g.r3 lim else true) &&
  (if Nat.blt 4 k then Nat.blt g.r4 lim else true)

private theorem nat_beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem bit6_eq_decide (r v : Nat) :
    bit6 r v = decide (((match v with | 0 => r | 1 => r / 2 | 2 => r / 4 | 3 => r / 8 | 4 => r / 16 | _ => r / 32) % 2) = 1) := by
  match v with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => exact nat_beq_eq_decide _ 1

private theorem bit6_add_pow2_lt {r k v : Nat} (hr : r < 2 ^ k) (hk : k ≤ 5) (hv : v < k) :
    bit6 (r + 2 ^ k) v = bit6 r v := by
  rw [bit6_eq_decide, bit6_eq_decide]
  interval_cases k <;> interval_cases v <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [decide_eq_true_eq] <;> omega

private theorem bit6_add_pow2_eq {r k : Nat} (hr : r < 2 ^ k) (hk : k ≤ 5) :
    bit6 (r + 2 ^ k) k = true := by
  rw [bit6_eq_decide]
  interval_cases k <;> simp only [decide_eq_true_eq] <;> omega

private theorem bit6_lt_pow2_eq_false {r k : Nat} (hr : r < 2 ^ k) (hk : k ≤ 5) :
    bit6 r k = false := by
  rw [bit6_eq_decide]
  interval_cases k <;> simp only [decide_eq_false_iff_not] <;> omega

private theorem pairTrit_eq_one_iff (a b : Bool) (h : a = true → b = false) :
    Nat.beq (pairTrit a b) 1 = a := by
  cases a <;> cases b <;> simp_all [pairTrit] <;> rfl

private theorem pairTrit_eq_two_iff (a b : Bool) (h : a = true → b = false) :
    Nat.beq (pairTrit a b) 2 = b := by
  cases a <;> cases b <;> simp_all [pairTrit] <;> rfl

private theorem tritAt_pack5 (a0 a1 a2 a3 a4 : Nat) (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3)
    (h3 : a3 < 3) (h4 : a4 < 3) :
    let e := a0 + 3 * (a1 + 3 * (a2 + 3 * (a3 + 3 * a4)))
    tritAt e 0 = a0 ∧ tritAt e 1 = a1 ∧ tritAt e 2 = a2 ∧ tritAt e 3 = a3 ∧ tritAt e 4 = a4 := by
  simp only [tritAt]; refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem tritAt_extCodeStd (k : Nat) (hk : 1 ≤ k ∧ k ≤ 5)
    (R : Fin (k + 1) → Fin (k + 1) → Bool) (u : Fin k) :
    tritAt (extCodeStd k R) u.val = pairTrit (R u.castSucc (Fin.last k)) (R (Fin.last k) u.castSucc) := by
  have ht : ∀ a b, pairTrit a b < 3 := fun a b => by cases a <;> cases b <;> decide
  rcases hk with ⟨h1, h5⟩
  interval_cases k
  · have h := tritAt_pack5 (pairTrit (R 0 1) (R 1 0)) 0 0 0 0 (ht _ _) (by omega) (by omega) (by omega) (by omega)
    fin_cases u; exact h.1
  · have h := tritAt_pack5 (pairTrit (R 0 2) (R 2 0)) (pairTrit (R 1 2) (R 2 1)) 0 0 0 (ht _ _) (ht _ _) (by omega) (by omega) (by omega)
    fin_cases u
    · exact h.1
    · exact h.2.1
  · have h := tritAt_pack5 (pairTrit (R 0 3) (R 3 0)) (pairTrit (R 1 3) (R 3 1)) (pairTrit (R 2 3) (R 3 2)) 0 0 (ht _ _) (ht _ _) (ht _ _) (by omega) (by omega)
    fin_cases u
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  · have h := tritAt_pack5 (pairTrit (R 0 4) (R 4 0)) (pairTrit (R 1 4) (R 4 1)) (pairTrit (R 2 4) (R 4 2)) (pairTrit (R 3 4) (R 4 3)) 0 (ht _ _) (ht _ _) (ht _ _) (ht _ _) (by omega)
    fin_cases u
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  · have h := tritAt_pack5 (pairTrit (R 0 5) (R 5 0)) (pairTrit (R 1 5) (R 5 1)) (pairTrit (R 2 5) (R 5 2)) (pairTrit (R 3 5) (R 5 3)) (pairTrit (R 4 5) (R 5 4)) (ht _ _) (ht _ _) (ht _ _) (ht _ _) (ht _ _)
    fin_cases u
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2

private theorem extendG6_row_cast (k : Nat) (hk : 1 ≤ k ∧ k ≤ 5) (g : G6) (ext : Nat) (u : Fin k) :
    (extendG6 k g ext).row u.val =
      if Nat.beq (tritAt ext u.val) 1 then g.row u.val + 2 ^ k else g.row u.val := by
  rcases hk with ⟨h1, h5⟩
  interval_cases k <;> fin_cases u <;> rfl

private theorem extendG6_bit_last (k : Nat) (hk : 1 ≤ k ∧ k ≤ 5) (g : G6) (ext : Nat) (v : Fin (k + 1)) :
    (extendG6 k g ext).edge k v.val =
      if v.val < k then Nat.beq (tritAt ext v.val) 2 else false := by
  have hb5 : ∀ (b0 b1 b2 b3 b4 : Bool) (w : Fin 6),
      bit6 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
            (if b3 then 8 else 0) + (if b4 then 16 else 0)) w.val =
      match w.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => false := by
    intro b0 b1 b2 b3 b4 w
    fin_cases w <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
  rcases hk with ⟨h1, h5⟩
  interval_cases k
  · fin_cases v
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) false false false false 0
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) false false false false 1
  · fin_cases v
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) false false false 0
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) false false false 1
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) false false false 2
  · fin_cases v
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) false false 0
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) false false 1
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) false false 2
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) false false 3
  · fin_cases v
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) false 0
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) false 1
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) false 2
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) false 3
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) false 4
  · fin_cases v
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) (Nat.beq (tritAt ext 4) 2) 0
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) (Nat.beq (tritAt ext 4) 2) 1
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) (Nat.beq (tritAt ext 4) 2) 2
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) (Nat.beq (tritAt ext 4) 2) 3
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) (Nat.beq (tritAt ext 4) 2) 4
    · simpa [G6.edge, G6.row, extendG6] using hb5 (Nat.beq (tritAt ext 0) 2) (Nat.beq (tritAt ext 1) 2) (Nat.beq (tritAt ext 2) 2) (Nat.beq (tritAt ext 3) 2) (Nat.beq (tritAt ext 4) 2) 5

theorem extendG6_edge_eq (k : Nat) (hk : 1 ≤ k ∧ k ≤ 5)
    (g : G6) (hg : validRows k g = true)
    (R : Fin (k + 1) → Fin (k + 1) → Bool) (hR : IsC3Free R)
    (hagree : ∀ u v : Fin k, g.edge u.val v.val = R u.castSucc v.castSucc) :
    ∀ u v : Fin (k + 1), (extendG6 k g (extCodeStd k R)).edge u.val v.val = R u v := by
  have hirr : ∀ u : Fin (k + 1), R u u = false := by
    intro u; cases h : R u u
    · rfl
    · exact absurd h (by rw [hR.1 u u h]; decide)
  have hrow_lt : ∀ u : Fin k, g.row u.val < 2 ^ k := by
    intro u; rcases hk with ⟨h1, h5⟩
    interval_cases k <;> fin_cases u <;> simp [validRows, Nat.blt_eq, G6.row] at hg ⊢ <;> omega
  intro u v
  cases u using Fin.lastCases with
  | last =>
    rw [Fin.val_last, extendG6_bit_last k hk g (extCodeStd k R) v]
    cases v using Fin.lastCases with
    | last => simp [hirr (Fin.last k)]
    | cast v' =>
      simp only [Fin.val_castSucc, v'.isLt, ↓reduceIte]
      rw [tritAt_extCodeStd k hk R v']
      exact pairTrit_eq_two_iff _ _ (hR.1 v'.castSucc (Fin.last k))
  | cast u' =>
    simp only [G6.edge, Fin.val_castSucc]
    rw [extendG6_row_cast k hk g (extCodeStd k R) u', tritAt_extCodeStd k hk R u',
      pairTrit_eq_one_iff _ _ (hR.1 u'.castSucc (Fin.last k))]
    cases v using Fin.lastCases with
    | last =>
      rw [Fin.val_last]
      cases h : R u'.castSucc (Fin.last k)
      · simpa using bit6_lt_pow2_eq_false (hrow_lt u') hk.2
      · simpa using bit6_add_pow2_eq (hrow_lt u') hk.2
    | cast v' =>
      rw [Fin.val_castSucc]
      have hag := hagree u' v'
      simp only [G6.edge] at hag
      cases h : R u'.castSucc (Fin.last k)
      · simpa using hag
      · simpa [bit6_add_pow2_lt (hrow_lt u') hk.2 v'.isLt] using hag

def liftPerm {k : Nat} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  { toFun := Fin.lastCases (Fin.last k) (fun i => (σ i).castSucc)
    invFun := Fin.lastCases (Fin.last k) (fun i => (σ.symm i).castSucc)
    left_inv := fun x => by cases x using Fin.lastCases <;> simp
    right_inv := fun x => by cases x using Fin.lastCases <;> simp }

theorem coverage_step {k M N : Nat} (hk : 1 ≤ k ∧ k ≤ 5)
    (getPrev getNext : Nat → G6)
    (hPrev : ∀ R : Fin k → Fin k → Bool, IsC3Free R →
      ∃ i : Fin M, Iso R (fun u v => (getPrev i.val).edge u.val v.val))
    (hStep : ∀ i : Fin M, validRows k (getPrev i.val) = true ∧
      ∀ ext, ext < 3 ^ k → ∃ w, checkWitness (k + 1) N getNext (extendG6 k (getPrev i.val) ext) w = true) :
    ∀ R : Fin (k + 1) → Fin (k + 1) → Bool, IsC3Free R →
      ∃ j : Fin N, Iso R (fun u v => (getNext j.val).edge u.val v.val) := by
  intro R hR
  let Rsub : Fin k → Fin k → Bool := fun u v => R u.castSucc v.castSucc
  have hRsub : IsC3Free Rsub :=
    ⟨fun u v => hR.1 u.castSucc v.castSucc, fun u v w => hR.2 u.castSucc v.castSucc w.castSucc⟩
  obtain ⟨i, σ, hσ⟩ := hPrev Rsub hRsub
  let σ' := liftPerm σ
  let R' : Fin (k + 1) → Fin (k + 1) → Bool := fun u v => R (σ' u) (σ' v)
  have hIso1 : Iso R R' := ⟨σ', fun _ _ => rfl⟩
  have hR' : IsC3Free R' := hR.comp_perm σ'
  have hagree : ∀ u v : Fin k, (getPrev i.val).edge u.val v.val = R' u.castSucc v.castSucc := by
    intro u v
    simpa [R', σ', liftPerm, Rsub] using (hσ u v).symm
  obtain ⟨hval, hExt⟩ := hStep i
  obtain ⟨w, hw⟩ := hExt (extCodeStd k R') (extCodeStd_lt k hk R')
  have hedge := extendG6_edge_eq k hk (getPrev i.val) hval R' hR' hagree
  obtain ⟨j, hIso2⟩ := checkWitness_sound R' hR' hedge hw
  exact ⟨j, hIso1.trans hIso2⟩

end HknPort.CH96a.Coverage
