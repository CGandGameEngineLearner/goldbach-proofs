import Mathlib
import Conjectures.Erdos.P99.Part066
import Conjectures.Erdos.P99.Part067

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

section -- E99Hoop.Slim.S02.K32_A_h9_768
namespace E99Hoop.Slim.S02.Kn71
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S02.Kn
set_option maxRecDepth 1000000 in
def p256 : Nat := Nat.pow 2 256
set_option maxRecDepth 1000000 in
def p65536 : Nat := Nat.pow p256 256
set_option maxRecDepth 1000000 in
def pow2F (n : Nat) : Nat := @Bool.rec (fun _ => Nat) (@Bool.rec (fun _ => Nat) (Nat.mul (Nat.pow p65536 (Nat.div n 65536)) (Nat.mul (Nat.pow p256 (Nat.mod (Nat.div n 256) 256)) (Nat.pow 2 (Nat.mod n 256)))) (Nat.mul (Nat.pow p256 (Nat.div n 256)) (Nat.pow 2 (Nat.mod n 256))) (Nat.blt n 65536)) (Nat.pow 2 n) (Nat.blt n 256)
set_option maxRecDepth 1000000 in
def catLF (w : Nat) (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul ih (pow2F w))) l
set_option maxRecDepth 1000000 in
def repF (w k : Nat) : Nat := Nat.div (Nat.sub (pow2F (Nat.mul w k)) 1) (Nat.sub (pow2F w) 1)
set_option maxRecDepth 1000000 in
def conF (P : Par) : Con :=
  let B : Nat → Nat := fun k => pow2F (Nat.mul P.F k)
  let n : Nat := Nat.mul P.c P.nc
  let b0 : Nat := pow2F (Nat.add P.su 1)
  let bE : Nat := pow2F (Nat.add P.se 1)
  let gb : Nat := pow2F (Nat.add P.sm 2)
  let sX : Nat := Nat.sub (Nat.add P.sm (Nat.add P.se 1)) P.sx
  let tau : Nat := Nat.sub (Nat.add 20 P.ff) P.L
  { nn := Nat.mul 12 (pow2F P.L), mm := Nat.div (Nat.mul 12 (pow2F P.L)) n, tau := tau, st := Nat.div (Nat.mul 12 (pow2F 20)) n, ff := P.ff, FF := P.F, w6 := Nat.mul 6 (pow2F (Nat.sub (Nat.mul 3 tau) P.sw)), w2 := Nat.mul 2 (pow2F (Nat.sub (Nat.mul 3 tau) P.sw)), c := P.c, nc := P.nc, nc3 := Nat.div P.nc 3, fc := Nat.mul P.F P.c, mc := Nat.sub (B P.c) 1, r1 := repF P.F P.c, rn := repF P.F n, su := P.su, b1 := Nat.mul b0 (repF P.F P.c), topD := Nat.sub (B P.c) (Nat.mul b0 (repF P.F P.c)), r46 := repF (Nat.mul 46 P.F) P.c, m47 := Nat.mul (Nat.sub (B 1) 1) (repF (Nat.mul 47 P.F) P.c), topS := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul b0 (repF (Nat.mul 47 P.F) P.c)), kpD := Nat.mul (Nat.add (Nat.mul b0 (pow2F P.su)) (pow2F (Nat.sub P.su 1))) (repF P.F (Nat.add (Nat.mul 48 P.c) 1)), m48D := Nat.mul (Nat.sub (pow2F (Nat.add P.su 2)) 1) (repF (Nat.mul 48 P.F) P.c), q47 := Nat.sub (B 47) 1, mU := Nat.mul (Nat.sub (pow2F (Nat.add P.su 2)) 1) (repF P.F n), kU := Nat.mul (Nat.add (Nat.mul (pow2F (Nat.add P.su 1)) b0) (pow2F P.su)) (repF P.F n), r45 := repF (Nat.mul 45 P.F) P.c, m46 := Nat.mul (Nat.sub (B 1) 1) (repF (Nat.mul 46 P.F) P.c), topQ := Nat.sub (B (Nat.mul 46 P.c)) (Nat.mul b0 (repF (Nat.mul 46 P.F) P.c)), kpE := Nat.mul (Nat.add (pow2F (Nat.add (Nat.mul 2 P.su) 1)) (pow2F (Nat.sub (Nat.sub (Nat.mul 2 P.su) P.se) 1))) (repF P.F (Nat.add (Nat.mul 47 P.c) 1)), shE := Nat.sub (Nat.mul 2 P.su) P.se, m47E := Nat.mul (Nat.sub (pow2F (Nat.add P.se 2)) 1) (repF (Nat.mul 47 P.F) P.c), topE := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul bE (repF (Nat.mul 47 P.F) P.c)), s47 := Nat.mul 47 P.F, fn := Nat.mul P.F n, gk := 0, sw := P.sw, mG := 0, topG := Nat.sub (B P.c) (Nat.mul gb (repF P.F P.c)), kpX := Nat.mul (Nat.add (pow2F (Nat.sub P.F 2)) (pow2F (Nat.sub sX 1))) (repF P.F (Nat.add (Nat.mul 48 P.c) 1)), shX := sX, m48X := Nat.mul (Nat.sub (pow2F (Nat.sub P.F sX)) 1) (repF (Nat.mul 48 P.F) P.c), bX := pow2F (Nat.sub (Nat.sub P.F 2) sX), tt := P.tt, t48 := 0, r48 := 0, rc := 0, kY := 0, k0 := 0, w48 := Nat.mul (Nat.mul 48 P.F) P.c, s48 := Nat.mul 48 P.F, m3 := 0, rA := 0, topA := 0, top := 0 }
set_option maxRecDepth 1000000 in
def blockQF (F S J b z : Nat) : Pr := (fun l : List Cs => Pr.mk (catLF F (mapL (fun w : Cs => rnd S w.c) l)) (catLF F (mapL (fun w : Cs => rnd S w.s) l))) (turnsL (stepC J) b (csGo (tabAt J) (Nat.mul b z)))
set_option maxRecDepth 1000000 in
def quarterF (F S J b m : Nat) : Pr := (fun l : List Pr => Pr.mk (catLF (Nat.mul F b) (mapL Pr.re l)) (catLF (Nat.mul F b) (mapL Pr.im l))) (mapL (blockQF F S J b) (iota 0 m))
set_option maxRecDepth 1000000 in
def rowCF (F S q u v : Nat) : Nat := Nat.sub (Nat.add (Nat.add (Nat.mul S (repF F (Nat.mul 4 q))) u) (Nat.mul v (pow2F (Nat.mul F (Nat.mul 3 q))))) (Nat.add (Nat.mul v (pow2F (Nat.mul F q))) (Nat.mul u (pow2F (Nat.mul F (Nat.mul 2 q)))))
set_option maxRecDepth 1000000 in
def rowSnF (F S q u v : Nat) : Nat := Nat.sub (Nat.add (Nat.add (Nat.mul S (repF F (Nat.mul 4 q))) v) (Nat.mul u (pow2F (Nat.mul F q)))) (Nat.add (Nat.mul v (pow2F (Nat.mul F (Nat.mul 2 q)))) (Nat.mul u (pow2F (Nat.mul F (Nat.mul 3 q)))))
set_option maxRecDepth 1000000 in
def baseRF (Q : Par) (k : CP) (co si N mm h r : Nat) : List Pr := (fun l : List (List Nat) => zipL (fun (i β : Nat) => (fun x : Nat => Pr.mk x (Nat.sub (Nat.mul (Nat.mul 2 β) (repF Q.F h)) x)) (catLF Q.F (mapL (fun b : List Nat => nthL 0 b i) l))) (iota 0 7) (biases k)) (mapL (fun i : Nat => baseD k co si N (Nat.add r (Nat.mul mm i))) (iota 0 h))
set_option maxRecDepth 1000000 in
def sgEOff (Q : Par) : Pr := (fun (p2_47 r47 : Nat) => Pr.mk (Nat.sub p2_47 (Nat.mul (Nat.mul 3 (pow2F Q.se)) r47)) (Nat.sub p2_47 (Nat.mul (pow2F (Nat.add Q.se 1)) r47))) (pow2F (Nat.mul (Nat.mul 47 Q.F) Q.c)) (repF (Nat.mul 47 Q.F) Q.c)
set_option maxRecDepth 1000000 in
def sgEF (eOff e : Pr) : Pr := Pr.mk (Nat.add e.re eOff.re) (Nat.add e.im eOff.im)
set_option maxRecDepth 1000000 in
def cutsF (KQ : Con) (eOff G : Pr) (e : List Pr) : List Pr := mapL (cutX KQ) (prodC KQ G (mapL (sgEF eOff) e))
set_option maxRecDepth 1000000 in
def joinF (pJ mJ : Nat) (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add (Nat.mod a mJ) (Nat.mul ih pJ)) l
set_option maxRecDepth 1000000 in
def offFF (Q : Par) (f : Nat) : Off := (fun w : Cs => (fun g : Nat → Nat => Off.mk f (g w.c) (g w.s)) (fun v : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (pow2F (Nat.add Q.su 1)) 7952612221854180428156873215033002147388781540663) v) (Nat.mul 3 (pow2F 320))) (Nat.mul 6 (pow2F 320)))) (csU f)
set_option maxRecDepth 1000000 in
def poleRF (K : List ℕ) (k : CP) (h : Nat) (w : IntWave) (x : ℤ) : Nat := catLF (Nat.mul k.F h) (mapL (fun j : ℤ => (fun z : ℤ => Nat.sub (Nat.add (pow2F k.sm) (Kn.poleN K k w (Int.toNat z))) (Kn.poleN K k w (Int.toNat (Int.neg z)))) (Int.mul x j)) (jas w))
set_option maxRecDepth 1000000 in
def rowOF (K : List ℕ) (k : CP) (pJ mJ bJ bP h r : Nat) (w : IntWave) (x : ℤ) (l : List Nat) : Nat := @Nat.rec (fun _ => Nat) (Nat.sub (Nat.add (joinF pJ mJ l) (poleRF K k h w x)) (Nat.add bJ bP)) (fun _ _ => Nat.sub (joinF pJ mJ l) bJ) r
set_option maxRecDepth 1000000 in
def waveFF (K : List ℕ) (Q : Par) (k : CP) (KQ : Con) (eOff : Pr) (pJ mJ bJ bP rG1 rG2 mG h r : Nat) (R : List Pr) (w : IntWave) (e : List Pr) : Pr := (fun l : List Pr => Pr.mk (rowOF K k pJ mJ bJ bP h r w w.c.1 (mapL Pr.re l)) (rowOF K k pJ mJ bJ bP h r w w.c.2 (mapL Pr.im l))) (cutsF KQ eOff (Pr.mk (Nat.mul rG1 (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul (Kn.mu K k w) (comb (coefs (fun z : ℤ × ℤ => z.2) w) R)) rG2) (Nat.mul (Nat.mul (Kn.mu K k w) (biasS (coefs (fun z : ℤ × ℤ => z.2) w) (biases k))) (repF Q.F h))) k.t) mG)) (Nat.mul rG1 (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul (Kn.mu K k w) (comb (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) R)) rG2) (Nat.mul (Nat.mul (Kn.mu K k w) (biasS (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) (biases k))) (repF Q.F h))) k.t) mG))) e)
set_option maxRecDepth 1000000 in
def classFF (K : List ℕ) (Q : Par) (k : CP) (KQ : Con) (eOff : Pr) (pJ mJ bJ bP rG1 rG2 mG : Nat) (G : Glob) (gs : List (List IntWave)) (co si N mm h r : Nat) : List (List Pr) := (fun (R : List Pr) (o : Off) => zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveFF K Q k KQ eOff pJ mJ bJ bP rG1 rG2 mG h r R) g e) gs (eTable KQ G.groups (mapL (powers KQ G.cs G.sn G.cl G.sl G.one G.zero) (wChunks KQ G.sinT G.cosT o.x1 o.x2)))) (baseRF Q k co si N mm h r) (offFF Q (Nat.mul r (pow2F (Nat.sub 20 Q.L))))
set_option maxRecDepth 1000000 in
def circKF (K : List ℕ) (Q : Par) (k : CP) (G : Glob) (gs : List (List IntWave)) : Circ := (fun (KQ : Con) (eOff : Pr) (q : Pr) (N n : Nat) => (fun (h pJ mJ bJ bP : Nat) => (fun (rG1 rG2 mG co si : Nat) => mapL (classFF K Q k KQ eOff pJ mJ bJ bP rG1 rG2 mG G gs co si N (Nat.div N n) h) (iota 0 (Nat.div N n))) (repF (Nat.mul h Q.F) 6) (Nat.mul (Nat.add (pow2F (Nat.add (Nat.add Q.sm 2) k.t)) (pow2F (Nat.sub k.t 1))) (repF Q.F h)) (Nat.mul (Nat.sub (pow2F (Nat.add Q.sm 3)) 1) (repF Q.F h)) (rowCF k.F0 (pow2F k.s) (Nat.mul k.b0 k.m0) q.re q.im) (rowSnF k.F0 (pow2F k.s) (Nat.mul k.b0 k.m0) q.re q.im)) (Nat.div n 6) (pow2F (Nat.mul k.F Q.c)) (Nat.sub (pow2F (Nat.sub (Nat.mul 48 Q.F) k.F)) 1) (Nat.mul (Nat.sub (pow2F (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (pow2F k.sm)) (repF k.F n)) (Nat.mul (pow2F k.sm) (repF (Nat.mul k.F (Nat.div n 6)) 6))) (conF Q) (sgEOff Q) (quarterF k.F0 (pow2F k.s) Q.L k.b0 k.m0) (Nat.mul 12 (pow2F Q.L)) (Nat.mul Q.c Q.nc)
set_option maxRecDepth 1000000 in
def globFF (P : Par) (J b m M : Nat) (tr : Trig) (groups : List (List PairCert.Wave)) : Glob := (fun (q : Pr) (r : Nat) (c s : List Nat) => Glob.mk (rowSnF P.F (pow2F P.su) (Nat.mul b m) q.re q.im) (rowCF P.F (pow2F P.su) (Nat.mul b m) q.re q.im) (takeL c M) (takeL s M) (Nat.mul (Nat.add (nthL 0 c M) (pow2F (Nat.add P.su 1))) r) (Nat.mul (Nat.add (nthL 0 s M) (pow2F (Nat.add P.su 1))) r) (Nat.mul (Nat.mul 3 (pow2F P.su)) r) (Nat.mul (pow2F (Nat.add P.su 1)) r) tr groups) (quarterF P.F (pow2F P.su) J b m) (repF P.F P.c) (mapL (coefF P.su) (facsF 0 (Nat.succ M) 1)) (mapL (coefF P.su) (facsF 1 (Nat.succ M) 1))
set_option maxRecDepth 1000000 in
def gPF (l : Lay) (gs : List (List PairCert.Wave)) : Glob := globFF l.P l.J l.b l.m l.M (Trig.mk List.nil List.nil List.nil) gs
set_option maxRecDepth 1000000 in
def hPF (l : Lay) (gs : List (List PairCert.Wave)) : Glob := globFF l.Q l.J l.b l.m l.M' (Trig.mk List.nil List.nil List.nil) gs
set_option maxRecDepth 1000000 in
def encKF (l : Lay) (K : List Nat) (gs : List (List PairCert.Wave)) (T : List IntWave) : Nat := (fun G : Glob => catLF (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (List.cons G.sinT (List.cons G.cosT (fT (circKF K l.Q l.k (hPF l gs) (groupsI T)))))) (gPF l gs)
set_option maxRecDepth 1000000 in
def encClassF (l : Lay) (K : List Nat) (T : List IntWave) (H : Glob) (co si r : Nat) : Nat := (fun (Q : Par) (k : CP) => (fun (KQ : Con) (eOff : Pr) (N n : Nat) => (fun (h pJ mJ bJ bP : Nat) => (fun (rG1 rG2 mG : Nat) => catLF (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (fC (classFF K Q k KQ eOff pJ mJ bJ bP rG1 rG2 mG H (groupsI T) co si N (Nat.div N n) h r))) (repF (Nat.mul h Q.F) 6) (Nat.mul (Nat.add (pow2F (Nat.add (Nat.add Q.sm 2) k.t)) (pow2F (Nat.sub k.t 1))) (repF Q.F h)) (Nat.mul (Nat.sub (pow2F (Nat.add Q.sm 3)) 1) (repF Q.F h))) (Nat.div n 6) (pow2F (Nat.mul k.F Q.c)) (Nat.sub (pow2F (Nat.sub (Nat.mul 48 Q.F) k.F)) 1) (Nat.mul (Nat.sub (pow2F (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (pow2F k.sm)) (repF k.F n)) (Nat.mul (pow2F k.sm) (repF (Nat.mul k.F (Nat.div n 6)) 6))) (conF Q) (sgEOff Q) (Nat.mul 12 (pow2F Q.L)) (Nat.mul Q.c Q.nc)) l.Q l.k
set_option maxRecDepth 1000000 in
def qSinF (F S J b m : Nat) : Nat := (fun q : Pr => rowSnF F (pow2F S) (Nat.mul b m) q.re q.im) (quarterF F (pow2F S) J b m)
set_option maxRecDepth 1000000 in
def qCosF (F S J b m : Nat) : Nat := (fun q : Pr => rowCF F (pow2F S) (Nat.mul b m) q.re q.im) (quarterF F (pow2F S) J b m)
set_option maxRecDepth 1000000 in
def hRepF (P : Par) : Nat := repF P.F P.c
set_option maxRecDepth 1000000 in
def hCsF (P : Par) (M : Nat) : List Nat := takeL (mapL (coefF P.su) (facsF 0 (Nat.succ M) 1)) M
set_option maxRecDepth 1000000 in
def hSnF (P : Par) (M : Nat) : List Nat := takeL (mapL (coefF P.su) (facsF 1 (Nat.succ M) 1)) M
set_option maxRecDepth 1000000 in
def hClF_val (P : Par) (M : Nat) : Nat := Nat.mul (Nat.add (nthL 0 (mapL (coefF P.su) (facsF 0 (Nat.succ M) 1)) M) (pow2F (Nat.add P.su 1))) (hRepF P)
set_option maxRecDepth 1000000 in
def hSlF_val (P : Par) (M : Nat) : Nat := Nat.mul (Nat.add (nthL 0 (mapL (coefF P.su) (facsF 1 (Nat.succ M) 1)) M) (pow2F (Nat.add P.su 1))) (hRepF P)
set_option maxRecDepth 1000000 in
def hOneF_val (P : Par) : Nat := Nat.mul (Nat.mul 3 (pow2F P.su)) (hRepF P)
set_option maxRecDepth 1000000 in
def hZeroF_val (P : Par) : Nat := Nat.mul (pow2F (Nat.add P.su 1)) (hRepF P)
set_option maxRecDepth 1000000 in
theorem dC_of_catL {w y : ℕ} {z : List ℕ} {c : List (List Pr)} (hz : c.map List.length = z) (hb : ∀ g ∈ c, ∀ v ∈ g, v.re < 2 ^ w ∧ v.im < 2 ^ w) (hy : catL w (fC c) = y) : dC w y z 0 = c := by
  have h0' : y >>> (w * 0) = catL w (fC c ++ [0]) := by
    rw [mul_zero, Nat.shiftRight_zero, ← hy, catL_append]
    simp [catL_cons, catL_nil]
  have hs := (st_cat (fC c) 0 h0' fun a ha => by
    simp only [fC_eq, fG_eq, List.mem_flatMap] at ha
    obtain ⟨g, hg, v, hv, ha⟩ := ha
    obtain ⟨k1, k2⟩ := hb g hg v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption).1
  rw [← hz]
  exact dC_eq c 0 hs
set_option maxRecDepth 1000000 in
theorem circK_map_eq {K : List ℕ} {l : Lay} {gs : List (List PairCert.Wave)} {T : List IntWave} {H : Glob} {co si : ℕ} {ys : List ℕ}
    (hH : l.H gs = H)
    (hco : (let q := quarter l.k.F0 (2 ^ l.k.s) l.Q.L l.k.b0 l.k.m0; rowC l.k.F0 (2 ^ l.k.s) (l.k.b0 * l.k.m0) q.re q.im) = co)
    (hsi : (let q := quarter l.k.F0 (2 ^ l.k.s) l.Q.L l.k.b0 l.k.m0; rowSn l.k.F0 (2 ^ l.k.s) (l.k.b0 * l.k.m0) q.re q.im) = si)
    (hN : Nat.div (Nat.mul 12 (Nat.pow 2 l.Q.L)) (Nat.mul l.Q.c l.Q.nc) = 8)
    (hcs : (iota 0 8).map (fun r => catL (l.P.F * l.P.n) (fC (Kn.classF K l.Q l.k H (groupsI T) co si (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) r))) = ys) :
    (circK K l.Q l.k (l.H gs) (groupsI T)).map (fun c => catL (l.P.F * l.P.n) (fC c)) = ys := by
  rw [hH]
  unfold circK
  dsimp only []
  rw [mapL_eq,
    show rowC l.k.F0 (Nat.pow 2 l.k.s) (l.k.b0.mul l.k.m0) (quarter l.k.F0 (Nat.pow 2 l.k.s) l.Q.L l.k.b0 l.k.m0).re (quarter l.k.F0 (Nat.pow 2 l.k.s) l.Q.L l.k.b0 l.k.m0).im = co from hco,
    show rowSn l.k.F0 (Nat.pow 2 l.k.s) (l.k.b0.mul l.k.m0) (quarter l.k.F0 (Nat.pow 2 l.k.s) l.Q.L l.k.b0 l.k.m0).re (quarter l.k.F0 (Nat.pow 2 l.k.s) l.Q.L l.k.b0 l.k.m0).im = si from hsi,
    hN, List.map_map]
  rw [show (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) = 8 from hN] at hcs
  exact hcs
set_option maxRecDepth 1000000 in
theorem tabL_split {l : Lay} {K : List ℕ} {gs : List (List PairCert.Wave)} {s : List ℤ} {T : List IntWave} {g : ℝ} {z : List ℕ} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], Kn.WOK K s w) (hWs : WavesOK (groupsC s T)) (hg0 : 0 ≤ g) (hg : g ≤ 3 / 10) (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ g) (hgs : wavesOf (groupsC s T) = gs) (hG : Lev.GrpOK gs) (hz : gs.map List.length = z) (h : OKK l gs) {gSin gCos : ℕ} (hSin : (gP l gs).sinT = gSin) (hCos : (gP l gs).cosT = gCos) {ys : List ℕ} (hys : (circK K l.Q l.k (l.H gs) (groupsI T)).map (fun c => catL (l.P.F * l.P.n) (fC c)) = ys) : Lev.TabL (groupsC s T) l.P (Glob.mk gSin gCos (gP l gs).cs (gP l gs).sn (gP l gs).cl (gP l gs).sl (gP l gs).one (gP l gs).zero (gP l gs).tr (gP l gs).groups) (ys.map fun y => dC (l.P.F * l.P.n) y z 0) g := by
  obtain ⟨h0, h1, h2, h3, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩, c1, c2⟩, _, _, b4⟩ := h
  have hQ := good_of h3
  have hP := good_of h0
  obtain ⟨td, d1, d2, d3⟩ := circK_sound hT hWs (fun β => (hS β).trans hg) ⟨hQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ c1 (pow_of hQ h2) (show (l.H gs).groups = wavesOf (groupsC s T) from hgs.symm) c2
  rw [hgs] at d1 d2
  have hs := circ_small hP hG.len d1 d2
  rw [hz] at hs
  have eG : Glob.mk gSin gCos (gP l gs).cs (gP l gs).sn (gP l gs).cl (gP l gs).sl (gP l gs).one (gP l gs).zero (gP l gs).tr (gP l gs).groups = gP l gs := by rw [← hSin, ← hCos]
  have eT : ys.map (fun y => dC (l.P.F * l.P.n) y z 0) = circK K l.Q l.k (l.H gs) (groupsI T) := by
    rw [← hys, List.map_map]
    conv_rhs => rw [← List.map_id (circK K l.Q l.k (l.H gs) (groupsI T))]
    refine List.map_congr_left fun c hc => dC_of_catL (hs c hc).1 (hs c hc).2 rfl
  rw [eG, eT]
  refine ⟨hP, hWs, hgs.symm, (by rw [hgs]; exact hG), ⟨l.M, pow_of hP h1⟩, ⟨td, d1, d2, d3⟩, fun i => hS _, ⟨hg0, hg.trans (by norm_num)⟩, ?_⟩
  rw [le_div_iff₀ (by norm_num)]
  have b5 : ((2560000 : ℕ) : ℝ) ≤ ((2 ^ l.P.su : ℕ) : ℝ) := Nat.cast_le.2 b4
  push_cast at b5
  linarith
set_option maxRecDepth 1000000 in
theorem tabL32_A_split {l : Lay} (h : OKK l wA) {gSin gCos : ℕ} (hSin : (gP l wA).sinT = gSin) (hCos : (gP l wA).cosT = gCos) {ys : List ℕ} (hys : (circK K32 l.Q l.k (l.H wA) (groupsI W15b198.tableA)).map (fun c => catL (l.P.F * l.P.n) (fC c)) = ys) : Lev.TabL (groupsC s32 W15b198.tableA) l.P (Glob.mk gSin gCos (gP l wA).cs (gP l wA).sn (gP l wA).cl (gP l wA).sl (gP l wA).one (gP l wA).zero (gP l wA).tr (gP l wA).groups) (ys.map fun y => dC (l.P.F * l.P.n) y [2, 6, 5, 2, 0] 0) (29 / 100) :=
  tabL_split (by decide +kernel) (Kn.wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) gsum32_A wavesOf32_A grp_A rfl h hSin hCos hys
set_option maxRecDepth 1000000 in
theorem tabL_R_split {l : Lay} (h : OKK l wR) {gSin gCos : ℕ} (hSin : (gP l wR).sinT = gSin) (hCos : (gP l wR).cosT = gCos) {ys : List ℕ} (hys : (circK K24 l.Q l.k (l.H wR) (groupsI W15b198.tableR)).map (fun c => catL (l.P.F * l.P.n) (fC c)) = ys) : Lev.TabL (groupsC s24 W15b198.tableR) l.P (Glob.mk gSin gCos (gP l wR).cs (gP l wR).sn (gP l wR).cl (gP l wR).sl (gP l wR).one (gP l wR).zero (gP l wR).tr (gP l wR).groups) (ys.map fun y => dC (l.P.F * l.P.n) y [2, 6, 5, 2, 0] 0) (29 / 100) :=
  tabL_split (by decide +kernel) (Kn.wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) KBnd.gsum24_R wavesOf_R grp_R rfl h hSin hCos hys
end E99Hoop.Slim.S02.Kn71
namespace E99Hoop.Slim.S02.K32A_h9_768
open PairCert S04 S05 Kn Kn71
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layH 6
set_option maxRecDepth 1000000 in
noncomputable def gSinF : {y : Nat // qSinF l.P.F l.P.su l.J l.b l.m = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def gCosF : {y : Nat // qCosF l.P.F l.P.su l.J l.b l.m = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def hSinF : {y : Nat // qSinF l.Q.F l.Q.su l.J l.b l.m = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def hCosF : {y : Nat // qCosF l.Q.F l.Q.su l.J l.b l.m = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def coF : {y : Nat // qCosF l.k.F0 l.k.s l.Q.L l.k.b0 l.k.m0 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def siF : {y : Nat // qSinF l.k.F0 l.k.s l.Q.L l.k.b0 l.k.m0 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem gSin_eq : (gP l wA).sinT = gSinF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem gCos_eq : (gP l wA).cosT = gCosF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hSin_eq : (l.H wA).sinT = hSinF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hCos_eq : (l.H wA).cosT = hCosF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem co_eq : (let q := quarter l.k.F0 (2 ^ l.k.s) l.Q.L l.k.b0 l.k.m0; rowC l.k.F0 (2 ^ l.k.s) (l.k.b0 * l.k.m0) q.re q.im) = coF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem si_eq : (let q := quarter l.k.F0 (2 ^ l.k.s) l.Q.L l.k.b0 l.k.m0; rowSn l.k.F0 (2 ^ l.k.s) (l.k.b0 * l.k.m0) q.re q.im) = siF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def hClF' : {y : Nat // hClF_val l.Q l.M' = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def hSlF' : {y : Nat // hSlF_val l.Q l.M' = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def hOneF' : {y : Nat // hOneF_val l.Q = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def hZeroF' : {y : Nat // hZeroF_val l.Q = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem hCl_eq : (l.H wA).cl = hClF'.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hSl_eq : (l.H wA).sl = hSlF'.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hOne_eq : (l.H wA).one = hOneF'.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hZero_eq : (l.H wA).zero = hZeroF'.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def hGF : Glob := Glob.mk hSinF.1 hCosF.1 (hCsF l.Q l.M') (hSnF l.Q l.M') hClF'.1 hSlF'.1 hOneF'.1 hZeroF'.1 (Trig.mk List.nil List.nil List.nil) wA
set_option maxRecDepth 1000000 in
theorem hhGF : l.H wA = hGF := by
  have h : ∀ G : Glob, G.sinT = hSinF.1 → G.cosT = hCosF.1 → G.cs = hCsF l.Q l.M' → G.sn = hSnF l.Q l.M' → G.cl = hClF'.1 → G.sl = hSlF'.1 → G.one = hOneF'.1 → G.zero = hZeroF'.1 → G.tr = Trig.mk List.nil List.nil List.nil → G.groups = wA → G = hGF := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl; rfl
  exact h (l.H wA) hSin_eq hCos_eq rfl rfl hCl_eq hSl_eq hOne_eq hZero_eq rfl rfl
set_option maxRecDepth 1000000 in
noncomputable def c0 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 0 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def c1 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 1 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def c2 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 2 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def c3 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 3 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def c4 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 4 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def c5 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 5 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def c6 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 6 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
noncomputable def c7 : {y : Nat // encClassF l K32 W15b198.tableA hGF coF.1 siF.1 7 = y} := by refine ⟨?_, ?_⟩; rotate_left; · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem hc0 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 0)) = c0.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hc1 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 1)) = c1.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hc2 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 2)) = c2.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hc3 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 3)) = c3.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hc4 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 4)) = c4.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hc5 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 5)) = c5.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hc6 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 6)) = c6.1 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem hc7 : catL (l.P.F * l.P.n) (fC (Kn.classF K32 l.Q l.k hGF (groupsI W15b198.tableA) coF.1 siF.1 (12 * 2 ^ l.Q.L) (12 * 2 ^ l.Q.L / (l.Q.c * l.Q.nc)) (l.Q.c * l.Q.nc / 6) 7)) = c7.1 := by decide +kernel
set_option maxRecDepth 1000000 in
def glob : Glob := let G := gP l wA; Glob.mk gSinF.1 gCosF.1 G.cs G.sn G.cl G.sl G.one G.zero G.tr G.groups
set_option maxRecDepth 1000000 in
def circ : Circ := [c0.1, c1.1, c2.1, c3.1, c4.1, c5.1, c6.1, c7.1].map fun y => dC (l.P.F * l.P.n) y [2, 6, 5, 2, 0] 0
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s32 W15b198.tableA) l.P glob circ (29 / 100) :=
  tabL32_A_split (by decide +kernel) gSin_eq gCos_eq (circK_map_eq hhGF co_eq si_eq (by decide +kernel)
    (congrArg₂ List.cons hc0 (congrArg₂ List.cons hc1 (congrArg₂ List.cons hc2 (congrArg₂ List.cons hc3 (congrArg₂ List.cons hc4 (congrArg₂ List.cons hc5 (congrArg₂ List.cons hc6 (congrArg₂ List.cons hc7 rfl)))))))))
end
end E99Hoop.Slim.S02.K32A_h9_768
end
