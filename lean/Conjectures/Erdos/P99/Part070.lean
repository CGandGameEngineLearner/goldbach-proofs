import Mathlib
import Conjectures.Erdos.P99.Part059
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

section -- E99Hoop.Slim.S02.K_A_m7_768
namespace E99Hoop.Slim.S02.Kn70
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
end E99Hoop.Slim.S02.Kn70
namespace E99Hoop.Slim.S02.KA_m7_768
open PairCert S04 S05 Kn Kn70
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 6
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K24 wA W15b198.tableA = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K24 wA W15b198.tableA = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K24 wA W15b198.tableA = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wA lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s24 W15b198.tableA) l.P glob circ (29 / 100) := tabL_A (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KA_m7_768
end

section -- E99Hoop.Slim.S02.K_R_m7_192
namespace E99Hoop.Slim.S02.KR_m7_192
open PairCert S04 S05 Kn Kn70
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 4
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K24 wR W15b198.tableR = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K24 wR W15b198.tableR = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K24 wR W15b198.tableR = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wR lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s24 W15b198.tableR) l.P glob circ (29 / 100) := tabL_R (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KR_m7_192
end

section -- E99Hoop.Slim.S02.K_R_m7_384
namespace E99Hoop.Slim.S02.KR_m7_384
open PairCert S04 S05 Kn Kn70
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 5
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K24 wR W15b198.tableR = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K24 wR W15b198.tableR = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K24 wR W15b198.tableR = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wR lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s24 W15b198.tableR) l.P glob circ (29 / 100) := tabL_R (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KR_m7_384
end

section -- E99Hoop.Slim.S02.K_R_m7_768
namespace E99Hoop.Slim.S02.KR_m7_768
open PairCert S04 S05 Kn Kn70
noncomputable section
set_option maxRecDepth 1000000 in
def l : Lay := layM 6
set_option maxRecDepth 1000000 in
noncomputable def litF : {y : Nat // encKF l K24 wR W15b198.tableR = y} := by
  refine ⟨?_, ?_⟩
  rotate_left
  · conv_lhs => whnf
set_option maxRecDepth 1000000 in
theorem lit_eq : encK l K24 wR W15b198.tableR = litF.1 := by decide +kernel
set_option maxRecDepth 1000000 in
noncomputable def lit : {y : Nat // encK l K24 wR W15b198.tableR = y} := ⟨litF.1, lit_eq⟩
set_option maxRecDepth 1000000 in
def glob : Glob := decK l wR lit.1
set_option maxRecDepth 1000000 in
def circ : Circ := decC l [2, 6, 5, 2, 0] lit.1
set_option maxRecDepth 1000000 in
theorem tab_ok : Lev.TabL (groupsC s24 W15b198.tableR) l.P glob circ (29 / 100) := tabL_R (by decide +kernel) lit.2
end
end E99Hoop.Slim.S02.KR_m7_768
end

section -- E99Hoop.Slim.S08.LevGen
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S08.LevEnd
noncomputable section
variable {T : List IntWave} {K : LConst} {C C₁ C₂ : StepConst} {cn₁ cn₂ : KConst}
theorem holdL_of {s : List ℤ} (hp : GroupPerm T) {N n : ℕ} {ps : List Pan} (h : ∀ p ∈ ps, p.n = n → p.Holds (S02.Kn.groupsC s T).flatten N) (hn : ∀ p ∈ ps, p.n = n) :
    HoldL s N T ps := fun p hq => holds_groups s hp p N (h p hq (hn p hq))
theorem holdL_pan {s : List ℤ} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : S02.Lev.LP}
    (hT : S02.Lev.TabL (S02.Kn.groupsC s T) P G circ gs) (hR : S02.Lev.LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {ps : List Pan}
    (hn : ∀ p ∈ ps, p.n = P.n) (h : S02.Lev.panOK P l G circ ps = true) : HoldL s N T ps := holdL_of_panOK S02.Lev.panStmt2 hp hT hR hN hn h
theorem CertK.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hs : ClaimSymm (tablePhi (T.map IntWave.toCoef)))
    (g₁ : GridOK (T.map IntWave.toCoef) s24 24 C₁ cn₁) (g₂ : GridOK (T.map IntWave.toCoef) s32 32 C₂ cn₂) {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec}
    (c : CertK T K cn₁ cn₂ l₁ l₂ sw₁ sw₂ w Tr R) : SortedCert (tablePhi (T.map IntWave.toCoef)) :=
  sortedCert_of_panels hK hC hG hs g₁ g₂ c.h₁.of_map c.h₂.of_map c.hw₁.of_map c.hw₂.of_map c.e₁ c.e₂ c.f₁ c.f₂ c.recs c.tip c.cov
theorem CertC.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hs : ClaimSymm (tablePhi (T.map IntWave.toCoef)))
    (g : GridOK (T.map IntWave.toCoef) s24 24 C₁ cn₁) {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertC T K cn₁ L M w Tr R) :
    SortedCert (tablePhi (T.map IntWave.toCoef)) := by
  have k := c.toK cn₁
  exact sortedCert_of_panels (l₂ := []) (sw₂ := []) hK hC hG hs g g k.h₁.of_map (fun _ h => absurd h List.not_mem_nil) k.hw₁.of_map (fun _ h => absurd h List.not_mem_nil)
    k.e₁ rfl k.f₁ rfl k.recs k.tip k.cov
structure ChunkG (s : List ℤ) (N : ℕ) (T : List IntWave) (cn : KConst) (c : List (List PanE)) : Prop where
  holds : ∀ lev ∈ c, HoldL s N T (lev.map PanE.p)
  errs : errsB cn c.flatten = true
theorem ChunkOK.toG {cn : KConst} {c : List (List PanE)} (h : ChunkOK T cn c) : ChunkG s24 24 T cn c := ⟨h.holds, h.errs⟩
theorem ChunkG.of {s : List ℤ} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : S02.Lev.LP}
    (hT : S02.Lev.TabL (S02.Kn.groupsC s T) P G circ gs) (hR : S02.Lev.LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List PanE)}
    (h : ∀ lev ∈ c, S02.Lev.panOK P l G circ (lev.map PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : errsB cn c.flatten = true) : ChunkG s N T cn c :=
  ⟨fun lev hl => holdL_pan hp hT hR hN (fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact hn lev hl e h1) (h lev hl), he⟩
theorem ChunkG.toOK {cn : KConst} {c : List (List PanE)} (h : ChunkG s24 24 T cn c) : ChunkOK T cn c := ⟨h.holds, h.errs⟩
theorem levsG_cons {s : List ℤ} {N : ℕ} {lev : List PanE} {c : List (List PanE)} (h : HoldL s N T (lev.map PanE.p)) (hc : ∀ x ∈ c, HoldL s N T (x.map PanE.p)) :
    ∀ x ∈ lev :: c, HoldL s N T (x.map PanE.p) := List.forall_mem_cons.2 ⟨h, hc⟩
theorem levsG_nil {s : List ℤ} {N : ℕ} : ∀ x ∈ ([] : List (List PanE)), HoldL s N T (x.map PanE.p) := fun _ h => absurd h List.not_mem_nil
theorem chunks_all {s : List ℤ} {N : ℕ} {cn : KConst} {L : List (List (List PanE))} (h : ∀ c ∈ L, ChunkG s N T cn c) :
    ∀ e ∈ L.flatten.flatten, e.p.Holds ((T.map IntWave.toCoef).map (chg s)) N ∧ panErrB cn e.p e.n1 e.n3 e.m' = true := fun e he => by
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨c, hc, hl⟩ := List.mem_flatten.1 hl
  exact ⟨((h c hc).holds lev hl).of_map e he, errsB_ok (h c hc).errs e (List.mem_flatten.2 ⟨lev, hl, he⟩)⟩
theorem split_all {s : List ℤ} {N : ℕ} {cn : KConst} {l : List PanE} (h : ∀ e ∈ l, e.p.Holds ((T.map IntWave.toCoef).map (chg s)) N ∧ panErrB cn e.p e.n1 e.n3 e.m' = true) :
    HoldL s N T (l.map PanE.p) ∧ errsB cn l = true := by
  refine ⟨fun p hp => ?_, errsB_of l fun e he => (h e he).2⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  exact (h e he).1
def recsM (L₁ L₂ : List (List (List PanE))) (M₁ M₂ : List Bool) : List Rec :=
  L₁.flatten.flatten.map PanE.toRec ++ (L₂.flatten.flatten.map PanE.toRec ++
    ((pick M₁ L₁.flatten.flatten).map PanE.toRec ++ (pick M₂ L₂.flatten.flatten).map PanE.toRec).map Rec.swap)
structure CertM (T : List IntWave) (K : LConst) (cn₁ cn₂ : KConst) (L₁ L₂ : List (List (List PanE))) (M₁ M₂ : List Bool) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  chunks₁ : ∀ c ∈ L₁, ChunkOK T cn₁ c
  chunks₂ : ∀ c ∈ L₂, ChunkG s32 32 T cn₂ c
  recs : R = recsM L₁ L₂ M₁ M₂
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true
theorem CertM.toK {L₁ L₂ : List (List (List PanE))} {M₁ M₂ : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (h : CertM T K cn₁ cn₂ L₁ L₂ M₁ M₂ w Tr R) :
    CertK T K cn₁ cn₂ L₁.flatten.flatten L₂.flatten.flatten (pick M₁ L₁.flatten.flatten) (pick M₂ L₂.flatten.flatten) w Tr R := by
  have a₁ := chunks_all fun c hc => (h.chunks₁ c hc).toG
  have a₂ := chunks_all h.chunks₂
  obtain ⟨h₁, e₁⟩ := split_all a₁
  obtain ⟨h₂, e₂⟩ := split_all a₂
  obtain ⟨k₁, f₁⟩ := split_all fun e he => a₁ e (pick_mem M₁ _ e he)
  obtain ⟨k₂, f₂⟩ := split_all fun e he => a₂ e (pick_mem M₂ _ e he)
  exact ⟨h₁, h₂, k₁, k₂, e₁, e₂, f₁, f₂, h.recs, h.tip, h.cov⟩
theorem existsWave_of_mixed {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w Tr R)
    {L₁ L₂ : List (List (List PanE))} {M₁ M₂ : List Bool} {w' : ℕ} {Tr' : LvT} {R' : List Rec}
    (cA : CertM W15b198.tableA lA15 kA15N24 kA15N32 L₁ L₂ M₁ M₂ w' Tr' R') : ExistsWave 0.198 :=
  existsWave_of_certK (cR.toK _) cA.toK
end
end E99Hoop.Slim.S08.LevEnd
end

section -- E99Hoop.Slim.S08.LevPair
open E99Hoop.PairCert E99Hoop.Slim.S04
namespace E99Hoop.Slim.S08.LevEnd
theorem HoldL.split {s : List ℤ} {N : ℕ} {T : List IntWave} {l : List S04.PanE} (k : ℕ) (ha : HoldL s N T ((l.take k).map S04.PanE.p))
    (hb : HoldL s N T ((l.drop k).map S04.PanE.p)) : HoldL s N T (l.map S04.PanE.p) := by
  have h := ha.append hb
  rwa [← List.map_append, List.take_append_drop] at h
end E99Hoop.Slim.S08.LevEnd
end
