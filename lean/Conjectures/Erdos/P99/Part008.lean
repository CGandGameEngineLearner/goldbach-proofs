import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part003
import Conjectures.Erdos.P99.Part004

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

section -- E99Hoop.Cert.RealsKernel
namespace E99Hoop.PairCert
structure Cs where
  c : Nat
  s : Nat
structure KConst where
  k40 : Nat
  k31 : Nat
  k22 : Nat
  k21 : Nat
  k13 : Nat
  k12 : Nat
  k11 : Nat
  k04 : Nat
  k03 : Nat
  k02 : Nat
  k01 : Nat
def csTab : List Cs := [
  ⟨0xfffffffffffffffffffffffffffffffdce8777ce, 0x2182a4705ae6cb08cb7665c1f⟩,
  ⟨0xfffffffffffffffffffffffffffffff73a1ddf3a, 0x430548e0b5cd961196eccb83d⟩,
  ⟨0xffffffffffffffffffffffffffffffdce8777ce7, 0x860a91c16b9b2c232dd99707b⟩,
  ⟨0xffffffffffffffffffffffffffffff73a1ddf39b, 0x10c152382d73658465bb32e0f5⟩,
  ⟨0xfffffffffffffffffffffffffffffdce8777ce6a, 0x2182a4705ae6cb08cb7665c1eb⟩,
  ⟨0xfffffffffffffffffffffffffffff73a1ddf39a8, 0x430548e0b5cd961196eccb83d6⟩,
  ⟨0xffffffffffffffffffffffffffffdce8777ce6a0, 0x860a91c16b9b2c232dd99707ab⟩,
  ⟨0xffffffffffffffffffffffffffff73a1ddf39a81, 0x10c152382d73658465bb32e0f56⟩,
  ⟨0xfffffffffffffffffffffffffffdce8777ce6a04, 0x2182a4705ae6cb08cb7665c1ead⟩,
  ⟨0xfffffffffffffffffffffffffff73a1ddf39a80f, 0x430548e0b5cd961196eccb83d5a⟩,
  ⟨0xffffffffffffffffffffffffffdce8777ce6a03c, 0x860a91c16b9b2c232dd99707ab3⟩,
  ⟨0xffffffffffffffffffffffffff73a1ddf39a80ef, 0x10c152382d73658465bb32e0f565⟩,
  ⟨0xfffffffffffffffffffffffffdce8777ce6a03bd, 0x2182a4705ae6cb08cb7665c1eab7⟩,
  ⟨0xfffffffffffffffffffffffff73a1ddf39a80ef4, 0x430548e0b5cd961196eccb83d4db⟩,
  ⟨0xffffffffffffffffffffffffdce8777ce6a03bd1, 0x860a91c16b9b2c232dd99707a51d⟩,
  ⟨0xffffffffffffffffffffffff73a1ddf39a80ef45, 0x10c152382d73658465bb32e0f257b⟩,
  ⟨0xfffffffffffffffffffffffdce8777ce6a03bd14, 0x2182a4705ae6cb08cb7665c1d24fb⟩,
  ⟨0xfffffffffffffffffffffff73a1ddf39a80ef451, 0x430548e0b5cd961196eccb8311a13⟩,
  ⟨0xffffffffffffffffffffffdce8777ce6a03bd142, 0x860a91c16b9b2c232dd997018b515⟩,
  ⟨0xffffffffffffffffffffff73a1ddf39a80ef4508, 0x10c152382d73658465bb32dde5719e⟩,
  ⟨0xfffffffffffffffffffffdce8777ce6a03bd1420, 0x2182a4705ae6cb08cb7665a96b1ee1⟩,
  ⟨0xfffffffffffffffffffff73a1ddf39a80ef45082, 0x430548e0b5cd961196eccabfd81aec⟩,
  ⟨0xffffffffffffffffffffdce8777ce6a03bd14207, 0x860a91c16b9b2c232dd990e7bf1f24⟩,
  ⟨0xffffffffffffffffffff73a1ddf39a80ef45081a, 0x10c152382d73658465bb2fd0ff588b1⟩,
  ⟨0xfffffffffffffffffffdce8777ce6a03bd14206a, 0x2182a4705ae6cb08cb764d423a5649e⟩,
  ⟨0xfffffffffffffffffff73a1ddf39a80ef45081b1, 0x430548e0b5cd961196ec078651d631f⟩,
  ⟨0xffffffffffffffffffdce8777ce6a03bd1420760, 0x860a91c16b9b2c232dd3771b8cf9561⟩,
  ⟨0xffffffffffffffffff73a1ddf39a80ef4508271e, 0x10c152382d73658465b822eae645a3d6⟩,
  ⟨0xfffffffffffffffffdce8777ce6a03bd14213665, 0x2182a4705ae6cb08cb5de61171bf1046⟩,
  ⟨0xfffffffffffffffff73a1ddf39a80ef4508e7878, 0x430548e0b5cd96119628ce000d1c655b⟩,
  ⟨0xffffffffffffffffdce8777ce6a03bd142d3d00f, 0x860a91c16b9b2c2327b9aae9672af137⟩,
  ⟨0xffffffffffffffff73a1ddf39a80ef4514ee2338, 0x10c152382d73658462ab3cd1d35e7166f⟩,
  ⟨0xfffffffffffffffdce8777ce6a03bd14eda6bc97, 0x2182a4705ae6cb08b2f6b548da857ccf2⟩,
  ⟨0xfffffffffffffff73a1ddf39a80ef45d557dedae, 0x430548e0b5cd9610d2ef47bb534fc9a85⟩,
  ⟨0xffffffffffffffdce8777ce6a03bd20f44276be2, 0x860a91c16b9b2c1d0ded78c398c613b07⟩,
  ⟨0xffffffffffffff73a1ddf39a80ef51dbf399021b, 0x10c152382d73658155c523beec2c02c429⟩,
  ⟨0xfffffffffffffdce8777ce6a03bde15dfe1931b6, 0x2182a4705ae6caf04bc5ecb1a0f20bc05b⟩,
  ⟨0xfffffffffffff73a1ddf39a80f01245af3b75b70, 0x430548e0b5cd954d9969030186b4c22686⟩,
  ⟨0xffffffffffffdce8777ce6a03c9e7f9b8406b75d, 0x860a91c16b9b260341bb52f533fdf62d0c⟩,
  ⟨0xffffffffffff73a1ddf39a80fc18e16962af76e8, 0x10c152382d7362746fac10d7b9e8311899e⟩,
  ⟨0xfffffffffffdce8777ce6a048a51b55ab4075dd7, 0x2182a4705ae6b2891afd557812db2127f96⟩,
  ⟨0xfffffffffff73a1ddf39a81bc829d0bd64b0544f, 0x430548e0b5ccd2141324493596f1c5e67a2⟩,
  ⟨0xffffffffffdce8777ce6a1090ed6f81eda9d8510, 0x860a91c16b950c370f9584a5d471248c7e2⟩,
  ⟨0xffffffffff73a1ddf39a8dc31e57330f93d27584, 0x10c152382d70558e569929d04737e907f1fe⟩,
  ⟨0xfffffffffdce8777ce6ad0faa911f56bcb58e8ea, 0x2182a4705ace4b5852662144201cf8963c39⟩,
  ⟨0xfffffffff73a1ddf39b4e2cd9f9a634080947673, 0x430548e0b509988dce6b288a59837f96507a⟩,
  ⟨0xffffffffdce8777ce76d79663391147bc548522a, 0x860a91c1657b4004e9dc9dd6f95ea08266d8⟩,
  ⟨0xffffffff73a1ddf3a754c894206862af3edd58c0, 0x10c152382a636f7543dcf37efa6d39eb447aa⟩,
  ⟨0xfffffffdce8777cf374152058ec8dfbe2df9760d, 0x2182a47042671a8fc08c117dd134d9b59105a⟩,
  ⟨0xfffffff73a1ddf467be84361c72b0eb3316cfe76, 0x430548dff1d01249c08f02da9d6c45a789434⟩,
  ⟨0xffffffdce8777db3ddd0c0ee41b521e93137995b, 0x860a91bb4baf0df4998680973d1ab3316555f⟩,
  ⟨0xffffff73a1de006e5a3de5c47b5f7721d53f3b58, 0x10c152351d7d568d58c804915f29052bfbaca8⟩,
  ⟨0xfffffdce87789ba798909e1236ecc3822894a46b, 0x2182a457db3657580aa82b564bd04f14725f6a⟩,
  ⟨0xfffff73a1dec0d81568c7a8f431edb9c2f48da6a, 0x4305481cb84a798069af78c5987811971a2fad⟩,
  ⟨0xffffdce8784a24334d36a0b82421f0a74b7b771b, 0x860a8ba17f926634d13e53335d1189d569bfb5⟩,
  ⟨0xffff73a1eac77357fe4c103bd27b6e4e9ac5029e, 0x10c14f28378f3fc288062a6b721e3656164304b⟩,
  ⟨0xfffdce88450be0f2db73028e34d3ed4b83edbb7d, 0x21828bf0afcd433eede1fc2f35b258cca7f1d71⟩,
  ⟨0xfff73a2ab30b768dfcf446e142ede6d8e3c4f6e1, 0x430484e3ddf5ede339381ec109858c07ebb23ee⟩,
  ⟨0xffdce944b89b6d1c254214326245f288748fe80e, 0x860471eacb576e2092db78d5e2974a09b26578c⟩,
  ⟨0xff73aeb154e231fe3dd15795dcc791d71d7e9e82, 0x10be426d197a8b5ec1114afa47b4f7b38e1d7a88⟩,
  ⟨0xfdcf54976344da16c4ed19ace87d38e80b3473fc, 0x216a2a1edb45a14ec5147a3b8ddc8329e7922afc⟩,
  ⟨0xf746ea3a45f8a62a45cb4ef2c7d011897c38c498, 0x4241f7064c1a41a5ec4dc53f528552ea5ec963dd⟩,
  ⟨0xddb3d742c265539d92ba16b83c5c1dc492ec1a66, 0x8000000000000000000000000000000000000000⟩,
  ⟨0x8000000000000000000000000000000000000000, 0xddb3d742c265539d92ba16b83c5c1dc492ec1a66⟩]
def andB (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def orB (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def lenL {α : Type} (l : List α) : Nat := @List.rec α (fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
def rotC (t w : Cs) : Cs :=
  Cs.mk (Nat.shiftRight (Nat.sub (Nat.mul w.c t.c) (Nat.mul w.s t.s)) 160) (Nat.shiftRight (Nat.add (Nat.mul w.s t.c) (Nat.mul w.c t.s)) 160)
def csGo (tab : List Cs) (x : Nat) : Cs :=
  @List.rec Cs (fun _ => Nat → Cs) (fun _ => Cs.mk (Nat.pow 2 160) 0)
    (fun t _ ih x => (fun w : Cs => @Bool.rec (fun _ => Cs) w (rotC t w) (Nat.beq (Nat.mod x 2) 1)) (ih (Nat.div x 2))) tab x
def tabAt (J : Nat) : List Cs := dropL csTab (Nat.sub 62 J)
def csU (x : Nat) : Cs := csGo (tabAt 20) x
def sinU (x : Nat) : Nat := Cs.s (csU (@Bool.rec (fun _ => Nat) (Nat.sub 6291456 x) x (Nat.ble x 3145728)))
def arcOK (tab : List Cs) (J sa s B : Nat) : Bool :=
  (fun t w : Cs => andB (Nat.ble (Nat.succ B) (Nat.mul 3 (Nat.pow 2 J)))
    (andB (Nat.ble (Nat.mul (Nat.mul 2 (Nat.add sa 1024)) (Nat.add (Nat.shiftRight (Nat.sub (Nat.mul w.c t.c) (Nat.mul w.s t.s)) 160) 1024))
        (Nat.mul (Nat.sub s 1024) (Nat.pow 2 160)))
      (orB (Nat.beq B 0) (Nat.ble (Nat.mul (Nat.add s 1024) (Nat.pow 2 160))
        (Nat.mul (Nat.mul 2 (Nat.sub sa 1024)) (Nat.sub (Nat.shiftRight (Nat.add (Nat.mul w.c t.c) (Nat.mul w.s t.s)) 160) 1024))))))
    (nthL (Cs.mk 0 0) tab 0) (csGo tab B)
def offNum (q sa x v : Nat) : Bool :=
  andB (Nat.ble (Nat.mul (Nat.mul q 7952612221854180428175495718487124770627693971165) (Nat.add v 1024))
      (Nat.mul (Nat.mul (Nat.mul 12 (Nat.succ x)) (Nat.sub sa 1024)) (Nat.pow 2 160)))
    (Nat.ble (Nat.mul (Nat.mul (Nat.mul 12 (Nat.sub x 1)) (Nat.add sa 1024)) (Nat.pow 2 160))
      (Nat.mul (Nat.mul q 7952612221854180428150181767575102502413253143225) (Nat.sub v 1024)))
def offOK (q st sa : Nat) (o : Off) : Bool :=
  andB (Nat.ble o.f st) (andB (Nat.ble o.f 3145728) ((fun w : Cs => andB (offNum q sa o.x1 w.c) (offNum q sa o.x2 w.s)) (csU o.f)))
def d4N (cn : KConst) (r : Nat) : Nat :=
  Nat.add (Nat.mul cn.k40 (Nat.pow 2 80))
    (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 4 cn.k31) (Nat.mul 6 cn.k21)) (Nat.add (Nat.mul 4 cn.k11) cn.k01)) (Nat.mul r (Nat.pow 2 60)))
      (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 6 cn.k22) (Nat.mul 12 cn.k12)) (Nat.mul 7 cn.k02)) (Nat.mul (Nat.pow r 2) (Nat.pow 2 40)))
        (Nat.add (Nat.mul (Nat.add (Nat.mul 4 cn.k13) (Nat.mul 6 cn.k03)) (Nat.mul (Nat.pow r 3) (Nat.pow 2 20))) (Nat.mul cn.k04 (Nat.pow r 4)))))
def rhoOK (sa rho : Nat) : Bool :=
  (fun T Q : Nat => andB (Nat.ble 1025 sa) (andB (Nat.ble T Q) (Nat.ble (Nat.mul (Nat.mul 3 (Nat.sub T (Nat.pow 2 160))) (Nat.pow 2 160)) (Nat.pow (Nat.sub Q T) 2))))
    (Nat.succ (Nat.div (Nat.pow 2 480) (Nat.pow (Nat.sub sa 1024) 2))) (Nat.mul (Nat.pow rho 2) (Nat.pow 2 120))
def turnN (cn : KConst) (n rho : Nat) : Nat :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul 1402690914 (Nat.pow 2 80)) (Nat.add (d4N cn 1048576) (d4N cn rho))) (Nat.mul 12800000000 (Nat.pow n 4)))
def shapeR (tab : List Cs) (J S k02 a sa e lo : Nat) (s : Shape) (m : Nat) : Bool :=
  andB (andB (Nat.ble (Nat.add (Nat.add (Nat.mul 3 a) s.b1) s.b2) 3145728) (andB (andB (Nat.ble (Nat.succ s.e2) lo) (Nat.ble (Nat.succ s.e3) lo)) (Nat.ble s.t k02)))
    ((fun s1 s2 s3 : Nat =>
        andB (andB (arcOK tab J sa s1 s.B1) (andB (arcOK tab J sa s2 s.B2) (arcOK tab J sa s3 s.B3)))
          (Nat.ble (Nat.add (Nat.add (Nat.succ (Nat.div (Nat.mul s.t (Nat.pow 2 160)) S)) e) (Nat.mul m (Nat.pow 2 100)))
            (Nat.add (Nat.mul 16 (Nat.pow 2 160))
              (Nat.div (Nat.mul (Nat.mul (Nat.sub s1 1024) (Nat.sub s2 1024)) (Nat.sub s3 1024)) (Nat.mul 2 (Nat.pow (Nat.add sa 1024) 2))))))
      (sinU (Nat.add (Nat.add 1048576 a) s.b1)) (sinU (Nat.add (Nat.add 1048576 a) s.b2)) (sinU (Nat.sub 4194304 (Nat.add (Nat.add (Nat.mul 2 a) s.b1) s.b2))))
def shapesR (f : Shape → Nat → Bool) (l : List Shape) (ms : List Nat) : Bool :=
  @List.rec Shape (fun _ => List Nat → Bool) (fun ms => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) ms)
    (fun s _ ih ms => @List.rec Nat (fun _ => Bool) false (fun m t _ => andB (f s m) (ih t)) ms) l ms
def realOK (P : Par) (cn : KConst) (rest rho : Nat) (g : Group) (ms : List Nat) : Bool :=
  (fun sa : Nat =>
    andB (andB (andB (Nat.ble P.ff 42) (Nat.ble g.a 1048576)) (andB (Nat.ble 1 (lenL g.offs)) (rhoOK sa rho)))
      (andB (allL (offOK (Nat.pow 2 (Nat.add P.su 1)) (Nat.div 12582912 (Nat.mul P.c P.nc)) sa) g.offs)
        (shapesR (shapeR (tabAt (Nat.add 20 P.ff)) (Nat.add 20 P.ff) (Nat.mul (Nat.pow 2 P.sx) (Nat.pow P.tt 2)) (Nat.mul (Nat.pow 2 (Nat.add P.sx 5)) (Nat.pow P.tt 2)) g.a sa
          (Nat.add (Nat.add (turnN cn (Nat.mul P.c P.nc) rho) (Nat.mul rest (Nat.pow 2 100))) 632848772800556705361020698487109424874094202164) (lenL g.offs)) g.shapes ms)))
    (Cs.s (csU (Nat.add 1048576 g.a)))
def kR : KConst := ⟨3468000, 1403000, 794000, 92800, 454000, 49100, 5980, 609000, 69000, 9020, 1421⟩
def kA : KConst := ⟨3353000, 1255000, 664000, 78200, 442000, 46900, 5570, 841000, 90400, 10900, 1563⟩
end E99Hoop.PairCert
end

section -- E99Hoop.Dens.IsoRatio
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
def IsoFour {ι : Type*} (G : Set Pl) (m : Measure Pl) (E : ι → Set Pl) (C : ℝ) : Prop :=
  ∀ x : Pl, ∀ r : ℝ, 0 < r → closedBall x (4 * r) ⊆ G →
    ∃ i, volume.real (ball x r \ E i) ≤ C * m.real (closedBall x (4 * r)) ^ 2
universe u
theorem iso_of_isoFour (C : ℝ) (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {ι : Type u} {G : Set Pl} {m : Measure Pl} [IsFiniteMeasure m]
    {E : ι → Set Pl}, IsPartition G E → IsoFour G m E C → Iso G m E C' := by
  obtain ⟨T, hT, hTf, hTc⟩ := (isCompact_closedBall (0 : Pl) 1).finite_cover_balls (e := 1 / 4) (by norm_num)
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  let Tf := hTf.toFinset
  set K := 128 * C + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Tf.card * C + Real.pi * K, by positivity, ?_⟩
  intro ι G m _ E hE hiso x r hr hG
  set M := m.real (closedBall x (2 * r)) with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hsmall : ∀ y ∈ closedBall x r, ∃ i, volume.real (ball y (r / 4) \ E i) ≤ C * M ^ 2 := by
    intro y hy
    have h1 : closedBall y (4 * (r / 4)) ⊆ closedBall x (2 * r) :=
      closedBall_subset_closedBall' (by have := mem_closedBall.1 hy; linarith)
    obtain ⟨i, hi⟩ := hiso y (r / 4) (by positivity) (h1.trans hG)
    refine ⟨i, hi.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono h1) 2
  by_cases hbig : r ^ 2 ≤ K * M ^ 2
  · obtain ⟨i, -⟩ := hsmall x (mem_closedBall_self hr.le)
    refine ⟨i, ?_⟩
    have h1 : volume.real (ball x r \ E i) ≤ Real.pi * r ^ 2 := by
      rw [← volume_real_ball x hr.le]
      exact measureReal_mono sdiff_subset measure_ball_lt_top.ne
    have h2 : 0 ≤ (Tf.card : ℝ) * C * M ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbig hpi.le]
  push Not at hbig
  have : Nonempty ι := (hsmall x (mem_closedBall_self hr.le)).nonempty
  choose! i hi using hsmall
  have hstep : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, dist y z ≤ r / 8 → i y = i z := by
    intro y hy z hz hyz
    by_contra hne
    have h1 : ball y (r / 8) ⊆ (ball y (r / 4) \ E (i y)) ∪ (ball z (r / 4) \ E (i z)) := by
      intro w hw
      have hw1 := mem_ball.1 hw
      by_cases hwE : w ∈ E (i y)
      · refine Or.inr ⟨?_, fun h => Set.disjoint_left.1 (hE.disj hne) hwE h⟩
        have := dist_triangle w y z
        exact mem_ball.2 (by linarith)
      · exact Or.inl ⟨mem_ball.2 (by linarith), hwE⟩
    have hfin : volume ((ball y (r / 4) \ E (i y)) ∪ (ball z (r / 4) \ E (i z))) ≠ ⊤ :=
      ((measure_mono (union_subset_union sdiff_subset sdiff_subset)).trans_lt
        ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, measure_ball_lt_top⟩))).ne
    have h2 := (measureReal_mono h1 hfin).trans (measureReal_union_le _ _)
    rw [volume_real_ball _ (by positivity)] at h2
    have h3 := hi y hy
    have h4 := hi z hz
    have h5 : r ^ 2 ≤ Real.pi * r ^ 2 := le_mul_of_one_le_left (sq_nonneg r) hpi1
    nlinarith [sq_nonneg M]
  have hall : ∀ y ∈ closedBall x r, i y = i x := by
    intro y hy
    have hy' : ‖y - x‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
    let p : ℕ → Pl := fun k => x + ((k : ℝ) / 8) • (y - x)
    have hp : ∀ k ≤ 8, p k ∈ closedBall x r := by
      intro k hk
      have hk' : (k : ℝ) ≤ 8 := by exact_mod_cast hk
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : (k : ℝ) / 8 ≤ 1 := by linarith
      nlinarith [norm_nonneg (y - x), show (0 : ℝ) ≤ (k : ℝ) / 8 by positivity]
    have hk : ∀ k ≤ 8, i (p k) = i x := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [p]
      | succ k ih =>
        intro hk
        rw [← ih (by omega)]
        refine hstep _ (hp _ hk) _ (hp _ (by omega)) ?_
        have e1 : p (k + 1) - p k = (1 / 8 : ℝ) • (y - x) := by
          simp only [p]
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1
          push_cast
          ring
        rw [dist_eq_norm, e1, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
    have := hk 8 le_rfl
    simpa [p] using this
  refine ⟨i x, ?_⟩
  have hcov : ball x r \ E (i x) ⊆ ⋃ w ∈ Tf, ball (x + r • w) (r / 4) \ E (i x) := by
    rintro z ⟨hz, hzE⟩
    have h1 : r⁻¹ • (z - x) ∈ closedBall (0 : Pl) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_le_one hr,
        ← dist_eq_norm]
      exact (mem_ball.1 hz).le
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hTc h1)
    refine mem_iUnion₂.2 ⟨w, hTf.mem_toFinset.2 hw, ?_, hzE⟩
    have e1 : z - (x + r • w) = r • (r⁻¹ • (z - x) - w) := by
      rw [smul_sub, smul_inv_smul₀ hr.ne']
      abel
    rw [mem_ball, dist_eq_norm] at hzw ⊢
    rw [e1, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hfin : volume (⋃ w ∈ Tf, ball (x + r • w) (r / 4) \ E (i x)) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun w _ =>
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top)).ne
  have hw : ∀ w ∈ Tf, volume.real (ball (x + r • w) (r / 4) \ E (i x)) ≤ C * M ^ 2 := by
    intro w hw
    have h1 : x + r • w ∈ closedBall x r := by
      have h2 := hT (hTf.mem_toFinset.1 hw)
      rw [mem_closedBall, dist_zero_right] at h2
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    rw [← hall _ h1]
    exact hi _ h1
  calc volume.real (ball x r \ E (i x)) ≤ volume.real (⋃ w ∈ Tf, ball (x + r • w) (r / 4) \ E (i x)) := measureReal_mono hcov hfin
    _ ≤ ∑ w ∈ Tf, volume.real (ball (x + r • w) (r / 4) \ E (i x)) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ w ∈ Tf, C * M ^ 2 := Finset.sum_le_sum hw
    _ = Tf.card * C * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Tf.card * C + Real.pi * K) * M ^ 2 := by
        have : 0 ≤ Real.pi * K * M ^ 2 := by positivity
        linarith
end E99Hoop.Dens
end

section -- E99Hoop.Dens.Labels
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
variable {ι : Type*} {G : Set Pl} {m : Measure Pl} {ϑ : ℝ} {lab : Pl → ℝ → ι}
def Clean (G : Set Pl) (m : Measure Pl) (ϑ : ℝ) (y : Pl) (s : ℝ) : Prop :=
  0 < s ∧ closedBall y s ⊆ G ∧ m.real (closedBall y s) ≤ ϑ * s
def Compat (G : Set Pl) (m : Measure Pl) (ϑ : ℝ) (lab : Pl → ℝ → ι) : Prop :=
  ∀ y s y' s', Clean G m ϑ y s → Clean G m ϑ y' s' → s / 2 ≤ s' → s' ≤ s →
    (∃ w, closedBall w (3 * s' / 4) ⊆ closedBall y s ∩ closedBall y' s') → lab y s = lab y' s'
def goodSet (G : Set Pl) (m : Measure Pl) (ϑ δ : ℝ) : Set Pl :=
  {x | ∀ s, 0 < s → s < δ → Clean G m (ϑ / 8) x s}
def classOf (G : Set Pl) (m : Measure Pl) (ϑ : ℝ) (lab : Pl → ℝ → ι) (i : ι) : Set Pl :=
  {x | ∃ δ > 0, ∀ s, 0 < s → s < δ → Clean G m (ϑ / 8) x s ∧ lab x s = i}
lemma Clean.weaken (hϑ : 0 < ϑ) {y : Pl} {s : ℝ} (h : Clean G m (ϑ / 8) y s) : Clean G m ϑ y s := by
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have := h.1
  nlinarith [mul_pos hϑ this]
lemma lab_eq_of_good (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) {x : Pl} {δ : ℝ} (hx : x ∈ goodSet G m ϑ δ)
    {s s' : ℝ} (hs' : 0 < s') (hss : s' ≤ s) (hs : s < δ) : lab x s = lab x s' := by
  have key : ∀ n : ℕ, ∀ t, s / 2 ^ n ≤ t → 0 < t → t ≤ s → lab x s = lab x t := by
    intro n
    induction n with
    | zero =>
      intro t h1 _ h3
      have : t = s := le_antisymm h3 (by simpa using h1)
      rw [this]
    | succ n ih =>
      intro t h1 h2 h3
      by_cases h : s / 2 ^ n ≤ t
      · exact ih t h h2 h3
      push Not at h
      have h4 : t ≤ min (2 * t) s := le_min (by linarith) h3
      have h5 : 0 < min (2 * t) s := lt_of_lt_of_le h2 h4
      have h6 : s / 2 ^ n ≤ min (2 * t) s := by
        refine le_min ?_ ?_
        · have : s / 2 ^ (n + 1) = s / 2 ^ n / 2 := by rw [pow_succ]; field_simp
          linarith
        · exact div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      rw [ih _ h6 h5 (min_le_right _ _)]
      refine hc _ _ _ _ ((hx _ h5 (lt_of_le_of_lt (min_le_right _ _) hs)).weaken hϑ)
        ((hx _ h2 (lt_of_le_of_lt h3 hs)).weaken hϑ) ?_ h4 ⟨x, ?_⟩
      · have := min_le_left (2 * t) s
        linarith
      · exact subset_inter (closedBall_subset_closedBall (by linarith)) (closedBall_subset_closedBall (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (s / s')
  refine key n s' ?_ hs' hss
  have h2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [div_le_iff₀ (by positivity)]
  have h3 := (div_lt_iff₀ hs').1 (hn.trans h2)
  linarith [mul_comm s' ((2 : ℝ) ^ n)]
lemma mem_classOf_of_good (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) {x : Pl} {δ s : ℝ} (hx : x ∈ goodSet G m ϑ δ)
    (hs : 0 < s) (hsδ : s < δ) : x ∈ classOf G m ϑ lab (lab x s) :=
  ⟨s, hs, fun t ht hts => ⟨hx t ht (hts.trans hsδ), (lab_eq_of_good hϑ hc hx ht hts.le hsδ).symm⟩⟩
lemma lab_of_mem_classOf (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) {x : Pl} {δ s : ℝ} (hx : x ∈ goodSet G m ϑ δ)
    (hs : 0 < s) (hsδ : s < δ) {i : ι} (hi : x ∈ classOf G m ϑ lab i) : lab x s = i := by
  obtain ⟨η, hη, h⟩ := hi
  have h1 : 0 < min (η / 2) s := lt_min (by linarith) hs
  rw [lab_eq_of_good hϑ hc hx h1 (min_le_right _ _) hsδ]
  exact (h _ h1 (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
lemma classOf_disjoint : Pairwise (Function.onFun Disjoint (classOf G m ϑ lab)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
  have h1 : 0 < min δ δ' / 2 := by have := lt_min hδ hδ'; linarith
  have h2 : min δ δ' / 2 < min δ δ' := by linarith
  exact hij ((h _ h1 (h2.trans_le (min_le_left _ _))).2.symm.trans (h' _ h1 (h2.trans_le (min_le_right _ _))).2)
lemma classOf_subset (i : ι) : classOf G m ϑ lab i ⊆ G := by
  rintro x ⟨δ, hδ, h⟩
  exact (h (δ / 2) (by linarith) (by linarith)).1.2.1 (mem_closedBall_self (by linarith))
lemma ae_good [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) :
    ∀ᵐ x ∂(volume : Measure Pl), x ∈ G → ∃ δ > 0, x ∈ goodSet G m ϑ δ := by
  filter_upwards [ae_mass_div_tendsto_zero m] with x hx hxG
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x hxG
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, m.real (closedBall x r) / r < ϑ / 8 := hx.eventually_lt_const (by linarith)
  obtain ⟨η, hη, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  have hη : 0 < η := hη
  refine ⟨min ε η, lt_min hε hη, fun s hs hs' => ⟨hs, ?_, ?_⟩⟩
  · exact (closedBall_subset_ball (hs'.trans_le (min_le_left _ _))).trans hεG
  · have h2 : m.real (closedBall x s) / s < ϑ / 8 := h ⟨hs, hs'.trans_le (min_le_right _ _)⟩
    exact ((div_lt_iff₀ hs).1 h2).le
lemma isOpen_setOf_closedBall_subset (hG : IsOpen G) (q : ℝ) : IsOpen {x : Pl | closedBall x q ⊆ G} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall x q).exists_cthickening_subset_open hG hx
  refine ⟨δ, hδ, fun y hy z hz => h ?_⟩
  refine mem_cthickening_of_dist_le z (z + (x - y)) δ _ ?_ ?_
  · rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rwa [show z + (x - y) - x = z - y by abel]
  · rw [mem_ball, dist_eq_norm] at hy
    rw [dist_eq_norm, show z - (z + (x - y)) = y - x by abel]
    exact hy.le
lemma goodSet_measurable [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) (δ : ℝ) : MeasurableSet (goodSet G m ϑ δ) := by
  have h : goodSet G m ϑ δ = ⋂ q : ℚ, {x : Pl | 0 < (q : ℝ) → (q : ℝ) < δ →
      closedBall x q ⊆ G ∧ m.real (closedBall x q) ≤ ϑ / 8 * q} := by
    ext x
    simp only [goodSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h q h1 h2
      exact (h q h1 h2).2
    · intro h s h1 h2
      refine ⟨h1, ?_, ?_⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
        exact (closedBall_subset_closedBall hq1.le).trans (h q (h1.trans hq1) hq2).1
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have h0 : 0 < 8 * ε / ϑ := by positivity
        have h3 : s < min δ (s + 8 * ε / ϑ) := lt_min h2 (by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3
        have h4 := (h q (h1.trans hq1) (hq2.trans_le (min_le_left _ _))).2
        have h5 : (q : ℝ) ≤ s + 8 * ε / ϑ := (hq2.trans_le (min_le_right _ _)).le
        calc m.real (closedBall x s) ≤ m.real (closedBall x q) := measureReal_mono (closedBall_subset_closedBall hq1.le)
          _ ≤ ϑ / 8 * q := h4
          _ ≤ ϑ / 8 * (s + 8 * ε / ϑ) := by gcongr
          _ = ϑ / 8 * s + ε := by field_simp
  rw [h]
  refine MeasurableSet.iInter fun q => ?_
  by_cases h1 : 0 < (q : ℝ) ∧ (q : ℝ) < δ
  · simp only [h1.1, h1.2, forall_const]
    exact (isOpen_setOf_closedBall_subset hG q).measurableSet.inter
      (measurableSet_le (measurable_mass m q).ennreal_toReal measurable_const)
  · have huniv : {x : Pl | 0 < (q : ℝ) → (q : ℝ) < δ →
        closedBall x q ⊆ G ∧ m.real (closedBall x q) ≤ ϑ / 8 * q} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun x h2 h3 => absurd ⟨h2, h3⟩ h1
    rw [huniv]
    exact MeasurableSet.univ
lemma classOf_measurable [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) (i : ι) :
    MeasurableSet (classOf G m ϑ lab i) := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd : ∀ n, 0 < d n := fun n => by positivity
  have h : classOf G m ϑ lab i = ⋃ n : ℕ, (goodSet G m ϑ (d n) ∩
      ⋃ x ∈ classOf G m ϑ lab i ∩ goodSet G m ϑ (d n), ball x (d n / 8)) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨δ, hδ, hx'⟩ := id hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have h1 : x ∈ goodSet G m ϑ (d n) := fun s h1 h2 => (hx' s h1 (h2.trans hn)).1
      exact ⟨n, h1, x, ⟨hx, h1⟩, mem_ball_self (by have := hd n; linarith)⟩
    · rintro ⟨n, h1, y, ⟨h2, h3⟩, h4⟩
      have hdn := hd n
      have e1 : lab y (d n / 2) = i := lab_of_mem_classOf hϑ hc h3 (by linarith) (by linarith) h2
      have e2 : lab x (d n / 2) = lab y (d n / 2) := by
        refine hc _ _ _ _ ((h1 _ (by linarith) (by linarith)).weaken hϑ) ((h3 _ (by linarith) (by linarith)).weaken hϑ)
          (by linarith) le_rfl ⟨x, subset_inter (closedBall_subset_closedBall (by linarith)) ?_⟩
        refine closedBall_subset_closedBall' ?_
        have := mem_ball.1 h4
        linarith
      have := mem_classOf_of_good hϑ hc h1 (s := d n / 2) (by linarith) (by linarith)
      rwa [e2, e1] at this
  rw [h]
  exact MeasurableSet.iUnion fun n => (goodSet_measurable hG hϑ _).inter
    (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet
theorem classOf_isPartition [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) :
    IsPartition G (classOf G m ϑ lab) where
  meas := classOf_measurable hG hϑ hc
  disj := classOf_disjoint
  sub := classOf_subset
  cover := by
    have h := ae_good (m := m) hG hϑ
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    rintro x ⟨hxG, hx⟩ h1
    obtain ⟨δ, hδ, h2⟩ := h1 hxG
    exact hx (mem_iUnion.2 ⟨_, mem_classOf_of_good hϑ hc h2 (s := δ / 2) (by linarith) (by linarith)⟩)
lemma area_heavy_le [IsFiniteMeasure m] {T B : Set Pl} {R k : ℝ} (hk : 0 < k)
    (h : ∀ z ∈ T, ∃ t, 0 < t ∧ t ≤ R ∧ closedBall z t ⊆ B ∧ k * t ≤ m.real (closedBall z t)) :
    volume T ≤ ENNReal.ofReal (25 * Real.pi / k ^ 2 * m.real B ^ 2) := by
  choose! t ht0 htR htB htm using h
  obtain ⟨u, huT, hud, hu⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall T (fun z => z) t R htR 5 (by norm_num)
  have hcount : u.Countable := by
    refine hud.countable_of_nonempty_interior fun z hz => ?_
    exact ⟨z, ball_subset_interior_closedBall (mem_ball_self (ht0 z (huT hz)))⟩
  have h1 : T ⊆ ⋃ z ∈ u, closedBall z (5 * t z) := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := hu z hz
    exact mem_biUnion hb (hzb (mem_closedBall_self (ht0 z hz).le))
  have : Countable u := hcount.to_subtype
  set S : ENNReal := ∑' z : u, ENNReal.ofReal (t z) with hS
  have hSM : S ≤ ENNReal.ofReal (m.real B / k) := by
    have h2 : ∀ z : u, ENNReal.ofReal (t z) ≤ ENNReal.ofReal (1 / k) * m (closedBall (z : Pl) (t z)) := by
      intro z
      have h3 := htm z (huT z.2)
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hk]
      linarith
    calc S ≤ ∑' z : u, ENNReal.ofReal (1 / k) * m (closedBall (z : Pl) (t z)) := ENNReal.tsum_le_tsum h2
      _ = ENNReal.ofReal (1 / k) * ∑' z : u, m (closedBall (z : Pl) (t z)) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 / k) * m (⋃ z ∈ u, closedBall z (t z)) := by
          rw [measure_biUnion hcount hud fun z _ => isClosed_closedBall.measurableSet]
      _ ≤ ENNReal.ofReal (1 / k) * m B := by
          gcongr
          exact iUnion₂_subset fun z hz => htB z (huT hz)
      _ = ENNReal.ofReal (m.real B / k) := by
          rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc volume T ≤ volume (⋃ z ∈ u, closedBall z (5 * t z)) := measure_mono h1
    _ ≤ ∑' z : u, volume (closedBall (z : Pl) (5 * t z)) := measure_biUnion_le _ hcount _
    _ ≤ ∑' z : u, ENNReal.ofReal (25 * Real.pi) * (ENNReal.ofReal (t z) * S) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        have h0 := (ht0 z (huT z.2)).le
        have h3 : volume (closedBall (z : Pl) (5 * t z)) =
            ENNReal.ofReal (25 * Real.pi) * (ENNReal.ofReal (t z) * ENNReal.ofReal (t z)) := by
          rw [← ofReal_measureReal measure_closedBall_lt_top.ne, volume_real_closedBall _ (by linarith), ← ENNReal.ofReal_mul h0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [h3]
        gcongr
        exact ENNReal.le_tsum (f := fun w : u => ENNReal.ofReal (t w)) z
    _ = ENNReal.ofReal (25 * Real.pi) * (S * S) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal (25 * Real.pi) * (ENNReal.ofReal (m.real B / k) * ENNReal.ofReal (m.real B / k)) := by gcongr
    _ = ENNReal.ofReal (25 * Real.pi / k ^ 2 * m.real B ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
theorem iso_of_labels [IsFiniteMeasure m] (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) :
    Iso G m (classOf G m ϑ lab) (1600 * Real.pi / ϑ ^ 2) := by
  intro x r hr hG
  have hpi := Real.pi_pos
  by_cases hcl : m.real (closedBall x (2 * r)) ≤ ϑ * (2 * r)
  · refine ⟨lab x (2 * r), ?_⟩
    have hx : Clean G m ϑ x (2 * r) := ⟨by linarith, hG, hcl⟩
    have h1 : volume (ball x r \ classOf G m ϑ lab (lab x (2 * r))) ≤
        ENNReal.ofReal (25 * Real.pi / (ϑ / 8) ^ 2 * m.real (closedBall x (2 * r)) ^ 2) := by
      refine area_heavy_le (R := r) (by linarith) ?_
      rintro z ⟨hz, hzc⟩
      have hzr : dist z x < r := mem_ball.1 hz
      by_contra! hcon
      have hsub : ∀ t ≤ r, closedBall z t ⊆ closedBall x (2 * r) := fun t ht =>
        closedBall_subset_closedBall' (by linarith)
      have hz1 : ∀ t, 0 < t → t ≤ r → Clean G m (ϑ / 8) z t := fun t ht0 htr =>
        ⟨ht0, (hsub t htr).trans hG, (hcon t ht0 htr (hsub t htr)).le⟩
      have hz2 : z ∈ goodSet G m ϑ r := fun s h1 h2 => hz1 s h1 h2.le
      have e1 : lab x (2 * r) = lab z r := by
        refine hc _ _ _ _ hx ((hz1 r hr le_rfl).weaken hϑ) (by linarith) (by linarith) ⟨z, ?_⟩
        exact subset_inter (hsub _ (by linarith)) (closedBall_subset_closedBall (by linarith))
      have e2 : lab z r = lab z (r / 2) := by
        refine hc _ _ _ _ ((hz1 r hr le_rfl).weaken hϑ) ((hz1 (r / 2) (by linarith) (by linarith)).weaken hϑ)
          le_rfl (by linarith) ⟨z, ?_⟩
        exact subset_inter (closedBall_subset_closedBall (by linarith)) (closedBall_subset_closedBall (by linarith))
      have := mem_classOf_of_good hϑ hc hz2 (s := r / 2) (by linarith) (by linarith)
      rw [← e2, ← e1] at this
      exact hzc this
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans (le_of_eq ?_)
    field_simp
    ring
  · push Not at hcl
    refine ⟨lab x (2 * r), ?_⟩
    have h1 : volume.real (ball x r \ classOf G m ϑ lab (lab x (2 * r))) ≤ Real.pi * r ^ 2 := by
      rw [← volume_real_ball x hr.le]
      exact measureReal_mono sdiff_subset measure_ball_lt_top.ne
    refine h1.trans ?_
    have h2 : r ^ 2 * ϑ ^ 2 ≤ m.real (closedBall x (2 * r)) ^ 2 := by
      rw [← mul_pow]
      have : 0 < r * ϑ := by positivity
      exact pow_le_pow_left₀ this.le (by nlinarith) 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hpi.le, sq_nonneg (m.real (closedBall x (2 * r)))]
end E99Hoop.Dens
end

section -- E99Hoop.Dens.Shift
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
structure IsTest (G : Set Pl) (φ : Pl → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ G
namespace IsTest
variable {G : Set Pl} {φ : Pl → ℝ}
lemma cont (h : IsTest G φ) : Continuous φ := h.smooth.continuous
lemma diff (h : IsTest G φ) : Differentiable ℝ φ := h.smooth.differentiable one_ne_zero
lemma cont_fderiv (h : IsTest G φ) : Continuous (fderiv ℝ φ) := h.smooth.continuous_fderiv one_ne_zero
lemma cont_fderiv_apply (h : IsTest G φ) (v : Pl) : Continuous fun z => fderiv ℝ φ z v :=
  h.cont_fderiv.clm_apply continuous_const
lemma compact_fderiv (h : IsTest G φ) : HasCompactSupport (fderiv ℝ φ) := h.compact.fderiv ℝ
lemma compact_fderiv_apply (h : IsTest G φ) (v : Pl) : HasCompactSupport fun z => fderiv ℝ φ z v :=
  h.compact.fderiv_apply ℝ v
lemma integrable (h : IsTest G φ) (μ : Measure Pl) [IsFiniteMeasureOnCompacts μ] : Integrable φ μ :=
  h.cont.integrable_of_hasCompactSupport h.compact
lemma integrable_fderiv_apply (h : IsTest G φ) (v : Pl) : Integrable fun z => fderiv ℝ φ z v :=
  (h.cont_fderiv_apply v).integrable_of_hasCompactSupport (h.compact_fderiv_apply v)
lemma mono (h : IsTest G φ) {G' : Set Pl} (hG : G ⊆ G') : IsTest G' φ := ⟨h.smooth, h.compact, h.supp.trans hG⟩
lemma eq_zero (h : IsTest G φ) {z : Pl} (hz : z ∉ G) : φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hz (h.supp h')
lemma fderiv_eq_zero (h : IsTest G φ) {z : Pl} (hz : z ∉ G) : fderiv ℝ φ z = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ) fun h' => hz (h.supp (tsupport_fderiv_subset ℝ h'))
end IsTest
noncomputable def shiftInt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (E : Set Pl) (f : Pl → F) (u : Pl) : F :=
  ∫ z in E, f (z + u)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ F] in
lemma exists_shift_bound {f : Pl → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ ∀ u z : Pl, ∀ U : ℝ, ‖u‖ ≤ U → ‖f (z + u)‖ ≤ (closedBall (0 : Pl) (R + U)).indicator (fun _ => M) z := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Pl)
  refine ⟨max M 0, max R 0, le_max_right _ _, le_max_right _ _, fun u z U hu => ?_⟩
  by_cases hz : z ∈ closedBall (0 : Pl) (max R 0 + U)
  · rw [indicator_of_mem hz]
    exact (hM _).trans (le_max_left _ _)
  · rw [indicator_of_notMem hz]
    have : z + u ∉ tsupport f := fun h => hz <| by
      have h1 := hR h
      rw [mem_closedBall, dist_zero_right] at h1 ⊢
      calc ‖z‖ = ‖z + u - u‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖z + u‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ max R 0 + U := add_le_add (h1.trans (le_max_left _ _)) hu
    rw [image_eq_zero_of_notMem_tsupport this, norm_zero]
lemma integrable_ball_indicator (M R : ℝ) (μ : Measure Pl) [IsFiniteMeasureOnCompacts μ] :
    Integrable ((closedBall (0 : Pl) R).indicator fun _ => M) μ :=
  (integrable_indicator_iff isClosed_closedBall.measurableSet).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
lemma continuous_shiftInt (E : Set Pl) {f : Pl → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (shiftInt E f) := by
  obtain ⟨M, R, -, -, h⟩ := exists_shift_bound hf hc
  rw [continuous_iff_continuousAt]
  intro u
  refine continuousAt_of_dominated (bound := (closedBall (0 : Pl) (R + (‖u‖ + 1))).indicator fun _ => M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u' => (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds u one_pos] with u' hu'
    refine ae_of_all _ fun z => h u' z _ ?_
    have h1 := norm_sub_norm_le u' u
    have h2 : ‖u' - u‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hu'
    linarith
  · exact (integrable_ball_indicator _ _ _).integrableOn
  · exact ae_of_all _ fun z => (hf.comp (continuous_const.add continuous_id)).continuousAt
lemma hasFDerivAt_shiftInt (E : Set Pl) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (u : Pl) :
    HasFDerivAt (shiftInt E φ) (shiftInt E (fderiv ℝ φ) u) u := by
  obtain ⟨M, R, -, -, h⟩ := exists_shift_bound hφ.cont_fderiv hφ.compact_fderiv
  have hcm : ∀ u' : Pl, Continuous fun z : Pl => z + u' := fun u' => continuous_id.add continuous_const
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u z => φ (z + u)) (F' := fun u z => fderiv ℝ φ (z + u))
    (s := ball u 1) (bound := (closedBall (0 : Pl) (R + (‖u‖ + 1))).indicator fun _ => M) (ball_mem_nhds u one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u' => (hφ.cont.comp (hcm u')).aestronglyMeasurable
  · exact ((hφ.integrable volume).comp_add_right u).integrableOn
  · exact (hφ.cont_fderiv.comp (hcm u)).aestronglyMeasurable
  · refine ae_of_all _ fun z u' hu' => h u' z _ ?_
    have h1 := norm_sub_norm_le u' u
    have h2 : ‖u' - u‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hu'
    linarith
  · exact (integrable_ball_indicator _ _ _).integrableOn
  · refine ae_of_all _ fun z u' _ => ?_
    have h1 := (hφ.diff (z + u')).hasFDerivAt
    have h2 := h1.comp u' ((hasFDerivAt_id u').const_add z)
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2
lemma shiftInt_apply (E : Set Pl) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (u v : Pl) :
    shiftInt E (fderiv ℝ φ) u v = shiftInt E (fun z => fderiv ℝ φ z v) u := by
  have h : Integrable (fun z => fderiv ℝ φ (z + u)) (volume.restrict E) :=
    ((hφ.cont_fderiv.integrable_of_hasCompactSupport hφ.compact_fderiv).comp_add_right u).integrableOn
  exact ContinuousLinearMap.integral_apply h v
lemma shiftInt_eq_integral_indicator {E : Set Pl} (hE : MeasurableSet E) (φ : Pl → ℝ) (u : Pl) :
    shiftInt E φ u = ∫ y, E.indicator (fun _ => (1 : ℝ)) (y - u) * φ y := by
  rw [shiftInt, ← integral_indicator hE,
    ← integral_add_right_eq_self (fun y => E.indicator (fun _ => (1 : ℝ)) (y - u) * φ y) u]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ E <;> simp [hz]
lemma exists_bump : ∃ ρ : Pl → ℝ, ∃ L : ℝ, 0 ≤ L ∧ IsTest univ ρ ∧ (∀ w, 0 ≤ ρ w) ∧ ∫ w, ρ w = 1 ∧
    (∀ w v : Pl, |fderiv ℝ ρ w v| ≤ (ball (0 : Pl) 1).indicator (fun _ => L) w * ‖v‖) := by
  let b : ContDiffBump (0 : Pl) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have ht : IsTest univ (b.normed volume) := ⟨(b.contDiff_normed (n := 1)), b.hasCompactSupport_normed, subset_univ _⟩
  obtain ⟨L, hL⟩ := ht.compact_fderiv.exists_bound_of_continuous ht.cont_fderiv
  refine ⟨b.normed volume, L, (norm_nonneg _).trans (hL 0), ht, b.nonneg_normed, b.integral_normed, fun w v => ?_⟩
  by_cases hw : w ∈ ball (0 : Pl) 1
  · rw [indicator_of_mem hw, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (b.normed volume) w).le_opNorm v).trans (by gcongr; exact hL w)
  · have : fderiv ℝ (b.normed volume) w = 0 := by
      refine image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (b.normed volume)) fun h' => hw ?_
      have := tsupport_fderiv_subset ℝ h'
      rw [b.tsupport_normed_eq] at this
      exact closedBall_subset_ball (by norm_num) this
    rw [this, indicator_of_notMem hw]
    simp
lemma integral_fderiv_eq_zero {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (v : Pl) : ∫ z, fderiv ℝ φ z v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Pl)) (f := fun _ => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hφ.integrable_fderiv_apply v) (by simpa using hφ.integrable volume)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.diff x)
  simpa using h
lemma mollified_flux (E : Set Pl) {G : Set Pl} {φ ρ : Pl → ℝ} (hφ : IsTest G φ) (hρ : IsTest univ ρ) (v : Pl) (r : ℝ) :
    r * ∫ w, ρ w * shiftInt E (fun z => fderiv ℝ φ z v) (r • w) = - ∫ w, fderiv ℝ ρ w v * shiftInt E φ (r • w) := by
  have hs : Continuous fun w : Pl => r • w := continuous_const_smul r
  have hd : ∀ w, HasFDerivAt (fun w : Pl => shiftInt E φ (r • w))
      ((shiftInt E (fderiv ℝ φ) (r • w)).comp (r • ContinuousLinearMap.id ℝ Pl)) w := fun w =>
    (hasFDerivAt_shiftInt E hφ (r • w)).comp w ((hasFDerivAt_id w).const_smul r)
  have hdv : ∀ w, fderiv ℝ (fun w : Pl => shiftInt E φ (r • w)) w v = r * shiftInt E (fun z => fderiv ℝ φ z v) (r • w) := by
    intro w
    rw [(hd w).fderiv, ← shiftInt_apply E hφ]
    simp
  have hc1 : Continuous fun w : Pl => shiftInt E φ (r • w) := (continuous_shiftInt E hφ.cont hφ.compact).comp hs
  have hc2 : Continuous fun w : Pl => shiftInt E (fun z => fderiv ℝ φ z v) (r • w) :=
    (continuous_shiftInt E (hφ.cont_fderiv_apply v) (hφ.compact_fderiv_apply v)).comp hs
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Pl)) (f := ρ)
    (g := fun w : Pl => shiftInt E φ (r • w)) (v := v)
    (((hρ.cont_fderiv_apply v).mul hc1).integrable_of_hasCompactSupport (hρ.compact_fderiv_apply v).mul_right)
    (by
      simp_rw [hdv]
      exact (hρ.cont.mul (continuous_const.mul hc2)).integrable_of_hasCompactSupport hρ.compact.mul_right)
    ((hρ.cont.mul hc1).integrable_of_hasCompactSupport hρ.compact.mul_right)
    (fun x _ => hρ.diff x) (fun x _ => (hd x).differentiableAt)
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hdv]
  ring
lemma tendsto_mollified (E : Set Pl) {f ρ : Pl → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hρ : IsTest univ ρ)
    (h1 : ∫ w, ρ w = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, ρ w * shiftInt E f (r n • w)) atTop (𝓝 (∫ z in E, f z)) := by
  have hcs := continuous_shiftInt E hf hc
  have hlim : ∫ w, ρ w * shiftInt E f 0 = ∫ z in E, f z := by
    rw [integral_mul_const, h1, one_mul]
    simp [shiftInt]
  have hb : ∀ u, ‖shiftInt E f u‖ ≤ ∫ z, ‖f z‖ := by
    intro u
    calc ‖shiftInt E f u‖ ≤ ∫ z in E, ‖f (z + u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖f (z + u)‖ := setIntegral_le_integral
          ((hf.integrable_of_hasCompactSupport hc).norm.comp_add_right u) (ae_of_all _ fun _ => norm_nonneg _)
      _ = ∫ z, ‖f z‖ := integral_add_right_eq_self (fun z => ‖f z‖) u
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖ρ w‖ * ∫ z, ‖f z‖) ?_ ?_ ?_ ?_
  · exact fun n => (hρ.cont.mul (hcs.comp (continuous_const_smul (r n)))).aestronglyMeasurable
  · exact (hρ.integrable volume).norm.mul_const _
  · intro n
    refine ae_of_all _ fun w => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · refine ae_of_all _ fun w => Tendsto.const_mul _ ?_
    have h2 : Tendsto (fun n => r n • w) atTop (𝓝 (0 : Pl)) := by simpa using hr.smul_const w
    exact (hcs.tendsto 0).comp h2
end E99Hoop.Dens
end

section -- E99Hoop.Interfaces.Smooth
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
noncomputable section
section weak
variable {Λ : NNReal} {a b : ℝ}
theorem integrableOn_deriv {f : ℝ → ℝ} (hf : LipschitzWith Λ f) (S : Set ℝ) : IntegrableOn (deriv f) (S ∩ Set.Ioc a b) :=
  (Measure.integrableOn_of_bounded (M := Λ) measure_Ioc_lt_top.ne (measurable_deriv f).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf)).mono_set Set.inter_subset_right
theorem integral_deriv_Ioc {f : ℝ → ℝ} (hf : LipschitzWith Λ f) {c d : ℝ} (hcd : c ≤ d) : ∫ x in Set.Ioc c d, deriv f x = f d - f c := by
  rw [← intervalIntegral.integral_of_le hcd]
  exact hf.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub
theorem hasSum_len {ι : Type*} [Countable ι] {K : ι → Set ℝ} (hK : ∀ i, MeasurableSet (K i)) (hd : Pairwise (Function.onFun Disjoint K)) (a b : ℝ) :
    Summable fun i => volume.real (K i ∩ Set.Ioc a b) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := fun _ : ℝ => (1 : ℝ)) (s := fun i => K i ∩ Set.Ioc a b)
    (fun i => (hK i).inter measurableSet_Ioc) (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
    ((integrableOn_const measure_Ioc_lt_top.ne).mono_set (Set.iUnion_subset fun i => Set.inter_subset_right))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h.summable
theorem norm_integral_deriv_le {f : ℝ → ℝ} (hf : LipschitzWith Λ f) (S : Set ℝ) :
    ‖∫ x in S ∩ Set.Ioc a b, deriv f x‖ ≤ Λ * volume.real (S ∩ Set.Ioc a b) :=
  norm_setIntegral_le_of_norm_le_const ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top) fun _ _ => norm_deriv_le_of_lipschitz hf
theorem tendsto_tsum_deriv {ι : Type*} [Countable ι] {K : ι → Set ℝ} (hK : ∀ i, MeasurableSet (K i)) (hd : Pairwise (Function.onFun Disjoint K))
    {f : ι → ℕ → ℝ → ℝ} {g : ι → ℝ → ℝ} (hf : ∀ i n, LipschitzWith Λ (f i n))
    (h : ∀ i, Tendsto (fun n => ∫ x in K i ∩ Set.Ioc a b, deriv (f i n) x) atTop (𝓝 (∫ x in K i ∩ Set.Ioc a b, deriv (g i) x))) :
    Tendsto (fun n => ∑' i, ∫ x in K i ∩ Set.Ioc a b, deriv (f i n) x) atTop (𝓝 (∑' i, ∫ x in K i ∩ Set.Ioc a b, deriv (g i) x)) :=
  tendsto_tsum_of_dominated_convergence ((hasSum_len hK hd a b).mul_left (Λ : ℝ)) h
    (Eventually.of_forall fun n i => norm_integral_deriv_le (hf i n) _)
theorem tendsto_setIntegral_deriv {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, LipschitzWith Λ (f n)) (hg : LipschitzWith Λ g)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun n => ∫ x in S ∩ Set.Ioc a b, deriv (f n) x) atTop (𝓝 (∫ x in S ∩ Set.Ioc a b, deriv g x)) := by
  have hI : ∀ c d : ℝ, Tendsto (fun n => ∫ x in Set.Ioc c d, deriv (f n) x) atTop (𝓝 (∫ x in Set.Ioc c d, deriv g x)) := by
    intro c d
    rcases le_total c d with hcd | hcd
    · simp_rw [integral_deriv_Ioc (hf _) hcd, integral_deriv_Ioc hg hcd]
      exact (h d).sub (h c)
    · simp [Set.Ioc_eq_empty (not_lt.2 hcd)]
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => Tendsto (fun n => ∫ x in S ∩ Set.Ioc a b, deriv (f n) x) atTop (𝓝 (∫ x in S ∩ Set.Ioc a b, deriv g x)))
    ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioc ℝ)) (isPiSystem_Ioc id id) ?_ ?_ ?_ ?_ S hS
  · simp
  · rintro _ ⟨l, u, -, rfl⟩
    simp only [Set.Ioc_inter_Ioc]
    exact hI _ _
  · intro T hT ih
    have key : ∀ F : ℝ → ℝ, LipschitzWith Λ F →
        ∫ x in Tᶜ ∩ Set.Ioc a b, deriv F x = (∫ x in Set.Ioc a b, deriv F x) - ∫ x in T ∩ Set.Ioc a b, deriv F x := by
      intro F hF
      have h1 := integral_inter_add_sdiff (μ := volume) (f := deriv F) (s := Set.Ioc a b) hT
        ((integrableOn_deriv hF Set.univ).mono_set (by rw [Set.univ_inter]))
      rw [Set.inter_comm, ← Set.sdiff_eq, Set.inter_comm T]
      linarith
    simp_rw [key _ (hf _), key _ hg]
    exact (hI a b).sub ih
  · intro K hd hK ih
    have key : ∀ F : ℝ → ℝ, LipschitzWith Λ F →
        ∫ x in (⋃ i, K i) ∩ Set.Ioc a b, deriv F x = ∑' i, ∫ x in K i ∩ Set.Ioc a b, deriv F x := by
      intro F hF
      rw [Set.iUnion_inter]
      refine (hasSum_integral_iUnion (fun i => (hK i).inter measurableSet_Ioc)
        (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left) ?_).tsum_eq.symm
      rw [← Set.iUnion_inter]
      exact integrableOn_deriv hF _
    simp_rw [key _ (hf _), key _ hg]
    exact tendsto_tsum_deriv hK hd (f := fun _ n => f n) (g := fun _ => g) (fun _ n => hf n) ih
end weak
section moll
def bump (n : ℕ) : ContDiffBump (0 : R2d) where
  rIn := 1 / (n + 1) / 2
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)
def moll (n : ℕ) (ψ : R2d → ℝ) (z : R2d) : ℝ := ∫ x, (bump n).normed volume x * ψ (z - x)
variable {ψ ψ' : R2d → ℝ} (n : ℕ)
theorem integrable_moll (hψ : Continuous ψ) (z : R2d) : Integrable fun x => (bump n).normed volume x * ψ (z - x) :=
  Continuous.integrable_of_hasCompactSupport ((bump n).continuous_normed.mul (hψ.comp (continuous_const.sub continuous_id)))
    (((bump n).hasCompactSupport_normed (μ := volume)).mul_right)
theorem contDiff_moll (hψ : Continuous ψ) : ContDiff ℝ 2 (moll n ψ) := by
  have h := HasCompactSupport.contDiff_convolution_left (𝕜 := ℝ) (μ := (volume : Measure R2d)) (n := 2) (ContinuousLinearMap.lsmul ℝ ℝ)
    ((bump n).hasCompactSupport_normed (μ := volume)) ((bump n).contDiff_normed (μ := volume)) hψ.locallyIntegrable
  exact h
theorem moll_sub (hψ : Continuous ψ) (hψ' : Continuous ψ') (z : R2d) : moll n ψ z - moll n ψ' z = moll n (fun z => ψ z - ψ' z) z := by
  unfold moll
  rw [← integral_sub (integrable_moll n hψ z) (integrable_moll n hψ' z)]
  simp only [mul_sub]
theorem abs_mean_le {f : R2d → ℝ} {c : ℝ} (h : ∀ x, ‖x‖ ≤ 1 / (n + 1) → |f x| ≤ c) : |∫ x, (bump n).normed volume x * f x| ≤ c := by
  have h1 : ∫ x, (bump n).normed volume x * c = c := by rw [integral_mul_const, (bump n).integral_normed, one_mul]
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((bump n).integrable_normed.mul_const c) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg ((bump n).nonneg_normed x), Real.norm_eq_abs]
  by_cases hx : ‖x‖ ≤ 1 / (n + 1)
  · exact mul_le_mul_of_nonneg_left (h x hx) ((bump n).nonneg_normed x)
  · have : (bump n).normed volume x = 0 := by
      refine Function.notMem_support.1 fun h2 => hx ?_
      rw [(bump n).support_normed_eq, Metric.mem_ball, dist_zero_right] at h2
      exact h2.le
    rw [this, zero_mul, zero_mul]
theorem lipschitz_moll {Λ : NNReal} (hψ : LipschitzWith Λ ψ) : LipschitzWith Λ (moll n ψ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, moll, moll, ← integral_sub (integrable_moll n hψ.continuous x) (integrable_moll n hψ.continuous y)]
  simp only [← mul_sub]
  refine abs_mean_le n fun w _ => ?_
  have := hψ.dist_le_mul (x - w) (y - w)
  rwa [dist_sub_right, Real.dist_eq] at this
theorem abs_moll_sub_le {Λ : NNReal} (hψ : LipschitzWith Λ ψ) (z : R2d) : |moll n ψ z - ψ z| ≤ Λ * (1 / (n + 1)) := by
  have h1 : ψ z = ∫ x, (bump n).normed volume x * ψ z := by rw [integral_mul_const, (bump n).integral_normed, one_mul]
  have h2 : moll n ψ z - ψ z = ∫ x, (bump n).normed volume x * (ψ (z - x) - ψ z) := by
    conv_lhs => rw [h1, moll]
    rw [← integral_sub (integrable_moll n hψ.continuous z) ((bump n).integrable_normed.mul_const _)]
    simp only [mul_sub]
  rw [h2]
  refine abs_mean_le n fun w hw => ?_
  have h3 := hψ.dist_le_mul (z - w) z
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hw Λ.2)
theorem tendsto_moll {Λ : NNReal} (hψ : LipschitzWith Λ ψ) (z : R2d) : Tendsto (fun n => moll n ψ z) atTop (𝓝 (ψ z)) := by
  have h : Tendsto (fun n : ℕ => (Λ : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Λ : ℝ)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => abs_moll_sub_le n hψ z) h)
end moll
section rotGrad
def rotGrad (ψ : R2d → ℝ) (z : R2d) : R2d :=
  (-(fderiv ℝ ψ z (EuclideanSpace.single 1 1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (fderiv ℝ ψ z (EuclideanSpace.single 0 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
variable {ψ ψ' : R2d → ℝ}
theorem inner_rotGrad (ψ : R2d → ℝ) (z v : R2d) : (inner ℝ (rotGrad ψ z) v : ℝ) = -fderiv ℝ ψ z (J v) := by
  have h : J v = (-v 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    apply ext2 <;> simp
  rw [h, map_add, map_smul, map_smul, inner_eq, rotGrad]
  simp
  ring
theorem norm_rotGrad_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {z : R2d} (h : ‖fderiv ℝ ψ z‖ ≤ Λ) : ‖rotGrad ψ z‖ ≤ Λ := by
  have h1 := inner_rotGrad ψ z (rotGrad ψ z)
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 := (fderiv ℝ ψ z).le_opNorm (J (rotGrad ψ z))
  rw [norm_J, Real.norm_eq_abs] at h2
  have h3 : ‖rotGrad ψ z‖ ^ 2 ≤ Λ * ‖rotGrad ψ z‖ := by
    rw [h1]
    exact (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  rcases (norm_nonneg (rotGrad ψ z)).eq_or_lt with h0 | h0
  · rwa [← h0]
  · nlinarith
theorem contDiff_rotGrad (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (rotGrad ψ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  unfold rotGrad
  exact ((h1.clm_apply contDiff_const).neg.smul contDiff_const).add ((h1.clm_apply contDiff_const).smul contDiff_const)
theorem divg_rotGrad (h : ContDiff ℝ 2 ψ) (z : R2d) : Dens.divg (rotGrad ψ) z = 0 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  have h2 := (h1.differentiable one_ne_zero z).hasFDerivAt
  have h3 : ∀ v : R2d, HasFDerivAt (fun y => fderiv ℝ ψ y v) ((fderiv ℝ (fderiv ℝ ψ) z).flip v) z := fun v => by
    have := h2.clm_apply (hasFDerivAt_const v z)
    simpa using this
  have h4 := (((h3 (EuclideanSpace.single 1 1)).neg.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((h3 (EuclideanSpace.single 0 1)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
  have h5 : fderiv ℝ (rotGrad ψ) z = _ := HasFDerivAt.fderiv h4
  have hs : IsSymmSndFDerivAt ℝ ψ z := h.contDiffAt.isSymmSndFDerivAt (by simp)
  have h6 := hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [Dens.divg, Fin.sum_univ_two, h5]
  simp [h6]
theorem rotGrad_congr {z : R2d} (h : ψ =ᶠ[𝓝 z] ψ') : rotGrad ψ z = rotGrad ψ' z := by
  rw [rotGrad, rotGrad, h.fderiv_eq]
theorem rotGrad_sub {z : R2d} (h : DifferentiableAt ℝ ψ z) (h' : DifferentiableAt ℝ ψ' z) :
    rotGrad ψ z - rotGrad ψ' z = rotGrad (fun z => ψ z - ψ' z) z := by
  have h1 : fderiv ℝ (fun z => ψ z - ψ' z) z = fderiv ℝ ψ z - fderiv ℝ ψ' z := fderiv_fun_sub h h'
  simp only [rotGrad, h1, sub_apply]
  module
theorem tsupport_rotGrad (ψ : R2d → ℝ) : tsupport (rotGrad ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport ψ)
  by_contra h
  have h1 : fderiv ℝ ψ z = 0 := by
    by_contra h2
    exact h (support_fderiv_subset ℝ h2)
  exact hz (by simp [rotGrad, h1])
end rotGrad
end
end E99Hoop
end

section -- E99Hoop.SecOne.Room
namespace E99Hoop.SecOne
theorem mem_add_int_mul {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (k : ℤ) (θ : ℝ) :
    θ ∈ Z ↔ θ + k * (2 * Real.pi) ∈ Z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [ih, hZper]
    have e : θ + ((n : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e]
  | pred n ih =>
    rw [ih, hZper (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))]
    have e : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e]
theorem room_pos {N : ℕ} {α a b : Fin N → ℝ} {H : ℝ → ℝ} {Z : Set ℝ} {S : ℝ → Finset (Fin N)}
    (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z)
    (hlo : ∀ j, α j - Real.pi / 6 ≤ a j) (hhi : ∀ j, b j ≤ α j + Real.pi / 6) (hends : ∀ j, a j ∈ Z ∧ b j ∈ Z)
    (hS : ∀ θ ∉ Z, ∀ j, j ∈ S θ ↔ ∃ k : ℤ, a j ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b j)
    (hne : ∀ θ ∉ Z, (S θ).Nonempty) (hH : ∀ θ ∉ Z, H θ = ∑ j ∈ S θ, Real.cos (θ - α j)) {θ : ℝ} (hθ : θ ∉ Z) :
    0 < H θ - Real.sqrt 3 / 2 * (S θ).card := by
  have hterm : ∀ j ∈ S θ, Real.sqrt 3 / 2 < Real.cos (θ - α j) := by
    intro j hj
    obtain ⟨k, hk1, hk2⟩ := (hS θ hθ j).1 hj
    have hk : θ + k * (2 * Real.pi) ∉ Z := fun hz => hθ ((mem_add_int_mul hZper k θ).2 hz)
    have h1 : a j < θ + k * (2 * Real.pi) := lt_of_le_of_ne hk1 fun he => hk (he ▸ (hends j).1)
    have h2 : θ + k * (2 * Real.pi) < b j := lt_of_le_of_ne hk2 fun he => hk (he ▸ (hends j).2)
    have h3 : |θ + k * (2 * Real.pi) - α j| < Real.pi / 6 := by
      rw [abs_lt]
      constructor <;> linarith [hlo j, hhi j]
    have h4 : Real.cos (θ - α j) = Real.cos |θ + k * (2 * Real.pi) - α j| := by
      rw [Real.cos_abs, show θ + k * (2 * Real.pi) - α j = θ - α j + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
    rw [h4, ← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
  have h5 := Finset.sum_lt_sum_of_nonempty (hne θ hθ) hterm
  rw [Finset.sum_const, nsmul_eq_mul, ← hH θ hθ] at h5
  linarith
end E99Hoop.SecOne
end

section -- E99Hoop.Wall.CheckerSoundInt
namespace E99Hoop.WallChk
theorem lin_end {a b ρ x c : ℝ} (h0 : a ≤ ρ) (h1 : ρ ≤ b) (A : a * x ≤ c) (B : b * x ≤ c) : ρ * x ≤ c := by
  rcases le_total 0 x with hx | hx
  · exact (mul_le_mul_of_nonneg_right h1 hx).trans B
  · exact (mul_le_mul_of_nonpos_right h0 hx).trans A
theorem ds_sq (a b : ℕ) : ((ds a b : ℕ) : ℤ) ^ 2 = ((a : ℤ) - b) ^ 2 := by
  have h : ds a b = (a - b) + (b - a) := rfl
  rcases le_total a b with hab | hab
  · rw [h, Nat.sub_eq_zero_of_le hab, zero_add, Nat.cast_sub hab]
    ring
  · rw [h, Nat.sub_eq_zero_of_le hab, add_zero, Nat.cast_sub hab]
theorem far_sound {q x y u v : ℕ} (h : far q x y u v = true) : (q : ℤ) ≤ ((x : ℤ) - u) ^ 2 + 3 * ((y : ℤ) - v) ^ 2 := by
  have h1 : q ≤ ds x u ^ 2 + 3 * ds y v ^ 2 := Nat.le_of_ble_eq_true h
  have h2 : (q : ℤ) ≤ (ds x u : ℤ) ^ 2 + 3 * (ds y v : ℤ) ^ 2 := by exact_mod_cast h1
  rwa [ds_sq, ds_sq] at h2
theorem sepL_sound {q : ℕ} : ∀ {P : List ℕ}, sepL q P = true →
    P.Pairwise fun p u => (q : ℤ) ≤ ((px p : ℤ) - px u) ^ 2 + 3 * ((py p : ℤ) - py u) ^ 2
  | [], _ => List.Pairwise.nil
  | p :: t, h => by
    have h := Bool.and_eq_true_iff.1 h
    exact List.Pairwise.cons (fun u hu => far_sound (List.all_eq_true.1 h.1 u hu)) (sepL_sound h.2)
theorem up_iff {K R r0 r1 d0 d1 s j : ℕ} (h : up K R r0 r1 d0 d1 s j = true) :
    d0 ≤ (r0 * s + R * j) * K ∧ d1 ≤ (r1 * s + R * j) * K := by
  have h := Bool.and_eq_true_iff.1 h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
theorem dn_iff {K R r0 r1 d0 d1 s j : ℕ} (h : dn K R r0 r1 d0 d1 s j = true) :
    (r0 * s + R * j) * K ≤ d0 ∧ (r1 * s + R * j) * K ≤ d1 := by
  have h := Bool.and_eq_true_iff.1 h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
theorem lev_eq (K R r d a b : ℕ) : lev K R r d a b = R * d + (a * r + b * R) * K := rfl
theorem near_site {K x y : ℕ} (hK : 0 < K) (hx : K ≤ x) (hy : K ≤ y) {s j : ℤ} (hp : (s + j) % 2 = 0)
    (h : ((x : ℤ) - s * K) ^ 2 + 3 * ((y : ℤ) - j * K) ^ 2 < 4 * (K : ℤ) ^ 2) :
    ∃ S J : ℕ, (S : ℤ) = s ∧ (J : ℤ) = j ∧ (J = y / K - 1 ∨ J = y / K ∨ J = y / K + 1 ∨ J = y / K + 2) ∧
      (S = beside (x / K) J ∨ S = beside (x / K) J + 2) := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have ax : |(x : ℤ) - s * K| < 2 * K := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((y : ℤ) - j * K)]) (by positivity)
  have ay : |(y : ℤ) - j * K| < 2 * K := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x : ℤ) - s * K)]) (by positivity)
  obtain ⟨ax1, ax2⟩ := abs_lt.1 ax
  obtain ⟨ay1, ay2⟩ := abs_lt.1 ay
  have key : ∀ (z : ℕ) (t : ℤ), K ≤ z → -(2 * (K : ℤ)) < z - t * K → (z : ℤ) - t * K < 2 * K →
      1 ≤ z / K ∧ ((z / K : ℕ) : ℤ) - 2 < t ∧ t < ((z / K : ℕ) : ℤ) + 3 := by
    intro z t hz h1 h2
    have e1 : ((z / K : ℕ) : ℤ) * K ≤ z := by exact_mod_cast Nat.div_mul_le_self z K
    have e2 : (z : ℤ) < (((z / K : ℕ) : ℤ) + 1) * K := by exact_mod_cast (Nat.div_lt_iff_lt_mul hK).1 (Nat.lt_succ_self (z / K))
    refine ⟨(Nat.one_le_div_iff hK).2 hz, ?_, ?_⟩
    · exact lt_of_mul_lt_mul_right (by linarith : (((z / K : ℕ) : ℤ) - 2) * K < t * K) hK'.le
    · exact lt_of_mul_lt_mul_right (by linarith : t * K < (((z / K : ℕ) : ℤ) + 3) * K) hK'.le
  obtain ⟨a1, a2, a3⟩ := key x s hx ax1 ax2
  obtain ⟨b1, b2, b3⟩ := key y j hy ay1 ay2
  refine ⟨s.toNat, j.toNat, by omega, by omega, by omega, ?_⟩
  have hb : beside (x / K) j.toNat = x / K - (x / K + j.toNat) % 2 := rfl
  rw [hb]
  omega
theorem site_sound {K R r0 r1 hi x y S J : ℕ} {Z : List (ℕ × ℕ × ℕ)} {ρ : ℝ} (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1)
    (h : site K (4 * (K * K)) R r0 r1 (lev K R r0 hi 32 8) (lev K R r1 hi 32 8) Z x y S J = true) :
    4 * (K : ℤ) ^ 2 ≤ ((x : ℤ) - S * K) ^ 2 + 3 * ((y : ℤ) - J * K) ^ 2 ∨ inZ Z S J = true ∨
      (R : ℝ) * hi ≤ (ρ * ((S : ℝ) - 32) + R * ((J : ℝ) - 8)) * K := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · left
    have h := far_sound h
    have e1 : ((Nat.mul S K : ℕ) : ℤ) = S * K := Nat.cast_mul S K
    have e2 : ((Nat.mul J K : ℕ) : ℤ) = J * K := Nat.cast_mul J K
    rw [e1, e2] at h
    push_cast at h
    linarith
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Or.inr (Or.inl h)
  · right; right
    obtain ⟨A, B⟩ := up_iff h
    rw [lev_eq] at A B
    have A' : (R : ℝ) * hi + (32 * r0 + 8 * R) * K ≤ (r0 * S + R * J) * K := by exact_mod_cast A
    have B' : (R : ℝ) * hi + (32 * r1 + 8 * R) * K ≤ (r1 * S + R * J) * K := by exact_mod_cast B
    have := lin_end (x := (32 - (S : ℝ)) * K) (c := R * ((J : ℝ) - 8) * K - R * hi) h0 h1 (by linarith) (by linarith)
    linarith
structure PtGood (K R : ℕ) (ρ : ℝ) (w : Win) (p : ℕ) : Prop where
  low : ρ * ((px p : ℝ) - 32 * K) + R * ((py p : ℝ) - 8 * K) ≤ R * w.lo
  xf : w.xf ≤ px p
  xl : px p ≤ w.xl
  high : ∀ a b : ℤ, (a + b) % 2 = 0 →
    ((px p : ℤ) - 32 * K - a * K) ^ 2 + 3 * ((py p : ℤ) - 8 * K - b * K) ^ 2 < 4 * (K : ℤ) ^ 2 →
    (∃ S J : ℕ, (S : ℤ) = a + 32 ∧ (J : ℤ) = b + 8 ∧ inZ w.Z S J = true) ∨ (R : ℝ) * w.hi ≤ (ρ * a + R * b) * K
theorem ptOK_sound {K R r0 r1 p : ℕ} {w : Win} {ρ : ℝ} (hK : 0 < K) (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1)
    (h : ptOK K (4 * (K * K)) R r0 r1 (lev K R r0 w.lo 32 8) (lev K R r1 w.lo 32 8) (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8)
      w.xf w.xl w.Z (px p) (py p) = true) : PtGood K R ρ w p := by
  unfold ptOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨A, B, C, D, E, F, G1, G2, G3, G4⟩ := h
  have A : r0 * px p + R * py p ≤ lev K R r0 w.lo 32 8 := Nat.le_of_ble_eq_true A
  have B : r1 * px p + R * py p ≤ lev K R r1 w.lo 32 8 := Nat.le_of_ble_eq_true B
  have E : K ≤ px p := Nat.le_of_ble_eq_true E
  have F : K ≤ py p := Nat.le_of_ble_eq_true F
  refine ⟨?_, Nat.le_of_ble_eq_true C, Nat.le_of_ble_eq_true D, ?_⟩
  · rw [lev_eq] at A B
    have A' : (r0 : ℝ) * px p + R * py p ≤ R * w.lo + (32 * r0 + 8 * R) * K := by exact_mod_cast A
    have B' : (r1 : ℝ) * px p + R * py p ≤ R * w.lo + (32 * r1 + 8 * R) * K := by exact_mod_cast B
    have := lin_end (x := (px p : ℝ) - 32 * K) (c := R * w.lo - R * ((py p : ℝ) - 8 * K)) h0 h1 (by linarith) (by linarith)
    linarith
  · intro a b hab hd
    have hd' : ((px p : ℤ) - (a + 32) * K) ^ 2 + 3 * ((py p : ℤ) - (b + 8) * K) ^ 2 < 4 * (K : ℤ) ^ 2 := by
      have e1 : (px p : ℤ) - (a + 32) * K = (px p : ℤ) - 32 * K - a * K := by ring
      have e2 : (py p : ℤ) - (b + 8) * K = (py p : ℤ) - 8 * K - b * K := by ring
      rwa [e1, e2]
    obtain ⟨S, J, hS, hJ, hj, hs⟩ := near_site hK E F (by omega) hd'
    have row : rowPt K (4 * (K * K)) R r0 r1 (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8) w.Z (px p) (py p) J = true := by
      rcases hj with rfl | rfl | rfl | rfl
      · exact G1
      · exact G2
      · exact G3
      · exact G4
    rw [← hS, ← hJ] at hd'
    have sit : site K (4 * (K * K)) R r0 r1 (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8) w.Z (px p) (py p) S J = true := by
      rcases Bool.or_eq_true_iff.1 row with r | r
      · exfalso
        have r1 : 4 * (K * K) ≤ 3 * ds (py p) (J * K) ^ 2 := Nat.le_of_ble_eq_true r
        have r2 : 4 * ((K : ℤ) * K) ≤ 3 * (ds (py p) (J * K) : ℤ) ^ 2 := by exact_mod_cast r1
        rw [ds_sq] at r2
        push_cast at r2
        nlinarith [sq_nonneg ((px p : ℤ) - S * K)]
      · have r := Bool.and_eq_true_iff.1 r
        rcases hs with rfl | rfl
        · exact r.1
        · exact r.2
    rcases site_sound h0 h1 sit with g | g | g
    · exact absurd hd' (not_lt.2 g)
    · exact Or.inl ⟨S, J, hS, hJ, g⟩
    · right
      have e1 : (S : ℝ) - 32 = a := by
        have : (S : ℝ) = a + 32 := by exact_mod_cast hS
        linarith
      have e2 : (J : ℝ) - 8 = b := by
        have : (J : ℝ) = b + 8 := by exact_mod_cast hJ
        linarith
      rwa [e1, e2] at g
structure WinGood (K R : ℕ) (ρ : ℝ) (w : Win) : Prop where
  lo_le : w.lo ≤ w.hi
  cnt_le : cnt w.Z ≤ w.P.length
  sep : w.P.Pairwise fun p u => 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u) ^ 2 + 3 * ((py p : ℤ) - py u) ^ 2
  pt : ∀ p ∈ w.P, PtGood K R ρ w p
theorem winOK_sound {K R r0 r1 : ℕ} {w : Win} {ρ : ℝ} (hK : 0 < K) (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (h : winOK K R r0 r1 w = true) :
    WinGood K R ρ w := by
  unfold winOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨A, B, C, D⟩ := h
  refine ⟨Nat.le_of_ble_eq_true A, Nat.le_of_ble_eq_true B, ?_, fun p hp => ptOK_sound hK h0 h1 (List.all_eq_true.1 D p hp)⟩
  refine (sepL_sound C).imp fun {p u} hpu => ?_
  have e : ((Nat.mul 4 (Nat.mul K K) : ℕ) : ℤ) = 4 * (K : ℤ) ^ 2 := by
    change ((4 * (K * K) : ℕ) : ℤ) = _
    push_cast
    ring
  rwa [e] at hpu
def Good (K R : ℕ) (ρ : ℝ) (v w : Win) (a b : ℤ) : Prop :=
  (R : ℝ) * v.hi - (ρ * a + R * b) * K ≤ R * w.lo ∨ (R : ℝ) * w.hi ≤ R * v.lo - (ρ * a + R * b) * K ∨
    ∀ p ∈ v.P, ∀ u ∈ w.P, 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u - a * K) ^ 2 + 3 * ((py p : ℤ) - py u - b * K) ^ 2
theorem Good.symm {K R : ℕ} {ρ : ℝ} {v w : Win} {a b : ℤ} (h : Good K R ρ v w a b) : Good K R ρ w v (-a) (-b) := by
  rcases h with h | h | h
  · right; left
    push_cast
    linarith
  · left
    push_cast
    linarith
  · right; right
    intro p hp u hu
    have := h u hu p hp
    nlinarith
theorem pairAll_sound {K : ℕ} {P Q : List ℕ} {s j : ℕ} (h : pairAll K (4 * (K * K)) P Q s j = true) :
    ∀ p ∈ P, ∀ u ∈ Q, 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u - ((s : ℤ) - 64) * K) ^ 2 + 3 * ((py p : ℤ) - py u - ((j : ℤ) - 32) * K) ^ 2 := by
  intro p hp u hu
  have h : far (4 * (K * K)) (px p + 64 * K) (py p + 32 * K) (px u + s * K) (py u + j * K) = true :=
    List.all_eq_true.1 (List.all_eq_true.1 h p hp) u hu
  have h := far_sound h
  push_cast at h
  linarith
section W2
variable {K R r0 r1 : ℕ} {ρ : ℝ} {v w : Win}
theorem alt_up (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) {s j : ℕ}
    (h : up K R r0 r1 (lev K R r0 v.hi 64 32 - R * w.lo) (lev K R r1 v.hi 64 32 - R * w.lo) s j = true) {i : ℤ} (hi : (j : ℤ) ≤ i) :
    Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  left
  obtain ⟨A, B⟩ := up_iff h
  rw [Nat.sub_le_iff_le_add, lev_eq] at A B
  have A' : (R : ℝ) * v.hi + (64 * r0 + 32 * R) * K ≤ (r0 * s + R * j) * K + R * w.lo := by exact_mod_cast A
  have B' : (R : ℝ) * v.hi + (64 * r1 + 32 * R) * K ≤ (r1 * s + R * j) * K + R * w.lo := by exact_mod_cast B
  have := lin_end (x := (64 - (s : ℝ)) * K) (c := R * w.lo - R * v.hi + R * ((j : ℝ) - 32) * K) h0 h1 (by linarith) (by linarith)
  have hi' : (j : ℝ) ≤ i := by exact_mod_cast hi
  have hm : (R : ℝ) * j * K ≤ R * i * K := by gcongr
  push_cast
  linarith
theorem alt_dn (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (c0 : R * w.hi ≤ lev K R r0 v.lo 64 32) (c1 : R * w.hi ≤ lev K R r1 v.lo 64 32) {s j : ℕ}
    (h : dn K R r0 r1 (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) s j = true) {i : ℤ} (hi : i ≤ (j : ℤ)) :
    Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  right; left
  obtain ⟨A, B⟩ := dn_iff h
  rw [Nat.le_sub_iff_add_le c0, lev_eq] at A
  rw [Nat.le_sub_iff_add_le c1, lev_eq] at B
  have A' : ((r0 : ℝ) * s + R * j) * K + R * w.hi ≤ R * v.lo + (64 * r0 + 32 * R) * K := by exact_mod_cast A
  have B' : ((r1 : ℝ) * s + R * j) * K + R * w.hi ≤ R * v.lo + (64 * r1 + 32 * R) * K := by exact_mod_cast B
  have := lin_end (x := ((s : ℝ) - 64) * K) (c := R * v.lo - R * w.hi - R * ((j : ℝ) - 32) * K) h0 h1 (by linarith) (by linarith)
  have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
  have hm : (R : ℝ) * i * K ≤ R * j * K := by gcongr
  push_cast
  linarith
theorem scan_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (c0 : R * w.hi ≤ lev K R r0 v.lo 64 32) (c1 : R * w.hi ≤ lev K R r1 v.lo 64 32) {s : ℕ} :
    ∀ (f j : ℕ), scan K (4 * (K * K)) R r0 r1 (lev K R r0 v.hi 64 32 - R * w.lo) (lev K R r1 v.hi 64 32 - R * w.lo)
        (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) v.P w.P s f j = true →
      ∀ i : ℤ, (j : ℤ) ≤ i → ((s : ℤ) + i) % 2 = 0 → Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  intro f
  induction f with
  | zero => intro j h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro j h i hi hp
    unfold scan at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact alt_up h0 h1 h hi
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
    rcases hi.eq_or_lt with rfl | hlt
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · exfalso
        have h : (s + j) % 2 = 1 := Nat.eq_of_beq_eq_true h
        omega
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact alt_dn h0 h1 c0 c1 h le_rfl
      · exact Or.inr (Or.inr (pairAll_sound h))
    · exact ih (j + 1) h' i (by push_cast; omega) hp
theorem col_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (c0 : R * w.hi ≤ lev K R r0 v.lo 64 32) (c1 : R * w.hi ≤ lev K R r1 v.lo 64 32) {s : ℕ}
    (h : col K (4 * (K * K)) R r0 r1 (lev K R r0 v.hi 64 32 - R * w.lo) (lev K R r1 v.hi 64 32 - R * w.lo)
        (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) v.P w.P s = true)
    (i : ℤ) (hp : ((s : ℤ) + i) % 2 = 0) : Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  unfold col at h
  obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
  rcases le_or_gt i (lowJ K R r0 r1 (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) s : ℤ) with hi | hi
  · exact alt_dn h0 h1 c0 c1 h hi
  · exact scan_sound h0 h1 c0 c1 _ _ h' i (by simp only [Nat.add_eq]; push_cast; omega) hp
theorem below_sound {f : ℕ → Bool} : ∀ {n : ℕ}, below f n = true → ∀ t < n, f t = true
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | n + 1, h, t, ht => by
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with g | rfl
    · exact below_sound h' t g
    · exact h
theorem right_far (hv : ∀ p ∈ v.P, px p ≤ v.xl) (hw : ∀ p ∈ w.P, w.xf ≤ px p) {e : ℕ} (he : v.xl + 66 * K ≤ e * K + w.xf) {s : ℤ} (hs : (e : ℤ) ≤ s)
    (i : ℤ) : Good K R ρ v w (s - 64) (i - 32) := by
  right; right
  intro p hp u hu
  have a1 : (px p : ℤ) ≤ v.xl := by exact_mod_cast hv p hp
  have a2 : (w.xf : ℤ) ≤ px u := by exact_mod_cast hw u hu
  have a3 : (v.xl : ℤ) + 66 * K ≤ e * K + w.xf := by exact_mod_cast he
  have a4 : (e : ℤ) * K ≤ s * K := by gcongr
  have a5 : 2 * (K : ℤ) ≤ -((px p : ℤ) - px u - (s - 64) * K) := by linarith
  have a6 : (0 : ℤ) ≤ K := by positivity
  nlinarith [sq_nonneg ((py p : ℤ) - py u - (i - 32) * K)]
theorem left_far (hv : ∀ p ∈ v.P, v.xf ≤ px p) (hw : ∀ p ∈ w.P, px p ≤ w.xl) {e : ℕ} (he : e * K + w.xl ≤ v.xf + 62 * K) {s : ℤ} (hs : s ≤ (e : ℤ))
    (i : ℤ) : Good K R ρ v w (s - 64) (i - 32) := by
  right; right
  intro p hp u hu
  have a1 : (v.xf : ℤ) ≤ px p := by exact_mod_cast hv p hp
  have a2 : (px u : ℤ) ≤ w.xl := by exact_mod_cast hw u hu
  have a3 : (e : ℤ) * K + w.xl ≤ v.xf + 62 * K := by exact_mod_cast he
  have a4 : s * K ≤ (e : ℤ) * K := by gcongr
  have a5 : 2 * (K : ℤ) ≤ (px p : ℤ) - px u - (s - 64) * K := by linarith
  have a6 : (0 : ℤ) ≤ K := by positivity
  nlinarith [sq_nonneg ((py p : ℤ) - py u - (i - 32) * K)]
theorem twoOK_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (hv : WinGood K R ρ v) (hw : WinGood K R ρ w) (h : twoOK K R r0 r1 v w = true)
    (a b : ℤ) (hp : (a + b) % 2 = 0) : Good K R ρ v w a b := by
  unfold twoOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨c0, c1, e1, e2, h⟩ := h
  have c0 := Nat.le_of_ble_eq_true c0
  have c1 := Nat.le_of_ble_eq_true c1
  have e1 := Nat.le_of_ble_eq_true e1
  have e2 := Nat.le_of_ble_eq_true e2
  have key : ∀ s i : ℤ, (s + i) % 2 = 0 → Good K R ρ v w (s - 64) (i - 32) := by
    intro s i hs
    rcases le_or_gt s (leftEnd K v w : ℤ) with g | g
    · exact left_far (fun p hp => (hv.pt p hp).xf) (fun p hp => (hw.pt p hp).xl) e2 g i
    rcases le_or_gt (rightEnd K v w : ℤ) s with g' | g'
    · exact right_far (fun p hp => (hv.pt p hp).xl) (fun p hp => (hw.pt p hp).xf) e1 g' i
    have c := below_sound h (s.toNat - leftEnd K v w) (by simp only [Nat.sub_eq]; omega)
    have es : Nat.add (leftEnd K v w) (s.toNat - leftEnd K v w) = s.toNat := by simp only [Nat.add_eq]; omega
    simp only [es] at c
    have := col_sound h0 h1 c0 c1 c i (by omega)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  have := key (a + 64) (b + 32) (by omega)
  simpa using this
theorem selfOK_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (hw : WinGood K R ρ w) (h : selfOK K R r0 r1 w = true)
    (a b : ℤ) (hp : (a + b) % 2 = 0) (hab : a ≠ 0 ∨ b ≠ 0) : Good K R ρ w w a b := by
  unfold selfOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨c0, c1, e1, h2, h⟩ := h
  have c0 := Nat.le_of_ble_eq_true c0
  have c1 := Nat.le_of_ble_eq_true c1
  have e1 := Nat.le_of_ble_eq_true e1
  have key : ∀ a b : ℤ, (a + b) % 2 = 0 → (0 < a ∨ a = 0 ∧ 0 < b) → Good K R ρ w w a b := by
    intro a b hp hab
    rcases hab with ha | ⟨rfl, hb⟩
    · rcases le_or_gt (rightEnd K w w : ℤ) (a + 64) with g' | g'
      · simpa using right_far (R := R) (ρ := ρ) (fun p hp => (hw.pt p hp).xl) (fun p hp => (hw.pt p hp).xf) e1 g' (b + 32)
      have c := below_sound h ((a + 64).toNat - 65) (by simp only [Nat.sub_eq]; omega)
      have es : Nat.add 65 ((a + 64).toNat - 65) = (a + 64).toNat := by simp only [Nat.add_eq]; omega
      simp only [es] at c
      have := col_sound h0 h1 c0 c1 c (b + 32) (by omega)
      rw [Int.toNat_of_nonneg (by omega)] at this
      simpa using this
    · have := scan_sound h0 h1 c0 c1 _ _ h2 (b + 32) (by push_cast; omega) (by push_cast; omega)
      simpa using this
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have := (key (-a) (-b) (by omega) (Or.inl (by omega))).symm
    simpa using this
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have := (key 0 (-b) (by omega) (Or.inr ⟨rfl, by omega⟩)).symm
      simpa using this
    · simp at hab
    · exact key 0 b hp (Or.inr ⟨rfl, hb⟩)
  · exact key a b hp (Or.inl ha)
end W2
theorem winsOK_sound {K R r0 r1 : ℕ} {ρ : ℝ} (hK : 0 < K) (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) : ∀ {W : List Win}, winsOK K R r0 r1 W = true →
    (∀ w ∈ W, WinGood K R ρ w ∧ ∀ a b : ℤ, (a + b) % 2 = 0 → (a ≠ 0 ∨ b ≠ 0) → Good K R ρ w w a b) ∧
      W.Pairwise fun v w => ∀ a b : ℤ, (a + b) % 2 = 0 → Good K R ρ v w a b
  | [], _ => ⟨by simp, List.Pairwise.nil⟩
  | w :: t, h => by
    unfold winsOK at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨A, B, C, D⟩ := h
    obtain ⟨i1, i2⟩ := winsOK_sound hK h0 h1 D
    have hw := winOK_sound hK h0 h1 A
    refine ⟨?_, List.Pairwise.cons (fun u hu => twoOK_sound h0 h1 hw (i1 u hu).1 (List.all_eq_true.1 C u hu)) i2⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨hw, selfOK_sound h0 h1 hw B⟩
    · exact i1 u hu
theorem checkAll_mem {K R : ℕ} : ∀ {L : List Cell}, checkAll K R L = true → ∀ c ∈ L, checkCell K R c = true
  | [], _, c, hc => absurd hc List.not_mem_nil
  | d :: t, h, c, hc => by
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h
    · exact checkAll_mem h' c hc
end E99Hoop.WallChk
end

section -- E99Hoop.Wall.ListData01
namespace E99Hoop.WallChk
set_option maxRecDepth 100000 in
def listData01_0 : List Cell := [
  ⟨74, 99, 1344, [
   ⟨12459, 12507, 417631, 628144, [(7, 27, 37), (8, 26, 38)], [109479604555, 113789759782, 118095491353, 121046157720, 125363685813, 129636616600, 132656017606, 136928948392, 141246476429, 144104343558, 148448872518, 152694802439, 156073077364, 160371697969, 164664322364]⟩,
   ⟨31367, 31415, 429286, 612915, [(7, 29, 35), (8, 28, 36), (9, 27, 37)], [112534911765, 116830386964, 121125600019, 121164692195, 125460167395, 127432247525, 129794210482, 131854633352, 136022706405, 136268368412, 140445092232, 143003908107, 144613165285, 147180894071, 151593318112, 152104987920, 156032446162, 160672150483]⟩,
   ⟨30476, 30524, 431290, 615329, [(7, 29, 35), (8, 28, 36), (9, 27, 37)], [113060247398, 117355460453, 121650706278, 121650935652, 125946181477, 128412666319, 130280224564, 132707912144, 137003125199, 137104083535, 141298371024, 144095999306, 145593584079, 148290548939, 152685933644, 152714212135, 156880745420, 161304965930]⟩,
   ⟨32455, 32503, 393563, 651181, [(7, 27, 37), (8, 26, 38), (9, 25, 39)], [103170342795, 107465817995, 111761293194, 111800123226, 116095598425, 116785005463, 120429641512, 121266898006, 125523051556, 125601203237, 129857356787, 131380182035, 134352323832, 135925217350, 139973261687, 140691503815, 144986487497, 147079416157, 150736370062, 151374399838, 155669875037, 157124018247, 161853898234, 162155330007, 165851577487, 170703354253]⟩,
   ⟨12970, 13018, 416889, 626239, [(7, 27, 37), (8, 26, 38)], [109285094170, 113580307225, 117875553050, 120704846286, 125000092111, 129295305166, 132149555912, 136444506823, 140783792784, 143280424453, 147685508751, 151870883333, 155231333428, 159844524435, 164164936843]⟩,
   ⟨28365, 28413, 435386, 609773, [(8, 34, 34), (9, 27, 37)], [114133986715, 121597217025, 128968978173, 136364312918, 144297584079, 145948281458, 152096097959, 159848490631]⟩,
   ⟨30921, 30969, 430275, 613636, [(7, 29, 35), (8, 28, 36), (9, 27, 37)], [112794171734, 117117172004, 121412417829, 121412647203, 125707893028, 127983274375, 130041936115, 132278520200, 136573733255, 136683080210, 140868979080, 143356491931, 145164192135, 147542390801, 152286950836, 152450232493, 156116595588, 160861155622]⟩,
   ⟨31878, 31926, 395149, 652316, [(7, 27, 37), (8, 26, 38), (9, 25, 39)], [103586102600, 107881577799, 112177052998, 112215883030, 116511358229, 118064269172, 120845663461, 122455984059, 126728652702, 126790027146, 131062957933, 132766923936, 135453329383, 137039854723, 141357382759, 141430226173, 145747754209, 147512215755, 151630018941, 151829743792, 156136753342, 157932207284, 162392046437, 162410429381, 166659242890, 171000888195]⟩,
   ⟨11502, 11550, 419035, 627613, [(7, 27, 27), (7, 31, 31), (7, 35, 35), (8, 26, 38)], [109847653772, 115918621272, 118437850329, 125946956017, 133099276900, 133533936538, 141170706882, 148986800268, 150278883935, 156672591708, 164525123465]⟩,
   ⟨13548, 13596, 382938, 663118, [(7, 25, 37), (8, 24, 40)], [100385043904, 104704374157, 108999619982, 111636498919, 115931744744, 120226957799, 122890106175, 127185319230, 131519362317, 133143838721, 137585098935, 141734297601, 144151556393, 150324756482, 151545317678, 158864627104, 158962691728, 166387648843, 173832548488]⟩]⟩,
  ⟨99, 149, 1098, [
   ⟨12529, 12593, 417437, 626715, [(6, 32, 32), (7, 27, 37), (8, 26, 38)], [109428748743, 113743884694, 118053810565, 120971970982, 125298936271, 129562429862, 132576063765, 136839557356, 137566719225, 141166260421, 143974057922, 148340082716, 152564516802, 155713678883, 160288598043, 164289718663]⟩,
   ⟨15011, 15076, 379720, 665137, [(6, 26, 38), (7, 25, 39), (8, 24, 40)], [99541466054, 103836941253, 108132154308, 108184091523, 112479566722, 114325031052, 116826716993, 118726183109, 123015104694, 123188414869, 127316641989, 129590246111, 131605563575, 133719259664, 138008181249, 138178607419, 142937028240, 144203155146, 146768804288, 151151030849, 151506254873, 156237445577, 158336387519, 159974812387, 164718849518, 165512589921, 169807835746, 174361818557]⟩,
   ⟨32306, 32370, 393805, 648039, [(7, 27, 37), (8, 26, 38), (9, 25, 39)], [103233781559, 107529256759, 111824731958, 111876669173, 116172144372, 117050819726, 120519556787, 121527469355, 125822944554, 126093510263, 130117928236, 131713367645, 134413403435, 135737785617, 140032998673, 140303826448, 144359701737, 146230069730, 150203955587, 150556772795, 154880559582, 156376121378, 161231306014, 161717286559, 165028707026, 169879697362]⟩,
   ⟨30584, 30649, 430879, 615030, [(7, 29, 35), (8, 28, 36), (9, 27, 37)], [112952506419, 117283108848, 121578354673, 121578584047, 125873829872, 128284477886, 130220980143, 132579723711, 136874936766, 137011546731, 141170182591, 144013948235, 145465395646, 148172584096, 152603358195, 152635830897, 156763566920, 161226584691]⟩,
   ⟨13389, 13454, 383097, 662003, [(7, 25, 37), (8, 24, 40)], [100426724713, 104753394981, 109048640806, 111719860711, 116015106536, 120310319591, 123016197307, 127311410362, 131658560633, 133544919520, 138008199857, 142135378400, 144470324072, 150725837281, 151688973141, 158954566340, 159415654672, 166027200721, 173540256948]⟩]⟩,
  ⟨149, 198, 1372, [
   ⟨31118, 31216, 429524, 613083, [(7, 29, 35), (8, 28, 36), (9, 27, 37)], [112597301933, 116893039276, 121188514475, 121267452488, 125562927688, 127557290258, 129936292324, 131989375293, 136284588348, 136511375956, 140579834173, 143199992006, 144875047228, 147268712367, 152118392006, 152269876953, 155835839003, 160716189447]⟩,
   ⟨32141, 32239, 393895, 649942, [(7, 27, 37), (8, 26, 38), (9, 25, 39)], [103257374488, 107552849687, 111848324887, 111926214324, 116221689523, 117137065177, 120595054159, 121704941007, 125956900247, 126078305643, 130330527027, 131630792144, 134893651606, 135882751384, 140221250914, 140446138106, 144784637636, 146415405524, 150627317453, 150753642910, 155085294027, 156642197365, 161559247898, 161834203013, 165491653220, 170378557228]⟩,
   ⟨11255, 11353, 419140, 626630, [(7, 29, 29), (8, 26, 38)], [109875178805, 117359118572, 124507507276, 124887116935, 132462545325, 140082293709, 147439093153, 156029291204, 164267434923]⟩,
   ⟨12489, 12587, 417443, 627156, [(6, 32, 32), (7, 27, 37), (8, 26, 38)], [109430321603, 113725796802, 118041489833, 120942348715, 125282421221, 129532807595, 132571345153, 136821993671, 137392392780, 141161803919, 143966193598, 148360267835, 152556652478, 155825351910, 160283617290, 164405324007]⟩,
   ⟨13645, 13743, 382348, 663089, [(7, 25, 37), (8, 24, 40)], [100230379258, 104565962409, 108876412566, 111398734302, 115733039632, 119989193182, 122643690999, 126899844549, 131234149780, 132922327313, 137257681119, 141555777758, 143846682701, 150146236637, 151210560057, 158822706327, 158870392436, 166377425224, 173824946309]⟩]⟩,
  ⟨198, 248, 1566, [
   ⟨31976, 32106, 393998, 650907, [(7, 27, 37), (8, 26, 38), (9, 25, 39)], [103284375284, 107579850483, 111875325682, 111978905198, 116274380397, 117230388520, 120673172968, 121864062543, 126102390278, 126262855114, 130501444993, 131943005499, 135109920547, 136181595379, 140533202091, 140790333076, 145141939789, 146782144926, 150714611664, 151133751639, 155469859210, 157218913676, 161990736654, 162047326484, 166109788723, 170631526666]⟩,
   ⟨11640, 11771, 418457, 626819, [(7, 27, 27), (7, 31, 31), (8, 26, 38)], [109696134946, 115964231831, 117112441302, 125702637886, 133097441868, 133212548385, 140732402022, 148556097549, 156395505324, 164316980335]⟩,
   ⟨14219, 14350, 414002, 631836, [(7, 29, 37), (8, 26, 38)], [108528285986, 115099437447, 121983612376, 124554428417, 128345047641, 133144887298, 134287079355, 138704975961, 143241918235, 145366829487, 150099856025, 154237520341, 157046945297, 161336652658, 165632160627]⟩,
   ⟨26653, 26783, 403793, 642477, [(8, 28, 28), (8, 36, 36), (9, 25, 39)], [105852070401, 113492510776, 119926822026, 121186969878, 128974997990, 136813111334, 144596682975, 152441874171, 154540837452, 160056886467, 168421646685]⟩,
   ⟨12930, 13061, 416414, 625982, [(7, 27, 37), (8, 26, 38)], [109160576052, 113515033518, 117810279343, 120596842969, 124892088794, 129187301849, 132041028308, 136336241363, 140744733250, 143126545807, 147700451043, 151717004687, 155230022272, 159747268576, 164097564960]⟩]⟩,
  ⟨248, 297, 1483, [
   ⟨31843, 31975, 393998, 651098, [(7, 27, 37), (8, 26, 38), (9, 25, 39)], [103284375284, 107698601551, 111994076750, 111996993100, 116292468299, 117592671809, 120717475236, 121904957016, 126183130689, 126329963953, 130608137626, 132055203018, 135264847743, 136333376691, 140750781462, 140990086808, 146961451383, 147066079740, 151256959352, 153501727472, 155552172407, 157692607084, 162091628900, 162091661866, 166308755911, 170681596260]⟩,
   ⟨12257, 12421, 384316, 660758, [(8, 24, 40)], [100746277539, 107903584707, 115142701454, 122165266173, 129273049214, 136219067649, 143259479898, 150661630425, 158153190915, 165512611812, 173213886627]⟩,
   ⟨30291, 30456, 430898, 615764, [(7, 29, 35), (8, 28, 36), (9, 27, 37)], [112957487146, 117252962345, 121644906352, 121677707138, 125950113636, 128402180558, 130352051931, 132723640816, 136992639438, 137246952134, 141314099629, 144238867894, 145640245716, 148306015389, 152742261608, 152829064432, 156923474936, 161418998826]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_0_ok : checkAll 16384 49152 listData01_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_1 : List Cell := [
  ⟨297, 396, 1570, [
   ⟨12490, 12687, 417041, 627291, [(7, 27, 37), (8, 26, 38)], [109324939967, 113619890878, 117955244683, 120769595846, 125153970742, 129360054726, 132449186109, 136655270092, 141038858331, 143762507593, 148253050939, 152352966473, 155848682206, 160153331262, 164440712777]⟩,
   ⟨26433, 26629, 370755, 673478, [(8, 26, 26), (8, 30, 30), (9, 23, 41)], [97191357152, 104791165036, 111622621772, 112473303423, 120239311335, 128080308248, 128802490956, 135853656226, 143837258732, 151660676451, 159695396786, 167669809364, 176548370974]⟩,
   ⟨15791, 15987, 476013, 570360, [(8, 30, 34)], [124784099026, 130193687912, 136569042694, 143268382907, 149516598134]⟩,
   ⟨30789, 30985, 429624, 613705, [(7, 29, 35), (8, 28, 36), (9, 27, 37)], [112623516288, 117035121078, 121330366903, 121330596277, 125625579959, 127829657954, 130076014830, 132124903779, 136420378978, 136835910483, 140715362659, 143721920387, 145010837858, 147601634706, 152301892565, 152354811833, 156181344740, 160879243204]⟩]⟩,
  ⟨396, 495, 1550, [
   ⟨13060, 13323, 415376, 626273, [(6, 32, 32), (7, 27, 37), (8, 26, 38)], [108888471153, 113313707364, 117608953189, 120259725799, 124554971624, 128850184679, 131638899638, 135934374837, 137428042898, 140452967056, 142389134065, 147271320988, 150979592945, 155279565908, 159580544454, 164173850475]⟩,
   ⟨15304, 15558, 443598, 601595, [(7, 31, 35), (8, 28, 36)], [116286701138, 121880839740, 127654837492, 130328164024, 136244509676, 137155430877, 142582614538, 146791582108, 149115517447, 153409157308, 157704665277]⟩,
   ⟨26376, 26638, 370435, 672737, [(8, 26, 26), (8, 30, 30), (9, 23, 41)], [97107471326, 104659568804, 111543979227, 112322570763, 120057121250, 127893137452, 128723848411, 135641843780, 143523210676, 151150019489, 159557247092, 167503872006, 176354120264]⟩]⟩,
  ⟨495, 594, 1642, [
   ⟨26631, 26959, 402894, 641424, [(8, 32, 32), (8, 36, 36), (9, 25, 39)], [105616403661, 113121315031, 120767801990, 128471943637, 136304027698, 137392425548, 144029403103, 152050492024, 154540837452, 160002884757, 168145607734]⟩,
   ⟨29732, 30061, 431732, 610271, [(8, 28, 36), (9, 27, 37)], [113176114825, 117472638589, 121767884414, 124321401312, 128616647137, 132911860192, 135642117225, 139937330280, 144529847005, 146007261212, 151161029596, 154597982235, 159979037637]⟩,
   ⟨15461, 15789, 476397, 568926, [(8, 30, 34)], [124884762182, 130493580876, 136326298767, 142545127827, 149140682989]⟩]⟩,
  ⟨594, 793, 1580, [
   ⟨14667, 15062, 444463, 630395, [(6, 30, 36), (7, 29, 37), (8, 28, 38)], [116513455375, 120980634624, 125276109823, 125384670070, 129680145269, 131432024176, 134283147740, 135930431682, 140225906881, 141054577762, 144520890563, 148094990011, 148816365762, 151702860120, 156341742694, 156663427355, 160288337425, 165254410208]⟩,
   ⟨26690, 27085, 402477, 641670, [(9, 25, 39)], [105507089921, 112948562196, 120563067723, 128214780340, 136023271555, 143685732122, 151731200293, 159692768115, 168210095486]⟩]⟩,
  ⟨793, 991, 1581, [
   ⟨12883, 13410, 380588, 658245, [(6, 26, 32), (7, 25, 39), (8, 24, 40)], [99769006675, 104164358557, 108528548166, 108740065174, 112754292973, 115482134985, 117391374116, 119496362784, 124072593865, 124251671209, 128367839691, 131389862855, 132663052746, 135506293480, 139801506535, 140067877256, 144363090311, 149166894796, 151063216966, 156473624558, 159653675847, 164077382226, 167904139544, 172555116120]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_1_ok : checkAll 16384 49152 listData01_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_2 : List Cell := [
  ⟨991, 1090, 1677, [
   ⟨13115, 13412, 412320, 625451, [(7, 27, 29), (7, 33, 37), (8, 26, 38)], [108087360523, 112382835723, 117186640208, 118526167138, 125759272076, 126133856950, 133938678166, 141130609154, 141734297601, 148160251783, 150324756482, 155547741502, 158994911089, 163958365746]⟩,
   ⟨12752, 13113, 344065, 688336, [(6, 26, 40), (7, 25, 41), (8, 24, 42), (9, 21, 21)], [90194722817, 99318381862, 103613857061, 108300712623, 108401932937, 112662018651, 114666080526, 117432268754, 119160293893, 123256539406, 124341324775, 127747868686, 131589616529, 132336421267, 135015296887, 139603849468, 140174569704, 144181161864, 146054414375, 148758736402, 151070032737, 154644873255, 155992852023, 159660491618, 163235332136, 163561220398, 167788796749, 171714120749, 172007234479, 176216198326, 180443286907]⟩]⟩,
  ⟨1090, 1189, 1839, [
   ⟨12836, 13115, 412454, 627905, [(7, 27, 29), (7, 33, 37), (8, 26, 38)], [108122487763, 112417962963, 117271574734, 118600616067, 125855741431, 126129663001, 134009719175, 141290778816, 141609782477, 148470106155, 150323970049, 156018813809, 158921512553, 164601669721]⟩,
   ⟨12389, 12816, 344065, 691486, [(6, 26, 40), (7, 25, 41), (8, 24, 42), (9, 21, 21)], [90194722817, 99405675681, 103701150881, 108500498932, 108673218582, 112687708525, 115363121593, 117438297856, 119377611536, 123953580473, 124412627930, 128248826298, 131751359046, 132544039353, 135587557413, 140047134135, 140335001433, 144315117018, 147205752029, 148917857345, 151473734912, 155796473053, 156369291130, 160091456735, 164152092355, 164386931934, 168100224923, 172497935670, 172683304477, 176793181495, 181269045400]⟩]⟩,
  ⟨1189, 1388, 1584, [
   ⟨12353, 13145, 413287, 623558, [(7, 27, 37), (8, 26, 38)], [108340853363, 112960862244, 117386917755, 119644735927, 124272118601, 128235456951, 131562877535, 135526215885, 140144946973, 142182040084, 147240125811, 150772498965, 155110220597, 159166616013, 163462123986]⟩]⟩,
  ⟨1388, 1587, 1658, [
   ⟨11851, 12680, 413580, 626138, [(7, 27, 37), (8, 26, 38)], [108417661423, 113089574700, 117482075824, 119873063380, 124410268414, 128463522260, 131801165993, 136000171340, 140380351712, 143275968001, 147747636957, 151866426882, 155561371026, 159843213680, 164138459505]⟩]⟩,
  ⟨1587, 1686, 1682, [
   ⟨10484, 11325, 381897, 657011, [(7, 25, 35), (8, 24, 40)], [100112152552, 104474212190, 108906034861, 111238302159, 115869354854, 119828761039, 123350429626, 127393983699, 131927255962, 134708839954, 139469916219, 143299298835, 147438576599, 151267697071, 156013830005, 163957048143, 172231628587]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_2_ok : checkAll 16384 49152 listData01_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_3 : List Cell := [
  ⟨1686, 1785, 1674, [
   ⟨10376, 11028, 380534, 656808, [(7, 25, 35), (8, 24, 40)], [99754850924, 104412084182, 108843906853, 111128463810, 115765545823, 119718922690, 123240591305, 127298038924, 131816106855, 134612633034, 139345397715, 143203091914, 147325854510, 151206617251, 155899534986, 163869491958, 172178412987]⟩,
   ⟨29199, 29569, 445939, 605584, [(8, 28, 32), (9, 27, 37)], [116900379295, 121254869588, 123274922260, 127748950515, 131865381140, 134863287135, 139306610178, 143437491919, 150159900876, 158750359755]⟩]⟩,
  ⟨1785, 1885, 1551, [
   ⟨10265, 10728, 380950, 656616, [(7, 25, 35), (8, 24, 40)], [99863902639, 104349431884, 108782565274, 111016528304, 115662523224, 119606987185, 123132850134, 127197899849, 131706268466, 134508037496, 139223762798, 143098496376, 147217064578, 151140556660, 155788647836, 163786130079, 172128080965]⟩,
   ⟨28998, 29623, 444714, 607557, [(8, 28, 32), (9, 27, 37)], [116579253414, 121375717879, 122609600512, 127991433939, 131935635755, 135241822838, 139350650491, 143813930401, 150743958005, 159267575562]⟩]⟩,
  ⟨1885, 1984, 1502, [
   ⟨10182, 10431, 378553, 656452, [(7, 25, 39), (8, 24, 40)], [99235544474, 103531019673, 108772603942, 109336971041, 115905007349, 117927429921, 123607855020, 126506879709, 130991655398, 135086065428, 138893207269, 143077794352, 147462955453, 150828597842, 155279295252, 159419056722, 163515602965, 167790105325, 172085089006]⟩,
   ⟨10433, 11437, 413920, 656056, [(7, 39, 39), (8, 26, 40)], [108506790217, 115059329406, 122289271144, 128735379599, 137325838478, 145916297357, 154506756237, 163230386807, 167548405754, 171981279083]⟩]⟩,
  ⟨1984, 2084, 1481, [
   ⟨9970, 10131, 378309, 656247, [(7, 25, 39), (8, 24, 40)], [99171581430, 103467056629, 108755826738, 109173655223, 115873287887, 117764114104, 123590553414, 126347233738, 130900691061, 134930089646, 138769737242, 142950916389, 147337126065, 150737633774, 155187806896, 159328092655, 163463960192, 167736103189, 172031349015]⟩,
   ⟨10133, 11292, 414099, 654687, [(7, 39, 39), (8, 26, 40)], [108553713908, 115146099089, 122440790169, 128973930652, 137564651677, 146155110558, 154745569438, 163096433189, 167486014827, 171622401981]⟩]⟩,
  ⟨2084, 2134, 1597, [
   ⟨9771, 9981, 378010, 656117, [(7, 25, 39), (8, 24, 40)], [99093200485, 103388675684, 108724893775, 108959221281, 115809062529, 117549680161, 123527114485, 126140139042, 130808940480, 134814746207, 138679559517, 142860214342, 147245899730, 150679699885, 155127251563, 159270158765, 163431191898, 167702286286, 171997269967]⟩,
   ⟨9982, 11159, 413927, 655180, [(7, 39, 39), (8, 26, 40)], [108508625221, 115062999423, 122358214789, 128841809930, 137432530953, 146022989833, 154613448712, 163122645607, 167459276794, 171751639628]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_3_ok : checkAll 16384 49152 listData01_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_4 : List Cell := [
  ⟨2134, 2184, 1571, [
   ⟨9679, 9831, 377835, 656035, [(7, 25, 39), (8, 24, 40)], [99047325349, 103342800548, 108702349413, 108823168443, 115759255105, 117413627323, 123469442776, 126004086204, 130747860886, 134748948016, 138627654917, 142806998989, 147192684377, 150642737538, 155089502784, 159233196419, 163410744476, 167680790255, 171975773936]⟩,
   ⟨9833, 11100, 414015, 654564, [(7, 39, 39), (8, 26, 40)], [108531693852, 115105728904, 122432663581, 129046806772, 137637265653, 146197055415, 154754482346, 163109278229, 167503839613, 171590157118]⟩]⟩,
  ⟨2184, 2283, 1662, [
   ⟨18225, 18567, 339933, 724759, [(6, 26, 26), (7, 23, 33), (7, 41, 41), (8, 22, 44), (9, 21, 33)], [89111553005, 93406766060, 98110397619, 98216599848, 101975727796, 106236331195, 106872593261, 110490948852, 111684977965, 114636215352, 115437622721, 119149302554, 123062830555, 124002914325, 127710661895, 131630222148, 132567943785, 136446085239, 140198921724, 141473236069, 145736728188, 150036168312, 154695762017, 160449312579, 167228082653, 174763421018, 176015657548, 182062024289, 189991363280]⟩,
   ⟨14201, 15179, 512055, 564876, [(8, 32, 34)], [134232291736, 140746557802, 148078997483]⟩]⟩,
  ⟨2283, 2383, 1520, [
   ⟨12480, 14000, 479697, 592812, [(7, 35, 35), (8, 30, 36)], [125749835990, 132355852695, 139759595282, 146710070179, 150323970199, 155402247926]⟩]⟩,
  ⟨2383, 2583, 1587, [
   ⟨10491, 12078, 447624, 622675, [(7, 31, 31), (8, 28, 38)], [117342091135, 124093336012, 131635752236, 133065722444, 138904208839, 146909044889, 154618953729, 163230649739]⟩]⟩,
  ⟨2583, 2782, 1589, [
   ⟨10158, 11747, 447670, 623548, [(8, 28, 38)], [117354149735, 124114831822, 131721210919, 139102914138, 147182460789, 155064074769, 163459502523]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_4_ok : checkAll 16384 49152 listData01_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_5 : List Cell := [
  ⟨2782, 2883, 1604, [
   ⟨9974, 11578, 447388, 623393, [(8, 28, 38)], [117280225270, 123983497661, 131602459617, 138978657791, 147082059400, 154995130820, 163418869824]⟩]⟩,
  ⟨2883, 2983, 1527, [
   ⟨9885, 11412, 447230, 623286, [(8, 28, 38)], [117238806596, 123908786610, 131531680710, 138898703811, 147015998963, 154946896269, 163390820132]⟩]⟩,
  ⟨2983, 3033, 1541, [
   ⟨9787, 11328, 447093, 623217, [(8, 28, 38)], [117202892935, 123844299175, 131473746847, 138838672788, 146968026487, 154915701097, 163372732001]⟩]⟩,
  ⟨3033, 3083, 1505, [
   ⟨9740, 11245, 447017, 623169, [(8, 28, 38)], [117182970028, 123808123296, 131439405968, 138800137590, 146936831275, 154893418831, 163360148945]⟩]⟩,
  ⟨3083, 3183, 1494, [
   ⟨7461, 7928, 414590, 625637, [(8, 26, 38)], [108682426373, 115379407291, 123075701393, 130575369861, 138801191891, 146928174050, 155470138302, 164007117697]⟩,
   ⟨10051, 11078, 446048, 621358, [(8, 28, 38)], [116928952942, 123330496806, 130813144436, 137696248123, 146111862858, 154293895567, 162885403021]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_5_ok : checkAll 16384 49152 listData01_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_6 : List Cell := [
  ⟨3183, 3233, 1596, [
   ⟨22162, 22379, 399092, 663976, [(8, 28, 28), (8, 38, 40), (9, 25, 37)], [104619734588, 111491566051, 119334922249, 120214391395, 127095687257, 135479580789, 143839872887, 152430069727, 160965476226, 166853216689, 174057468403]⟩,
   ⟨11771, 13150, 479435, 592355, [(7, 33, 33), (8, 30, 36)], [125681154386, 132229237116, 139848723357, 141717521735, 147150210221, 155282447485]⟩]⟩,
  ⟨3233, 3258, 1503, [
   ⟨7278, 8621, 414232, 624630, [(8, 26, 38)], [108588578996, 115210062238, 122892987055, 130341012956, 138561330001, 146668651233, 155208780512, 163743138418]⟩,
   ⟨15137, 15297, 509905, 562535, [(8, 32, 34)], [133668683475, 139270948557, 147465317987]⟩]⟩,
  ⟨3258, 3271, 1504, [
   ⟨10869, 10932, 444212, 588771, [(7, 29, 29), (8, 28, 36)], [116447657776, 122075613018, 124554166423, 129397566981, 136475706403, 145409311441, 154342916438]⟩,
   ⟨7246, 8687, 414174, 624463, [(8, 26, 38)], [108573374672, 115182274969, 122863102643, 130302477758, 138521746234, 146625659572, 155165264569, 163699360322]⟩]⟩,
  ⟨3271, 3283, 1491, [
   ⟨7231, 8722, 414140, 624351, [(8, 26, 38)], [108564461792, 115166022037, 122845014711, 130278360491, 138496580400, 146596823702, 155136428705, 163670000162]⟩]⟩,
  ⟨3283, 3309, 1441, [
   ⟨7221, 8662, 414098, 624177, [(7, 29, 29), (8, 26, 38)], [108553451764, 115145574801, 122821159617, 124475787853, 130244806033, 138459618094, 146552783463, 155091602047, 163624387056]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_6_ok : checkAll 16384 49152 listData01_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_7 : List Cell := [
  ⟨3309, 3334, 1573, [
   ⟨17857, 18016, 335501, 719751, [(8, 22, 44), (9, 21, 33)], [87949734603, 92443127777, 97048227397, 99777907048, 104665599001, 108368365928, 113256057881, 116958824808, 121846516760, 125549545832, 130436975640, 134140004712, 139411997634, 144247228075, 150596630643, 157109061697, 164742441511, 171798822913, 180352062441, 188678537587]⟩,
   ⟨7190, 8604, 414031, 623952, [(8, 26, 38)], [108535888148, 115113068938, 122785245897, 130196833643, 138409024283, 146495373864, 155033406029, 163565404589]⟩]⟩,
  ⟨3334, 3384, 1603, [
   ⟨7168, 8487, 413949, 623617, [(7, 29, 29), (8, 26, 38)], [108514392379, 115073223041, 122739632858, 124475525715, 130132346166, 138338507539, 146410701258, 154947422729, 163477586248]⟩,
   ⟨22138, 22422, 398289, 662185, [(8, 28, 28), (8, 38, 40), (9, 25, 37)], [104409233371, 111123253697, 118896617783, 120214391395, 126519232290, 134852270358, 143138637208, 151725164497, 160255065873, 166101125353, 173587967270]⟩]⟩,
  ⟨3384, 3434, 1501, [
   ⟨7405, 8371, 413044, 622592, [(7, 29, 29), (8, 26, 38)], [108277152471, 114619451646, 122146401436, 124554166430, 129097924913, 137176160858, 145331716897, 153926632802, 163208888321]⟩,
   ⟨22108, 22643, 398057, 661637, [(8, 28, 28), (8, 38, 40), (9, 25, 37)], [104348416078, 111014463920, 118767905155, 120212556364, 126345168562, 134661953845, 142921581798, 151510992821, 160044302035, 165877254289, 173444311958]⟩]⟩,
  ⟨3434, 3484, 1283, [
   ⟨7629, 8254, 412091, 621937, [(7, 29, 29), (8, 26, 38)], [108027329643, 114104076330, 121674017562, 124554166423, 128744554781, 136929482699, 145503421038, 154098337777, 163037184219]⟩,
   ⟨22192, 22850, 397542, 661228, [(8, 28, 28), (8, 38, 40), (9, 25, 37)], [104213412166, 110767524223, 118457526898, 120217536445, 125891659109, 134187997334, 142406206215, 150997975826, 159569559082, 165361878934, 173337094733]⟩]⟩,
  ⟨3484, 3510, 1389, [
   ⟨24557, 25148, 360451, 689690, [(8, 40, 42), (9, 23, 39), (10, 22, 24)], [94490230787, 98784657409, 103080689668, 107375116290, 112690625040, 119143549255, 126776404784, 134054298605, 142221400790, 150243524710, 158821664031, 167521959914, 172153504171, 180798232245]⟩,
   ⟨1923, 2322, 349048, 705844, [(6, 34, 38), (7, 25, 25), (7, 29, 29), (7, 33, 43), (8, 22, 32)], [91500984328, 98196654523, 105995446456, 107327638092, 113649780524, 122020042699, 124476049996, 130354906598, 138945365480, 141734297601, 146087968843, 147470810326, 153672337841, 154678427724, 161135324747, 163240314453, 168113849138, 176704045762, 185032889565]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_7_ok : checkAll 16384 49152 listData01_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_8 : List Cell := [
  ⟨3510, 3535, 1537, [
   ⟨24617, 25204, 360449, 689534, [(8, 40, 42), (9, 23, 39), (10, 22, 24)], [94489706498, 98784657409, 103080165379, 107375116290, 112615127698, 118997535002, 126588447668, 133733696172, 141932255463, 150072607033, 158670931336, 167521173483, 172147212708, 180757340582]⟩,
   ⟨1864, 2339, 348968, 705771, [(6, 34, 38), (7, 25, 25), (7, 29, 29), (7, 33, 43), (8, 22, 32)], [91480012847, 98159167925, 105953241289, 107329735269, 113596040970, 121963943871, 124474739293, 130295137720, 138885596603, 141734297602, 146076696637, 147409992856, 153628559771, 154667155518, 161110945257, 163234284980, 168081867448, 176672326305, 185013752907]⟩]⟩,
  ⟨3535, 3585, 1388, [
   ⟨24716, 25020, 360449, 689632, [(8, 40, 42), (9, 23, 39), (10, 22, 24)], [94489706498, 98784657409, 103080165379, 107375116290, 112508959555, 118785984719, 126310050937, 133191843901, 141467472959, 150032761192, 158745380127, 167537950677, 172288508482, 180783028221]⟩,
   ⟨1814, 2356, 348876, 705661, [(6, 34, 38), (7, 25, 25), (7, 29, 29), (7, 33, 43), (8, 22, 32)], [91455895644, 98115652014, 105903171809, 107327638092, 113530504928, 121894475710, 124476049996, 130218591612, 138809050520, 141734297627, 146029248537, 147331873876, 153549916502, 154619707394, 161046719852, 163209380152, 168033632877, 176624091758, 184984916840]⟩]⟩,
  ⟨3585, 3610, 1493, [
   ⟨12815, 13392, 264921, 775050, [(7, 33, 47), (8, 30, 42), (9, 17, 19), (9, 27, 29)], [69447613428, 75607197808, 83203615475, 115949061407, 124539518995, 128849412097, 135708684545, 140043480072, 144707562010, 147587713198, 152533863326, 156178172077, 161124322206, 164768630957, 169714781569, 173359089837, 178258576738, 182835857112, 189087480200, 195415099275, 203174831937]⟩,
   ⟨28582, 28695, 246698, 821364, [(7, 43, 47), (8, 34, 34), (8, 42, 50), (9, 19, 41), (10, 16, 28)], [64670580412, 70114510224, 77040365898, 81122711657, 85176261010, 89366086558, 93742341923, 97636210590, 102265165280, 105967404442, 110693877659, 114557863321, 119270441828, 123660026845, 129748334593, 136413071712, 144219203642, 145950902860, 151826351587, 160190322367, 168507622468, 177098081342, 180392165372, 184845451465, 185620118250, 192028215730, 193435910346, 199664479115, 201951136396, 207060862453, 215315782250]⟩]⟩,
  ⟨3610, 3635, 1554, [
   ⟨1775, 2406, 348311, 703437, [(6, 34, 34), (6, 38, 38), (7, 25, 25), (7, 29, 29), (7, 33, 43), (8, 22, 32)], [91307784555, 97843546485, 105567365584, 107296180812, 113050781062, 121352099977, 124569896238, 129577911100, 138168107989, 141734035608, 146028986519, 146734972080, 152781834290, 160171683297, 163208855703, 167117963878, 175708422608, 184401903965]⟩,
   ⟨20735, 21027, 401227, 660616, [(7, 29, 29), (7, 37, 37), (8, 26, 40), (9, 25, 35)], [105179410788, 110272587878, 114107771527, 117984069589, 122563485051, 124507507276, 126284602079, 131129300966, 134614747344, 139606248427, 143205206224, 148160791854, 152773986005, 158867245644, 159064668458, 165454677957, 173176662054]⟩]⟩,
  ⟨3635, 3660, 1568, [
   ⟨1900, 2423, 347751, 703230, [(6, 34, 34), (6, 38, 38), (7, 25, 25), (7, 29, 29), (7, 33, 43), (8, 22, 32)], [91160984171, 97564625192, 105204820721, 107390027054, 112470918020, 120746547032, 124554166423, 128908656716, 137503048068, 141734035608, 146028986519, 146650823987, 152591779793, 159913733755, 163208855703, 166891209566, 175484289735, 184347640220]⟩,
   ⟨20763, 21285, 402404, 660555, [(7, 29, 29), (7, 37, 37), (8, 26, 40), (9, 25, 35)], [105487953485, 110252927144, 114073430746, 117953136613, 122525474213, 124507507276, 126250261260, 131091814425, 134576736478, 139565616119, 143167195358, 148120683840, 152737548013, 158867245644, 159041599778, 165429512119, 173160671215]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_8_ok : checkAll 16384 49152 listData01_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_9 : List Cell := [
  ⟨3660, 3686, 1605, [
   ⟨1627, 2037, 348232, 704821, [(6, 34, 34), (6, 38, 38), (7, 25, 25), (7, 29, 29), (7, 33, 43), (8, 22, 32)], [91287075216, 97805011308, 105529616834, 107296180812, 113007789411, 121313826879, 124568061170, 129545405211, 138135602100, 141734035608, 146028986519, 146874170319, 153080416437, 160597929081, 163208855703, 167508557970, 176098754567, 184764713592]⟩,
   ⟨20736, 21146, 402270, 660861, [(7, 29, 29), (7, 37, 37), (8, 26, 40), (9, 25, 35)], [105452826285, 110240606417, 114084965097, 117933737967, 122542251506, 124600830540, 126227716911, 131105183750, 134551308520, 139584490541, 143141767399, 148134839563, 152772937430, 158960568908, 159104514249, 165555079162, 173240887549]⟩,
   ⟨12322, 12697, 458978, 589498, [(7, 31, 31), (8, 28, 36)], [120318459979, 125072195034, 130964916244, 133144101015, 138704463942, 145943036018, 154533494898]⟩]⟩,
  ⟨3686, 3736, 1443, [
   ⟨16311, 16505, 407120, 656658, [(8, 26, 40), (9, 25, 31)], [106724219992, 111158368541, 115662280716, 119383655372, 123967784235, 127974114251, 132558243115, 136564573131, 142390475291, 148779174067, 156436671026, 163648504331, 172139091143]⟩,
   ⟨5876, 6069, 415142, 647735, [(7, 37, 39), (8, 26, 36)], [108827129580, 115634735577, 123555161719, 131401123934, 139880961071, 148352403438, 156904063207, 162619312571, 169799971404]⟩,
   ⟨11591, 12647, 478702, 591380, [(8, 30, 36)], [125489003169, 131862235411, 139497450226, 146736284454, 155026855554]⟩]⟩,
  ⟨3736, 3761, 1483, [
   ⟨20887, 20973, 401112, 659995, [(7, 37, 37), (8, 26, 40), (9, 25, 35)], [105149264536, 109799419401, 114571242365, 117239056662, 122385485002, 125829515542, 130857195787, 134386159522, 139316055081, 142943848747, 147873482161, 152509482873, 158867507792, 158869109031, 165199611698, 173013870053]⟩,
   ⟨6030, 6115, 414527, 645847, [(6, 32, 34), (7, 31, 39), (8, 26, 36)], [108665911332, 115349785015, 123202578349, 130931885932, 133144363010, 137439313921, 139368207706, 141689997308, 146029248725, 147790890703, 150408118378, 156362998265, 161826064624, 169305042271]⟩,
   ⟨8802, 9962, 446600, 626090, [(7, 31, 31), (7, 35, 35), (8, 28, 38)], [117073656178, 123606534516, 131360500035, 133065722445, 138894247359, 147241703219, 150339700014, 155535410163, 164125869043]⟩,
   ⟨12470, 12622, 478540, 589812, [(8, 30, 36)], [125446536779, 131296528428, 138942491115, 146022989838, 154615808010]⟩]⟩,
  ⟨3761, 3774, 1310, [
   ⟨8782, 10029, 446548, 625949, [(7, 31, 31), (7, 35, 35), (8, 28, 38)], [117060024714, 123580844397, 131333237060, 133065984588, 138859906469, 147206575905, 150339700014, 155498447823, 164088906704]⟩,
   ⟨12546, 12609, 478417, 588514, [(8, 30, 36)], [125414293175, 131182757875, 138457001805, 145341940503, 154275545508]⟩]⟩,
  ⟨3774, 3786, 1288, [
   ⟨8775, 10063, 446515, 625850, [(8, 28, 38)], [117051373977, 123564591465, 131315411272, 138836837779, 147182458647, 155472233398, 164062954423]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_9_ok : checkAll 16384 49152 listData01_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_10 : List Cell := [
  ⟨3786, 3812, 1257, [
   ⟨8773, 10030, 446469, 625684, [(7, 31, 31), (8, 28, 38)], [117039315375, 123542047075, 131288934740, 133065722444, 138799613301, 147143137038, 155428979596, 164019438477]⟩]⟩,
  ⟨3812, 3837, 1497, [
   ⟨3129, 3262, 382205, 673561, [(6, 38, 38), (7, 27, 27), (7, 31, 31), (7, 35, 41), (8, 24, 34)], [100192892739, 106967468498, 114895758918, 115917834829, 122745391167, 131237548899, 133159830830, 139722885081, 148260126626, 154144721354, 161480044609, 163224585518, 168324088726, 176570095723]⟩,
   ⟨21170, 21303, 400277, 659121, [(7, 31, 31), (7, 37, 37), (8, 26, 40), (9, 25, 35)], [104930374839, 109647376290, 114373848409, 116996835678, 122090573024, 125587294558, 130530302637, 133144101015, 134177491445, 138938829703, 142767688030, 147513034489, 152075372634, 158406949453, 158898177325, 164309632155, 172784755357]⟩,
   ⟨8757, 9988, 446404, 625483, [(7, 31, 31), (8, 28, 38)], [117022276045, 123509803355, 131253283163, 133065984588, 138752689487, 147094116089, 155376288600, 163966747481]⟩]⟩,
  ⟨3837, 3862, 1447, [
   ⟨5924, 6166, 414236, 646186, [(7, 37, 39), (8, 26, 36)], [108589627570, 115211635102, 123049224160, 130739996403, 139171337500, 147581175305, 156153545018, 161693943999, 169393909480]⟩,
   ⟨8742, 9947, 446341, 625286, [(8, 28, 38)], [117005761002, 123478608210, 131218680161, 138707076394, 147046668005, 155324646181, 163915105061]⟩]⟩,
  ⟨3862, 3887, 1531, [
   ⟨5782, 6133, 414445, 646615, [(7, 37, 39), (8, 26, 36)], [108644415564, 115310987696, 123182917447, 130934245226, 139393635400, 147838600894, 156395765823, 162145356118, 169506369391]⟩,
   ⟨8725, 9905, 446280, 625091, [(8, 28, 38)], [116989770246, 123447675210, 131184863591, 138661725444, 146999482064, 155273528048, 163863986929]⟩]⟩,
  ⟨3887, 3938, 1561, [
   ⟨3007, 3466, 381983, 673962, [(6, 38, 38), (7, 27, 27), (7, 31, 31), (7, 35, 41), (8, 24, 34)], [100134696884, 106864708038, 114782512753, 115839192283, 122609600508, 131100185399, 133185783741, 139583162252, 148115947263, 154073680321, 161491316487, 163172943681, 168493433911, 176675216060]⟩,
   ⟨8718, 9820, 446194, 624774, [(7, 31, 31), (8, 28, 38)], [116967225901, 123404683581, 131134794107, 133102421949, 138591208648, 146924508858, 155190428313, 163780887194]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_10_ok : checkAll 16384 49152 listData01_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01_11 : List Cell := [
  ⟨3938, 3988, 1555, [
   ⟨7000, 7875, 452919, 620399, [(7, 29, 37), (8, 28, 36)], [118730140209, 123174774827, 127704639223, 130895955910, 135589923235, 139486414790, 144106984264, 148072155715, 152613816575, 156657895371, 162634005729]⟩,
   ⟨1002, 1682, 388182, 672552, [(7, 25, 41), (8, 24, 32)], [101759723385, 106233193679, 110725309390, 114089379561, 118704703597, 122679838441, 127249813524, 131270297320, 135759791595, 140116346425, 146341755174, 152776329263, 160530294783, 167882899911, 176305590354]⟩]⟩,
  ⟨3988, 4039, 1571, [
   ⟨7300, 7975, 452607, 620330, [(7, 29, 37), (8, 28, 36)], [118648351536, 123142006938, 127437252763, 130844837858, 135140083682, 139435296737, 143730542562, 148025755617, 152321001442, 156616214497, 162615917766]⟩,
   ⟨1017, 1913, 387509, 672612, [(7, 25, 41), (8, 24, 32)], [101583301145, 106221659387, 110638015584, 114071291637, 118566553580, 122661750516, 127152556861, 131252209396, 135727023626, 140079646291, 146322618648, 152759814183, 160528197555, 167910162918, 176321319146]⟩]⟩,
  ⟨4039, 4064, 1479, [
   ⟨7715, 8077, 451397, 619907, [(7, 29, 37), (8, 28, 36)], [118331158207, 122986556049, 127281801874, 130601044058, 134896289883, 139191502937, 143486748762, 147781961817, 152077207642, 156372420697, 162505030682]⟩,
   ⟨1177, 2294, 387341, 672236, [(7, 25, 41), (8, 24, 32)], [101539261012, 106172114358, 110491477400, 113993697061, 118330099546, 122584155941, 126918986259, 131174614821, 135507085046, 139814881029, 146033474050, 152255710989, 160090940762, 167503839233, 176222752619]⟩]⟩,
  ⟨4064, 4089, 1389, [
   ⟨1294, 2519, 387232, 672009, [(7, 25, 41), (8, 24, 32)], [101510687406, 106095830732, 110501963326, 113873897326, 118358411352, 122464356205, 126875996689, 131054815085, 135382304662, 139645273965, 145838701220, 151870883333, 159825650190, 167503839238, 176163245842]⟩,
   ⟨22993, 23157, 435035, 603242, [(7, 29, 29), (8, 28, 36), (9, 27, 35)], [114041974447, 118571805694, 122926558130, 124554166423, 126151428405, 130506180842, 134741624989, 139096639721, 143332083869, 147687098601, 151922542749, 158136417189]⟩]⟩,
  ⟨4089, 4102, 1486, [
   ⟨18936, 19094, 361229, 689368, [(8, 26, 42), (9, 23, 33)], [94694178548, 100045571364, 107076808602, 110590043116, 115579446544, 118480832173, 123426719486, 127434622368, 131941421256, 136025081248, 140443797050, 144615540127, 150742907244, 157167519836, 164944029635, 172369248920, 180713821222]⟩,
   ⟨4079, 5249, 420179, 642761, [(6, 36, 36), (7, 27, 39), (8, 26, 34)], [110147545626, 114684978894, 118979962576, 122462783342, 126758029168, 131053242222, 135348488047, 139643701102, 143938946927, 148234159981, 154406615764, 154540804684, 160392398289, 168496063157]⟩]⟩]
set_option maxRecDepth 100000 in
theorem listData01_11_ok : checkAll 16384 49152 listData01_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def listData01 : List Cell := listData01_0 ++ (listData01_1 ++ (listData01_2 ++ (listData01_3 ++ (listData01_4 ++ (listData01_5 ++ (listData01_6 ++ (listData01_7 ++ (listData01_8 ++ (listData01_9 ++ (listData01_10 ++ listData01_11))))))))))
set_option maxRecDepth 100000 in
theorem listData01_ok : checkAll 16384 49152 listData01 = true :=
  checkAll_append listData01_0_ok (checkAll_append listData01_1_ok (checkAll_append listData01_2_ok (checkAll_append listData01_3_ok (checkAll_append listData01_4_ok (checkAll_append listData01_5_ok (checkAll_append listData01_6_ok (checkAll_append listData01_7_ok (checkAll_append listData01_8_ok (checkAll_append listData01_9_ok (checkAll_append listData01_10_ok (listData01_11_ok)))))))))))
end E99Hoop.WallChk
end
