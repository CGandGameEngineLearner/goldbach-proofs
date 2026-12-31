import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part014
-- SPDX-License-Identifier: Apache-2.0

-- Cluster
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Cluster.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops Filter Topology

namespace StarsVBc
variable  {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

structure Cluster (D : StarsVBc T p Γ ι) (B : ℝ) (A : Set ℕ) (X : Option ι → s.X) where
  x : V → Option Γ → s.X
  nn : 0 ≤ B
  ch (v c) : s.meter.Ch A (x v c)
  diff (v c) : Bnd (x v none) (x v (some c)) (θ p) (B/(2*θ p))
  cap (l) : Capped (X l)
  supp (l) : T.block.On A (X l)
  upper (l) : Bnd (starVBc T D.code x l) (X l) (δ p) (δ p * B)
  lower (l) : Bnd (X l) (starVBc T D.code x l) (δ p) (δ p * B)

variable {D : StarsVBc T p Γ ι} {B B' : ℝ} {A A' : Set ℕ} {X X' : Option ι → s.X}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma empty (D : StarsVBc T p Γ ι) (A) : Nonempty (D.Cluster 0 A (fun _ => 0)) := by
  have e (l) : starVBc T D.code (fun _ _ => 0) l = 0 := T.law.zero
  exact ⟨{
    x := fun _ _ => 0
    nn := le_rfl
    ch _ _ := s.meter.ch_zero _
    diff _ _ := by rw [zero_div]; exact Bnd.self s.normalized (θ_pos p) _
    cap _ := capped_zero
    supp _ := T.block.on_zero _
    upper _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
    lower _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
  }⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma Cluster.cell_on (C : D.Cluster B A X) (v c) : T.block.On A (C.x v c) :=
  T.ch_on (C.ch v c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma Cluster.star_on (C : D.Cluster B A X) (l) : T.block.On A (starVBc T D.code C.x l) :=
  T.phi_on (fun v => C.ch v _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma Cluster.add (C : D.Cluster B A X) (C' : D.Cluster B' A' X') (hd : Disjoint A A')
    {E} (hA : A ⊆ E) (hA' : A' ⊆ E) :
    Nonempty (D.Cluster (B+B') E (fun l => cadd (X l) (X' l))) := by
  have e (l) : starVBc T D.code (fun v c => cadd (C.x v c) (C'.x v c)) l =
      cadd (starVBc T D.code C.x l) (starVBc T D.code C'.x l) :=
    T.phi_add hd (fun v => C.ch v _) (fun v => C'.ch v _)
  exact ⟨{
    x v c := cadd (C.x v c) (C'.x v c)
    nn := add_nonneg C.nn C'.nn
    ch v c := ((C.ch v c).cadd (C'.ch v c) hd).mono (Set.union_subset hA hA')
    diff v c := by
      rw [add_div]
      exact (C.diff v c).add (C'.diff v c) hd (C.cell_on v _) (C.cell_on v _)
        (C'.cell_on v _) (C'.cell_on v _)
    cap l := (C.cap l).cadd (C'.cap l)
    supp l := ((C.supp l).mono hA).cadd ((C'.supp l).mono hA')
    upper l := by
      rw [e, mul_add]
      exact (C.upper l).add (C'.upper l) hd (C.star_on l) (C.supp l) (C'.star_on l) (C'.supp l)
    lower l := by
      rw [e, mul_add]
      exact (C.lower l).add (C'.lower l) hd (C.supp l) (C.star_on l) (C'.supp l) (C'.star_on l)
  }⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma scaled (D : StarsVBc T p Γ ι) (v c) {a : ℝ} (ha : 0 ≤ a) :
    Bnd (dil a (D.x v none)) (dil a (D.x v (some c))) (θ p) (a^2/(2*θ p)) := by
  refine ⟨θ_pos p, moment_dil ha ?_⟩
  rw [D.diff, show a^2/(2*θ p)/θ p = ((1:NNReal):ℝ) * ((θ p)⁻¹ * a)^2/2 by
    rw [NNReal.coe_one]; ring]
  exact Moment.gaussian ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma fresh [Finite ι] (D : StarsVBc T p Γ ι) :
    ∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) {a}, 0 < a → a ≤ η →
      Nonempty (D.Cluster (a^2) (D.bits j)
        (fun l => dil a (s.meter.act (D.copy j) (D.probe l)))) := by
  obtain ⟨η, hη, hk⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_all.mpr (fun l => (D.regular l).cost_mesh))
  refine ⟨η, hη, fun j a ha ha' => ?_⟩
  have k := hk (x := a) (by simpa [Real.dist_eq, abs_of_pos ha])
  have e (l) : starVBc T D.code (fun v c => dil a (s.meter.act (D.copy j) (D.x v c))) l =
      s.meter.act (D.copy j) (dil a (D.ray l)) := by
    rw [starVBc, T.dilate, T.law.act, ← gateAct_dil]
    rfl
  exact ⟨{
    x v c := dil a (s.meter.act (D.copy j) (D.x v c))
    nn := sq_nonneg _
    ch v c := (D.ch j v c).dil _
    diff v c := by
      rw [←gateAct_dil, ←gateAct_dil]
      exact (D.scaled v c ha.le).act _
    cap l := (D.probe_act_cap j l).dil _
    supp l := (D.probe_on j l).dil _
    upper l := by rw [e, ← gateAct_dil]; exact (k l ha.le).1.act _
    lower l := by rw [e, ← gateAct_dil]; exact (k l ha.le).2.act _
  }⟩

end StarsVBc
end OAI.NumberTheory.RFS.Edge
end
end

-- Packing
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Packing.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Real Ops

namespace StarsVBc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
private lemma allowance {p : Param} {g N B : ℝ} (hg : g ≤ p.P) (hN : N ≤ p.P ^ 105)
    (hB : 0 ≤ B) (hB' : B ≤ p.P ^ 2000) :
    δ p*B + (B/(2*θ p) + θ p*g) + (δ p*B + δ p*N) ≤ B/2 + p.P^2 := by
  have hd := δ_pos p
  have ht := θ_pos p
  have ht' : θ p ≤ 1 := by unfold θ; linarith
  have h : B/(2*θ p) ≤ B/2 + 2*δ p*B := by
    rw [div_le_iff₀ (by positivity)]
    have k := mul_nonneg (sub_nonneg.mpr (θ_half p)) (mul_nonneg hd.le hB)
    unfold θ at *
    linarith
  have i : θ p * g ≤ p.P := (mul_le_mul_of_nonneg_left hg ht.le).trans
    (mul_le_of_le_one_left p.P_pos.le ht')
  have m := mul_le_mul_of_nonneg_left hN hd.le
  have b := mul_le_mul_of_nonneg_left hB' hd.le
  have : 4 * (δ p * p.P^2000) + δ p * p.P ^ 105 + p.P ≤ p.P^2 := by
    have hp := p.P_pos
    have d1 : δ p*p.P^2000 ≤ 1 := by
      rw [δ_eq,one_div,inv_mul_eq_div,div_le_one (by positivity)]
      exact pow_le_pow_right₀ p.P0 (by decide)
    have d2 : δ p*p.P^105 ≤ 1 := by
      rw [δ_eq,one_div,inv_mul_eq_div,div_le_one (by positivity)]
      exact pow_le_pow_right₀ p.P0 (by decide)
    have k := p.coefP (a := 1) (b := 2) (c := 2) (by decide) (by norm_num)
    rw [pow_one] at k
    linarith only [d1,d2,p.ubP,k]
  linarith

variable  {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

variable [Fintype Γ] [Nonempty Γ] [Fintype ι] [Nonempty ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma Cluster.witness {D : StarsVBc T p Γ ι} {B A X} (C : D.Cluster B A X)
    (hg : log (Nat.card Γ) ≤ p.P)
    (hN : log (Nat.card ι) ≤ p.P ^ 105) (hB : B ≤ p.P ^ 2000) :
    ∃ J, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, exp t ∂displ (X none) J) ≤ exp (B/2 + p.P ^ 2) := by
  let J := Finset.univ.sup' Finset.univ_nonempty (fun i => X (some i))
  refine ⟨J, (fun i => Finset.le_sup' (fun j => X (some j)) (Finset.mem_univ i)),
    Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb) (fun i _ => C.cap (some i)), ?_⟩
  let y (v) := Finset.univ.sup' Finset.univ_nonempty (fun c => C.x v (some c))
  let g := log (Nat.card Γ)
  have h : Bnd (starVBc T D.code C.x none) (T.phi y) (θ p) (B/(2*θ p) + θ p*g) :=
    Bnd.phi T (θ_pos p) (fun v => Bnd.union (C.diff v))
  have k : Bnd (T.phi y) J (δ p) (δ p*B + δ p*log (Nat.card ι)) :=
    Bnd.union (fun i => (C.upper (some i)).mono_left (T.law.mono fun v =>
      Finset.le_sup' (fun c => C.x v (some c)) (Finset.mem_univ (D.code v i))))
  have m := (((C.lower none).trans h).trans k).weaken (allowance hg hN C.nn hB)
  rw [show δ p + θ p + δ p = 1 by unfold θ; ring] at m
  simpa using m.moment.bound

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
theorem collision (thermal : Thermal.Packing.{1}) (D : StarsVBc T p Γ ι)
    (hg : log (Nat.card Γ) ≤ p.P)
    (hN : log (Fintype.card ι) ∈ Set.Icc (p.P ^ 95) (p.P ^ 105)) :
    ∃ i j : ι, i ≠ j ∧ dist (D.ray (some i)) (D.ray (some j)) ≤ 2 / p.P ^ 6 := by
  obtain ⟨η, hη, fresh⟩ := D.fresh
  let A (I : Set ℕ) := ⋃ j ∈ I, D.bits j
  have mono : Monotone A := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have sub {I} {j} (hj : j ∈ I) : D.bits j ⊆ A I := Set.subset_biUnion_of_mem hj
  have disj {I J} (h : Disjoint I J) : Disjoint (A I) (A J) := by
    simp only [A, Set.disjoint_iUnion_left]
    simp only [Set.disjoint_iUnion_right]
    exact fun _ hi _ hj => D.disj (h.ne_of_mem hi hj)
  let S : BlockSystem s.L := {
    total_eq := s.total_one
    lattice I := T.block.lattice (A I)
    mono := T.block.mono.comp mono
    indep h := T.block.indep (disj h)
  }
  let inp : Thermal.Input p ι s.L := {
    S := S
    probe := D.probe
    centered l := mesh_len p s.normalized _
    bounded := D.cap
    step l := mesh_simple p _
    radius := D.probe_radius
    copy j := s.meter.action (D.copy j)
    copy_on j l := (D.probe_on j l).mono (sub (Set.mem_singleton j))
    adm B k X := B ≤ p.P ^ 2000 ∧ Nonempty (D.Cluster B (A (Set.Iio k)) X)
    eta := η
    eta_pos := hη
    empty := ⟨pow_nonneg p.P_pos.le _, D.empty _⟩
    extend {B k X j a} h hj ha ha' h' := by
      obtain ⟨C⟩ := h.2
      obtain ⟨C'⟩ := fresh j ha ha'
      have dis : Disjoint (Set.Iio k) ({j} : Set ℕ) := by simpa
      exact ⟨h', C.add C' ((disj dis).mono_right (sub (Set.mem_singleton j)))
        (mono (Set.Iio_subset_Iio (by omega))) (sub (Nat.lt_succ_self j))⟩
    data h := by
      obtain ⟨C⟩ := h.2
      exact ⟨C.nn, C.supp, C.cap, C.witness hg (by simpa using hN.2) h.1⟩
  }
  obtain ⟨i,j,hij,h⟩ := thermal.collision inp hN
  change dist (D.probe _) (D.probe _) ≤ _ at h
  refine ⟨i,j,hij, (dist_triangle4 _ (D.probe (some i)) (D.probe (some j)) _).trans
    ((add_le_add (add_le_add (D.dist_probe _) h)
      ((dist_comm ..).trans_le (D.dist_probe _))).trans ?_)⟩
  suffices δ p + δ p ≤ 1 / p.P ^ 6 by linear_combination this
  rw [δ_eq, ← add_div]
  exact p.divP (by decide) (by norm_num)

end StarsVBc
end OAI.NumberTheory.RFS.Edge
end
end

-- Collision
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Collision.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
namespace OAI.NumberTheory.RFS
namespace EdgeVBc
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops

private structure Copy {u : ParamV} (p p' : PacketVBc u) (g : Gate) : Prop where
  m (x) : p'.m (g x) = p.m x
  b (x) : p'.b (g x) = p.b x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
private lemma copy {u : ParamV} (p p' : PacketVBc u) : ∃ g, Copy p p' g := by
  obtain ⟨g, h⟩ := p'.full.balanced.exists_gate p.full.balanced
  exact ⟨g, fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩

section
variable {u : ParamV} {p p' : PacketVBc u} {g : Gate} (h : Copy p p' g)
  {X : Type*} [Flags X] (m : Meter X) (q : Key u)
include h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
private lemma copy_point (e) : m.act g (point m p q e) = point m p' q e :=
  m.act_f u.rbaseBc g (p.balanced_tag q e) (p'.balanced_tag q e)
    (by simp [PacketVBc.tag, h.m, h.b])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
private lemma copy_cell : ∀ c, m.act g (cell m p q c) = cell m p' q c
  | none => m.act_f u.rbaseBc g (balanced p q 0) (balanced p' q 0)
      (by simp [joint, PacketVBc.tag, h.m, h.b])
  | some _ => copy_point h m q _

end

variable  {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : ParamV} (p : PacketVBc u) (q : V → Key u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
private lemma invariant (p' : PacketVBc u) (e : Dir u) : T.digitVBc q p e = T.digitVBc q p' e := by
  obtain ⟨g,h⟩ := copy p p'
  have act : s.meter.act g (E T p q e) = E T p' q e := by
    simp only [E, ← T.law.act, copy_point h]
  rw [digit, digit, ← act, ← s.meter.act_f u.rbaseBc g p.m.balanced p'.m.balanced (by simp [h.m]),
    ← s.meter.act_f u.rbaseBc g p.full.balanced p'.full.balanced
      (by simp [PacketVBc.full_apply, h.m, h.b]),
    pair_gateAct, pair_gateAct]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
private lemma collide :
    ∃ e : Dir u, IsEdgeV e ∧ |T.digitVBc q p e| ≤ 1 / u.P ^ 4 := by
  obtain ⟨fam, disj, -⟩ := PacketVBc.exists_family u ℕ Set.infinite_univ
  choose g hg using fun j => copy p (fam j)
  let c (v : V) (i : Vertex u) := code (q v) (dir i)
  let x (v : V) := cell s.meter p (q v)
  have ray (i) : Edge.starVBc T c x (some i) = E T p q (dir i) :=
    congrArg T.phi (funext fun _ => cell_code ..)
  let D : Edge.StarsVBc T u.rbigBc u.ΓBc (Vertex u) := {
    code := c
    x := x
    center _ _ := cell_center ..
    gaussian v := by simpa only [u.rbig_PBc] using cell_law s.meter p (q v) s.normalized
    diff v := cell_diff s.meter p (q v) s.normalized
    radius i := by rw [ray,u.rbig_PBc]; exact radius T p q i
    bits j := (fam j).bits
    disj := fun _ _ hij => Finset.disjoint_coe.mpr (disj hij)
    copy := g
    ch j v k := (copy_cell (hg j) s.meter (q v) k).symm ▸ cell_ch _ (fam j) _ _
  }
  have := Thermal.packing.{1}
  have hg : u.gBc ≤ u.rbigBc.P := u.gpBc.trans_eq u.rbig_PBc.symm
  have hL : Real.log (Fintype.card (Vertex u)) ∈ Set.Icc (u.rbigBc.P^95) (u.rbigBc.P^105) := by
    rw [u.rbig_PBc]
    exact log_card
  obtain ⟨i,j,hij,h⟩ := D.collision Thermal.packing hg hL
  rw [u.rbig_PBc] at h
  exact ⟨_, edge hij, digit_small T p q i j (by rw [← ray, ← ray]; exact h)⟩

end EdgeVBc

instance edgeCollisionVBc : EdgeCollisionVBc where
  digit_eq T _ q p := EdgeVBc.invariant T p q
  collision T _ q p := EdgeVBc.collide T p q

end OAI.NumberTheory.RFS
end
