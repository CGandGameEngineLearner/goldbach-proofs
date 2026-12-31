import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part012
-- SPDX-License-Identifier: Apache-2.0

-- Packet
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Packet.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS

structure PacketVBc (u : ParamV) where
  m : Reg (u.BoxBc × u.ΓBc)
  b : Reg (Fin u.r)
  disj : Disjoint m.bits b.bits

namespace PacketVBc
variable {u : ParamV} (p : PacketVBc u)

def tag (q : Fin u.d → u.ΓBc) (e : Fin u.d → ℤ) (w : TapeBits) : u.ΓBc :=
  Conjectures.Bsd.ShaAvArenaV2.tagV q e (p.m w).1 (p.m w).2 (p.b w)

def full : Reg ((u.BoxBc × u.ΓBc) × Fin u.r) := p.m.prod p.b p.disj

abbrev bits : Finset ℕ := p.full.bits

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma bits_eq : p.bits = p.m.bits ∪ p.b.bits := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma m_subset : p.m.bits ⊆ p.bits := Finset.subset_union_left

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma b_subset : p.b.bits ⊆ p.bits := Finset.subset_union_right

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma full_apply (w : TapeBits) : p.full w = (p.m w, p.b w) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma tag_dep (q : Fin u.d → u.ΓBc) (e : Fin u.d → ℤ) : DependsOn (p.tag q e) p.bits := by
  intro x y hxy
  have h := p.full.dep hxy
  rw [full_apply, full_apply, Prod.mk.injEq] at h
  rw [tag, tag, h.1, h.2]

def retag (q : Fin u.d → u.ΓBc) (e : Fin u.d → ℤ) :
    ((u.BoxBc × u.ΓBc) × Fin u.r) ≃ u.BoxBc × (u.ΓBc × Fin u.r) where
  toFun r := (r.1.1, Conjectures.Bsd.ShaAvArenaV2.tagV q e r.1.1 r.1.2 r.2, r.2)
  invFun s := ((s.1, s.2.1 - Conjectures.Bsd.ShaAvArenaV2.tagV q e s.1 0 s.2.2), s.2.2)
  left_inv := by intro r; simp [Conjectures.Bsd.ShaAvArenaV2.tagV]
  right_inv := by intro s; simp [Conjectures.Bsd.ShaAvArenaV2.tagV]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma balanced_retag (q : Fin u.d → u.ΓBc) (e : Fin u.d → ℤ) :
    Balanced (fun w => ((p.m w).1, p.tag q e w, p.b w)) :=
  p.full.balanced.equiv (retag q e)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma balanced_tag (q : Fin u.d → u.ΓBc) (e : Fin u.d → ℤ) : Balanced (p.tag q e) :=
  (p.balanced_retag q e).snd.fst

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma exists_subset (u : ParamV) {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : PacketVBc u, ↑p.bits ⊆ I := by
  obtain ⟨b, hb⟩ := Reg.exists_subset ((Nat.card_fin u.r).trans u.r_eqBc) hI
  have hm : ∃ n : ℕ, Nat.card (u.BoxBc × u.ΓBc) = 2 ^ n := by
    rw [Nat.card_prod, u.card_ΓBc, ParamV.BoxBc, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      u.D_dyadicBc, u.W_dyadicBc, ← pow_mul, ← pow_mul, ← pow_add]
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := Reg.exists_subset hm.choose_spec (hI.sdiff b.bits.finite_toSet)
  refine ⟨⟨m, b, Finset.disjoint_left.mpr (fun _ hi => (hm hi).2)⟩, ?_⟩
  rw [bits_eq, Finset.coe_union]
  exact Set.union_subset (hm.trans Set.sdiff_subset) hb

instance avBc013Line91 : Nonempty (PacketVBc u) := ⟨(exists_subset u Set.infinite_univ).choose⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma exists_family (u : ParamV) (ι : Type*) [Countable ι] {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : ι → PacketVBc u, Pairwise (fun i j => Disjoint (p i).bits (p j).bits) ∧
      ∀ i, ↑(p i).bits ⊆ I := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι × ℕ)
  let f (i : ι) (n : ℕ) := ((hI.natEmbedding I) (e (i, n))).1
  have inj {i j : ι} {n m} (h : f i n = f j m) : i = j ∧ n = m :=
    Prod.mk.inj <| he <| (hI.natEmbedding I).injective <| Subtype.ext h
  choose p hp using fun (i : ι) => exists_subset u (Set.infinite_range_of_injective
    (f := f i) (fun _ _ h => (inj h).2))
  refine ⟨p, ?_, fun i => (hp i).trans ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n, rfl⟩ := hp i hx
    obtain ⟨m, h⟩ := hp j hx'
    exact hij (inj h.symm).1
  · rintro _ ⟨_, rfl⟩
    exact Subtype.property _

end PacketVBc
end OAI.NumberTheory.RFS
end
end

-- Interface
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Interface.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops

def TensorModel.digitVBc  {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.ΓBc)
    (p : PacketVBc u) (e : Fin u.d → ℤ) : ℝ :=
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)

class EdgeCollisionVBc : Prop where
  digit_eq  {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.ΓBc)
      (p p' : PacketVBc u) (e : Fin u.d → ℤ) :
    T.digitVBc q p e = T.digitVBc q p' e
  collision  {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Site w B} (T : TensorModel s) {u : ParamV} (q : V → Fin u.d → u.ΓBc) (p : PacketVBc u) :
    ∃ e : Fin u.d → ℤ, IsEdgeV e ∧ |T.digitVBc q p e| ≤ 1 / u.P ^ 4

end OAI.NumberTheory.RFS
end
end

-- Rays
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Rays.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS.EdgeVBc

open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory

abbrev Dir (u : ParamV) := Fin u.d → ℤ
abbrev Key (u : ParamV) := Fin u.d → u.ΓBc

variable {u : ParamV} {X : Type*} [Flags X]
  (m : Meter X) (p : PacketVBc u) (q : Key u) (e : Dir u)

def joint (w : TapeBits) := (p.tag q e w, p.b w)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma balanced : Balanced (joint p q e) := (p.balanced_retag q e).snd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma joint_dep : DependsOn (joint p q e) p.bits :=
  (p.tag_dep q e).prod (p.b.dep.mono p.b_subset)

def code : u.ΓBc := ∑ i, e i • q i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma tag_code (w) :
    p.tag q e w = p.tag q 0 w + (p.b w : ℤ) • code q e := by
  simp only [PacketVBc.tag, tagV, Pi.zero_apply, mul_zero, add_zero, add_smul, mul_smul,
    Finset.sum_add_distrib, code, Finset.smul_sum]
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma tag_base : DependsOn (p.tag q 0) p.m.bits := by
  intro x y h
  simp [PacketVBc.tag, tagV, p.m.dep h]

def root := m.f u.rbaseBc (joint p q 0)

def point := m.f u.rbaseBc (p.tag q e)

def bit := m.f u.rbaseBc p.b

def cell : Option u.ΓBc → X
  | none => root m p q
  | some c => point m p q (Function.invFun (code q) c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma point_ch : m.Ch p.bits (point m p q e) :=
  m.ch_f u.rbaseBc (p.balanced_tag q e) (p.tag_dep q e)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma base_ch : m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u.rbaseBc (p.balanced_tag q 0) (tag_base p q)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma bit_ch : m.Ch p.b.bits (bit m p) :=
  m.ch_f u.rbaseBc p.b.balanced p.b.dep

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma cell_ch : ∀ c, m.Ch p.bits (cell m p q c)
  | none => m.ch_f u.rbaseBc (balanced ..) (joint_dep ..)
  | some _ => point_ch ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma cell_center (c) : len (cell m p q c) = 0 := by
  cases c <;> exact m.len_f ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma cell_code : cell m p q (some (code q e)) = point m p q e := by
  rw [cell, point, point]
  refine congrArg (m.f u.rbaseBc) (funext fun w => ?_)
  rw [tag_code _ _ e, tag_code, Function.apply_invFun_apply (f := code q)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma split : root m p q = cadd (point m p q e) (bit m p) := by
  have eq := m.f_congr u.rbaseBc (balanced p q 0) (balanced p q e) (fun x y => by
    rw [joint, joint, joint, joint, tag_code p q e x, tag_code p q e y]
    simp only [Prod.mk.injEq, and_congr_left_iff]
    intro h; rw [h, add_left_inj])
  exact eq.trans (m.f_prod u.rbaseBc (balanced ..))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma bit_size (hn : rate X = 1) : size (bit m p) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit, m.size_f_sq u.rbaseBc p.b.balanced, hn, one_mul, one_pow, Nat.card_fin, u.rbase_hBc]
  exact div_self u.h_posBc.ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma bit_law (hn : rate X = 1) : displ 0 (bit m p) = gaussianReal 0 1 := by
  rw [bit, m.law_f u.rbaseBc p.b.balanced, hn, ENNReal.ofReal_one, one_smul, Nat.card_fin,
    u.rbase_hBc, show Real.log u.r = u.h from rfl, div_self u.h_posBc.ne', Real.toNNReal_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma cell_law (hn : rate X = 1) (c) :
    ∃ V : NNReal, (V:ℝ) ≤ u.P ∧ displ 0 (cell m p q c) = gaussianReal 0 V := by
  cases c with
  | some _ =>
    rw [cell, point, m.law_f u.rbaseBc (p.balanced_tag ..), hn, ENNReal.ofReal_one, one_smul]
    rw [u.rbase_hBc]
    refine ⟨_, ?_, rfl⟩
    change ((u.gBc/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (div_nonneg u.g_posBc.le u.h_posBc.le)]
    exact u.div_gBc
  | none =>
    rw [cell, root, m.law_f u.rbaseBc (balanced ..), hn, ENNReal.ofReal_one, one_smul, Nat.card_prod,
      Nat.card_fin, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := u.ΓBc)).ne')
        (by exact_mod_cast u.r_posBc.ne')]
    rw [u.rbase_hBc]
    refine ⟨_, ?_, rfl⟩
    change (((u.gBc + u.h)/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (div_nonneg (add_pos u.g_posBc u.h_posBc).le u.h_posBc.le)]
    exact u.div_ghBc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma point_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) :
    displ (root m p q) (point m p q e) = gaussianReal 0 1 := by
  rw [← displ_rev, split m p q e, Edge.displ_add_left, bit_law _ _ hn,
    gaussianReal_map_neg, neg_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma cell_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) (c) :
    displ (cell m p q none) (cell m p q (some c)) = gaussianReal 0 1 :=
  point_diff m p q _ hn

end OAI.NumberTheory.RFS.EdgeVBc
end
end
