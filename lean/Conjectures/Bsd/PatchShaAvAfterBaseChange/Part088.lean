import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part078
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part013
-- SPDX-License-Identifier: Apache-2.0

-- Code
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Code.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

structure CodeVBc (u : ParamV) (k : ℕ) where
  τ : Fin k → u.ΓBc
  encode : (Fin k → Fin u.r) ≃ u.ΓBc
  eq (b) : encode b = ∑ i, ((b i : Fin u.r) : ℕ) • τ i

variable {u : ParamV} {n k : ℕ}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private theorem place_valuesV (u : ParamV) {m : ℕ} (h : u.D = u.r ^ m) :
    Nonempty (CodeVBc u (m * (2 * u.dim))) := by
  let p (i : Fin m) : ZMod u.D := (u.r : ZMod u.D) ^ i.val
  let e₀ : Fin u.D ≃ ZMod u.D :=
    ⟨fun i => (i.val : ZMod u.D), fun z => ⟨z.val, z.val_lt⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩
  let e : (Fin m → Fin u.r) ≃ ZMod u.D :=
    finFunctionFinEquiv.trans ((finCongr h.symm).trans e₀)
  have e_apply (b) : e b = ∑ i, ((b i : Fin u.r) : ℕ) • p i := by
    change ((finFunctionFinEquiv b).val : ZMod u.D) = _
    rw [finFunctionFinEquiv_apply]
    simp [p, nsmul_eq_mul]

  let f : Fin (2 * u.dim) × Fin m ≃ Fin (m * (2 * u.dim)) :=
    (Equiv.prodComm _ _).trans finProdFinEquiv
  let value (i : Fin (2 * u.dim) × Fin m) : u.ΓBc :=
    fun j => if i.1 = j then p i.2 else 0
  refine ⟨⟨value ∘ f.symm,
    ((Equiv.arrowCongr f.symm (Equiv.refl _)).trans (Equiv.curry ..)).trans
      (Equiv.piCongrRight fun _ => e), fun b => ?_⟩⟩
  rw [← Equiv.sum_comp f, Fintype.sum_prod_type]
  funext j
  change e (fun i => b (f (j, i))) = _
  simp [e_apply, value, Finset.sum_apply]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem exists_dimensions_codeVBc (u : ParamV) :
    ∃ n k, DimensionsVBc u n k ∧ Nonempty (CodeVBc u k) :=
  ⟨u.Y ^ 40, u.stepsBc, ⟨Nat.cast_pow .., rfl⟩, place_valuesV u u.D_eqBc⟩

namespace CodeVBc
variable (c : CodeVBc u k)

def partialSum (t : Fin (k+1)) (b : Fin k → Fin u.r) : u.ΓBc :=
  ∑ i, if i.castSucc < t then (b i).val • c.τ i else 0

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
@[simp] theorem partialSum_zero (b) : c.partialSum 0 b = 0 := by
  simp [partialSum]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
@[simp] theorem partialSum_last (b) : c.partialSum (Fin.last k) b = c.encode b := by
  simp [partialSum, c.eq]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem partialSum_succ (j : Fin k) (b) :
    c.partialSum j.succ b = c.partialSum j.castSucc b + (b j).val • c.τ j := by
  rw [← sub_eq_iff_eq_add', partialSum, partialSum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single j]
  · simp
  · intro i h
    have hj : i.castSucc < j.succ ↔ i.castSucc < j.castSucc := by
      have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
      change i.val < j.val+1 ↔ i.val < j.val
      omega
    simp only [hj, sub_self]

end CodeVBc
end Assembly
end OAI.NumberTheory.RFS
end
end

-- Rounds
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Rounds.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}

def locsVBc (m : WordVBc u n k) (step : Step n k) : u.BoxBc × u.ΓBc := (m step).1

def digitsVBc (m : WordVBc u n k) (j : Fin n) (i : Fin k) := (m (j,i)).2

namespace CodeVBc
variable (c : CodeVBc u k) (l : LayoutVBc u (WordVBc u n k))

abbrev Pref (u : ParamV) (n k : ℕ) (j : Fin (n+1)) :=
  (Step n k → u.BoxBc × u.ΓBc) × (Fin j.val → u.ΓBc)

def pref (j : Fin (n+1)) (m : WordVBc u n k) : Pref u n k j :=
  (locsVBc m, fun a => c.encode (digitsVBc m (a.castLE (Nat.le_of_lt_succ j.isLt))))

def fullEquiv : WordVBc u n k ≃ Pref u n k (Fin.last n) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
  Equiv.prodCongr (Equiv.refl _) <|
  (Equiv.curry ..).trans (Equiv.piCongrRight fun _ => c.encode)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem pref_last (m : WordVBc u n k) : c.pref (Fin.last n) m = c.fullEquiv m := rfl

def split (u : ParamV) (k : ℕ) (j : Fin n) :
    Pref u n k j.succ ≃ Pref u n k j.castSucc × u.ΓBc :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Fin.snocEquiv (fun _ : Fin (j.val+1) => u.ΓBc)).symm.trans (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem pref_zero_iff (m m' : WordVBc u n k) :
    c.pref 0 m = c.pref 0 m' ↔ locsVBc m = locsVBc m' :=
  ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (show (_ : Fin 0 → _) = _
    from funext fun i => Fin.elim0 i)⟩

def r (j : Fin (n+1)) := c.pref j ∘ l.mark

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem dep_r (j) : DependsOn (c.r l j) l.mark.bits := l.mark.dep.map (c.pref j)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem balanced_r (j) : Balanced (c.r l j) := by
  induction j using Fin.reverseInduction with
  | last => exact l.mark.balanced.equiv c.fullEquiv
  | cast j ih => exact (ih.equiv (split u k j)).fst

def tRead (j) (w : TapeBits) := (c.r l j w, l.y w)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem balanced_t (j) : Balanced (c.tRead l j) :=
  (c.balanced_r l j).prod l.y.balanced (c.dep_r l j) l.y.dep
    (Finset.disjoint_coe.mpr l.disj.symm)

def minus (j : Fin n) (i : Fin (k+1)) (w : TapeBits) :=
  l.y w - c.partialSum i (digitsVBc (l.mark w) j)

def midRead (j : Fin n) (i) (w : TapeBits) := (c.r l j.castSucc w, c.minus l j i w)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem mid_zero (j) : c.midRead l j 0 = c.tRead l j.castSucc := by
  funext w
  simp [midRead, minus, tRead]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem balanced_mid (j i) : Balanced (c.midRead l j i) := by
  let g := l.shift (fun m => c.partialSum i (digitsVBc m j))
  have e : c.midRead l j i = fun w => c.tRead l j.castSucc (g w) := by
    funext w
    simp [midRead, minus, tRead, g, r]
  rw [e]
  exact (c.balanced_t l _).gate g

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem balanced_minus (j i) : Balanced (c.minus l j i) :=
  (c.balanced_mid l j i).snd

private def redistribute (u : ParamV) (k : ℕ) (j : Fin n) :
    (Pref u n k j.succ × u.ΓBc) ≃ (Pref u n k j.castSucc × u.ΓBc) × u.ΓBc :=
  (Equiv.prodCongr (split u k j) (Equiv.refl _)).trans {
    toFun := fun ((p,b),y) => ((p,y-b),y)
    invFun := fun ((p,z),y) => ((p,y-z),y)
    left_inv := by simp [Function.LeftInverse]
    right_inv := by simp [Function.RightInverse, Function.LeftInverse]
  }

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem renewal (j : Fin n) :
    ∃ e : (Pref u n k j.succ × u.ΓBc) ≃ (Pref u n k j.castSucc × u.ΓBc) × u.ΓBc,
    ∀ w, e (c.tRead l j.succ w) = (c.midRead l j (Fin.last k) w, l.y w) := by
  refine ⟨redistribute u k j, fun w => ?_⟩
  rw [midRead, minus, partialSum_last]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem fixed_r (j i b g) (hg : g ∈ movesVBc l c.τ (j,i) b) (w) :
    c.r l j.castSucc (g w) = c.r l j.castSucc w := by
  obtain ⟨f,rfl⟩ := hg
  simp [r]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem step_mid (j i b g) (hg : g ∈ movesVBc l c.τ (j,i) b) (x y) :
    c.midRead l j (side i b) x = c.midRead l j (side i b) y ↔
      c.midRead l j i.castSucc (g x) = c.midRead l j i.castSucc (g y) := by
  simp_rw [midRead, c.fixed_r l j i b g hg, Prod.mk.injEq]
  apply and_congr_right
  intro h
  have e : locsVBc (l.mark x) = locsVBc (l.mark y) := congrArg Prod.fst h
  obtain ⟨f, rfl⟩ := hg

  have shift (w) :
      c.minus l j i.castSucc (l.shift (offsetVBc c.τ (j,i) b f) w) =
        c.minus l j (side i b) w - f (locsVBc (l.mark w) (j,i)).1 := by
    cases b <;>
      simp [minus, offsetVBc, locsVBc, partialSum_succ, digitsVBc] <;> abel
  rw [shift, shift, e, sub_left_inj]

end CodeVBc
end Assembly
end OAI.NumberTheory.RFS
end
end

-- Batch
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Batch.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}

structure BatchVBc (u : ParamV) (n k : ℕ) where
  packet : Step n k → PacketVBc u
  disj : Pairwise (fun i j => Disjoint (packet i).bits (packet j).bits)
  l : LayoutVBc u (WordVBc u n k)
  mark (x) : l.mark x = fun i => (packet i).full x

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma BatchVBc.exists_batch (u : ParamV) (n k : ℕ) : Nonempty (BatchVBc u n k) := by
  obtain ⟨p,h,-⟩ := PacketVBc.exists_family u (Step n k) infinite_univ
  let r : Reg (WordVBc u n k) := Reg.pi (fun i => (p i).full) h
  have : ∃ a : ℕ, Nat.card u.ΓBc = 2 ^ a := by
    rw [u.card_ΓBc, u.D_dyadicBc, ← pow_mul]; exact ⟨_,rfl⟩
  obtain ⟨y,d⟩ := Reg.exists_disjoint this.choose_spec r.bits
  exact ⟨p, h, ⟨y,r,d⟩, fun _ => rfl⟩

namespace BatchVBc
variable (b : BatchVBc u n k)

abbrev bits (i : Step n k) : Set ℕ := (b.packet i).bits

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma disjoint : Pairwise (fun i j => Disjoint (b.bits i) (b.bits j)) :=
  fun _ _ h => Finset.disjoint_coe.mpr (b.disj h)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma tag_eq (q e) :
    tagsVBc q e ∘ b.l.mark = fun x i => (b.packet i).tag q e x := by
  funext x i
  rw [Function.comp_apply, b.mark]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma balanced (q e) : Balanced (tagsVBc q e ∘ b.l.mark) := by
  rw [b.tag_eq]
  exact Balanced.pi (fun _ => PacketVBc.balanced_tag ..) (fun _ => PacketVBc.tag_dep ..) b.disjoint

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma locs_eq (x) : locsVBc (b.l.mark x) = fun i => (b.packet i).m x := by
  rw [b.mark]; rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma m_dep (i) : DependsOn (b.packet i).m (b.bits i) :=
  fun _ _ h => (b.packet i).m.dep (fun _ hj => h _ ((b.packet i).m_subset hj))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma m_bal : Balanced (fun x i => (b.packet i).m x) :=
  Balanced.pi (fun _ => Reg.balanced _) b.m_dep b.disjoint

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma full_bal : Balanced (fun x i => (b.packet i).full x) :=
  Balanced.pi (fun _ => Reg.balanced _) (fun _ => Reg.dep _) b.disjoint

end BatchVBc
end Assembly
end OAI.NumberTheory.RFS
end
end
