import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part009
-- SPDX-License-Identifier: Apache-2.0

-- Act
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.ActData.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC NSA Growth

structure ActDataVBc (u : ParamV) extends Spectator where
  K : Amb
  [nf : NumberField K]
  [gal : IsGalois ℚ K]
  arena : ArenaV u K

instance actNumberFieldBc : rankInstanceType (@ActDataVBc.nf) := @ActDataVBc.nf
instance actGaloisBc : rankInstanceType (@ActDataVBc.gal) := @ActDataVBc.gal

abbrev ActDataVBc.script {u : ParamV} (a : ActDataVBc u) : Script where
  K := a.K
  S := a.S
  n := a.n

end OAI.NumberTheory.RFS
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
open OAI.NumberTheory.RFS OAI.NumberTheory.RankCircuits EC NSA Growth
variable {n : (fixed ℕ)}

def kBc (u : ParamV) (n : (fixed ℕ)) (s : ℝ) := dyLen n (s * u.L ^ 2)

def jScaleBc (u : ParamV) (s : ℝ) : u.IndexBc → ℝ
  | none => s * u.L ^ 5
  | some _ => s * u.P ^ C / (u.D : ℝ) ^ 2

def jBc (u : ParamV) (n : (fixed ℕ)) (s : ℝ) (i : u.IndexBc) := dyLen n (u.jScaleBc s i)

variable (u : ParamV) {s : ℝ}

lemma k_sizedBc (hn : (Much 2 1 (n : (fixed ℝ)))) (hs : 0 < s) : Sized n (u.kBc n s) (s * u.L ^ 2) :=
  dyLen_spec hn (mul_pos hs (pow_pos u.L_posBc _))

set_option maxRecDepth 10000 in
lemma j_sizedBc (hn : (Much 2 1 (n : (fixed ℝ)))) (hs : 0 < s) (i : u.IndexBc) :
    Sized n (u.jBc n s i) (u.jScaleBc s i) := by
  apply dyLen_spec hn
  have hL := u.L_posBc
  have hP := u.P_posBc
  have hD := u.D_posBc
  cases i <;> unfold jScaleBc <;> positivity

instance avBc010Line62 : Nonempty (HFin (u.kBc n s)) := (dyLen_powTwo ..).hfin_ne

instance avBc010Line64 (i : u.IndexBc) : Nonempty (HFin (u.jBc n s i)) := (dyLen_powTwo ..).hfin_ne

end Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
end
end

-- Layout
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Layout, ShaAV.SF.Dummy.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
noncomputable section

namespace OAI.NumberTheory.RFS

structure LayoutVBc (u : ParamV) (M : Type) where
  y : Reg u.ΓBc
  mark : Reg M
  disj : Disjoint y.bits mark.bits

namespace LayoutVBc

variable {u : ParamV} {M : Type} (l : LayoutVBc u M)

def bits : Finset ℕ := l.y.bits ∪ l.mark.bits

def shift (f : M → u.ΓBc) : Gate :=
  (l.y.prod l.mark l.disj).gate {
    toFun := fun p => (p.1 - f p.2, p.2)
    invFun := fun p => (p.1 + f p.2, p.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
  }

def perm : Equiv.Perm u.ΓBc →* Gate := l.y.gate

theorem shift_on (f : M → u.ΓBc) : (l.shift f).On l.bits :=
  Reg.gate_on (l.y.prod l.mark l.disj) _

theorem shift_eq (f : M → u.ΓBc) (w : TapeBits) :
    l.shift f w = l.y.put w (l.y w - f (l.mark w)) := by
  rw [shift, Reg.gate_eq, Reg.prod_put, Reg.prod_apply]
  simp

theorem shift_out (f : M → u.ΓBc) (w : TapeBits) {i : ℕ} (hi : i ∉ l.y.bits) :
    l.shift f w i = w i := by rw [shift_eq, Reg.put_out _ _ _ hi]

@[simp] theorem y_shift (f : M → u.ΓBc) (w : TapeBits) :
    l.y (l.shift f w) = l.y w - f (l.mark w) := by rw [shift_eq, Reg.put_apply]

@[simp] theorem mark_shift (f : M → u.ΓBc) (w : TapeBits) :
    l.mark (l.shift f w) = l.mark w := by rw [shift_eq, Reg.put_disjoint _ l.disj.symm]

@[simp] theorem shift_zero : l.shift 0 = 1 :=
  Gate.ext fun _ => by simp [shift_eq]

theorem shift_add (f g : M → u.ΓBc) : l.shift (f + g) = l.shift f * l.shift g :=
  Gate.ext fun w => by
    rw [Gate.mul_apply, shift_eq, shift_eq, y_shift, mark_shift, shift_eq, Reg.put_put,
        sub_sub, Pi.add_apply, add_comm]

theorem shift_neg (f : M → u.ΓBc) : l.shift (-f) = (l.shift f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shift_add, neg_add_cancel, shift_zero])

@[simp] theorem y_inv_shift (f : M → u.ΓBc) (w : TapeBits) :
    l.y ((l.shift f)⁻¹ w) = l.y w + f (l.mark w) := by
  rw [← shift_neg, y_shift, Pi.neg_apply, sub_neg_eq_add]

@[simp] theorem mark_inv_shift (f : M → u.ΓBc) (w : TapeBits) :
    l.mark ((l.shift f)⁻¹ w) = l.mark w := by rw [← shift_neg, mark_shift]

theorem perm_on (g : Equiv.Perm u.ΓBc) : (l.perm g).On l.y.bits := l.y.gate_on g

@[simp] theorem y_perm (g : Equiv.Perm u.ΓBc) (w : TapeBits) :
    l.y (l.perm g w) = g (l.y w) := Reg.gate_apply ..

@[simp] theorem mark_perm (g : Equiv.Perm u.ΓBc) (w : TapeBits) :
    l.mark (l.perm g w) = l.mark w := l.mark.put_disjoint l.disj.symm _ _

@[simp] theorem y_inv_perm (g : Equiv.Perm u.ΓBc) (w : TapeBits) :
    l.y ((l.perm g)⁻¹ w) = g⁻¹ (l.y w) := Reg.gate_inv_apply ..

@[simp] theorem mark_inv_perm (g : Equiv.Perm u.ΓBc) (w : TapeBits) :
    l.mark ((l.perm g)⁻¹ w) = l.mark w := l.mark.put_disjoint l.disj.symm _ _

theorem perm_mul_shift (e : u.ΓBc ≃+ u.ΓBc) (f : M → u.ΓBc) :
    l.perm e.toEquiv * l.shift f = l.shift (e ∘ f) * l.perm e.toEquiv :=
  Gate.ext fun w => by
    rw [Gate.mul_apply, Gate.mul_apply]
    apply l.y.eq_of_eq_and_out
    · rw [y_perm, y_shift, y_shift, y_perm, mark_perm]
      exact map_sub e _ _
    · intro i hi
      rw [(l.perm_on _).out _ hi, l.shift_out _ _ hi, l.shift_out _ _ hi, (l.perm_on _).out _ hi]

end LayoutVBc
end OAI.NumberTheory.RFS

noncomputable section
namespace OAI.NumberTheory.RFS.LayoutVBc

variable {u : ParamV} {M : Type} (l : LayoutVBc u M)

def dummy : Reg u.ΓBc := (Reg.exists_disjoint l.y.card_eq l.bits).choose

lemma dummy_disjoint : Disjoint l.dummy.bits l.bits :=
  (Reg.exists_disjoint l.y.card_eq l.bits).choose_spec

lemma dummy_disjoint_y : Disjoint l.dummy.bits l.y.bits :=
  l.dummy_disjoint.mono_right (Finset.subset_union_left)

lemma dummy_disjoint_mark : Disjoint l.dummy.bits l.mark.bits :=
  l.dummy_disjoint.mono_right (Finset.subset_union_right)

def spare : LayoutVBc u M := ⟨l.dummy, l.mark, l.dummy_disjoint_mark⟩

lemma spare_disjoint_y : Disjoint l.spare.bits l.y.bits :=
  Finset.disjoint_union_left.mpr ⟨l.dummy_disjoint_y, l.disj.symm⟩

def dummyGate : Gate :=
  (l.dummy.prod l.y l.dummy_disjoint_y).gate (Equiv.prodComm _ _)

@[simp] lemma inv_dummyGate : l.dummyGate⁻¹ = l.dummyGate := by
  rw [dummyGate, ← map_inv]; rfl

lemma dummyGate_eq (x : TapeBits) :
    l.dummyGate x = l.dummy.put (l.y.put x (l.dummy x)) (l.y x) := by
  rw [dummyGate, Reg.gate_eq, Reg.prod_put]
  rfl

@[simp] lemma mark_dummyGate (x : TapeBits) : l.mark (l.dummyGate x) = l.mark x := by
  rw [dummyGate_eq, Reg.put_disjoint _ l.dummy_disjoint_mark.symm,
    Reg.put_disjoint _ l.disj.symm]

@[simp] lemma y_dummyGate (x : TapeBits) : l.y (l.dummyGate x) = l.dummy x := by
  rw [dummyGate_eq, Reg.put_disjoint _ l.dummy_disjoint_y.symm, Reg.put_apply]

@[simp] lemma dummy_dummyGate (x : TapeBits) : l.dummy (l.dummyGate x) = l.y x := by
  rw [dummyGate_eq, Reg.put_apply]

lemma dummyGate_out (x : TapeBits) {i} (d : i ∉ l.dummy.bits) (y : i ∉ l.y.bits) :
    l.dummyGate x i = x i := by
  rw [dummyGate_eq, Reg.put_out _ _ _ d, Reg.put_out _ _ _ y]

lemma shift_dummyGate (f : M → u.ΓBc) :
    l.shift f * l.dummyGate = l.dummyGate * l.spare.shift f := by
  refine Gate.ext fun x => (l.dummy.prod l.y l.dummy_disjoint_y).eq_of_eq_and_out ?_ ?_
  · rw [Gate.mul_apply, Gate.mul_apply, Reg.prod_apply, Reg.prod_apply,
      y_shift, y_dummyGate, mark_dummyGate, y_dummyGate, dummy_dummyGate,
      l.shift_eq, Reg.put_disjoint _ l.dummy_disjoint_y, dummy_dummyGate,
      l.spare.shift_eq]
    dsimp only [spare]
    rw [Reg.put_disjoint _ l.dummy_disjoint_y.symm, Reg.put_apply]
  · intro i hi
    rw [Reg.prod_bits, Finset.mem_union, not_or] at hi
    rw [Gate.mul_apply, Gate.mul_apply, l.shift_out f _ hi.2,
      dummyGate_out _ _ hi.1 hi.2, dummyGate_out _ _ hi.1 hi.2,
      l.spare.shift_out f _ hi.1]

end OAI.NumberTheory.RFS.LayoutVBc
end
end
end

-- Snap
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Snap.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor)
noncomputable section

namespace OAI.NumberTheory.RFS.Photon

open OAI.NumberTheory.RankCircuits

variable {dim m d D : ℕ} [NeZero m] [NeZero d] [NeZero D]

theorem coord_incVBc (h : m ∣ d) (x : GridV dim m) :
    GridV.ofCoord.symm (GridV.inc h x) =
      fun i => incZ h (GridV.ofCoord.symm x i) := by
  obtain ⟨p, rfl⟩ := GridV.ofCoord.surjective x
  rw [GridV.ofCoord.symm_apply_apply, AddEquiv.symm_apply_eq]
  apply Subtype.ext
  funext i
  simp [incZ_circle, GridV.coe_incBc, GridV.coord_valBc]

def snapVBc (h : m ∣ d) (x : GridV dim d) : GridV dim m :=
  GridV.ofCoord (fun i => head h (GridV.ofCoord.symm x i))

@[simp] lemma snap_zeroVBc (h : m ∣ d) : snapVBc (dim := dim) h 0 = 0 := by
  simp [snapVBc, head, funext_iff]

lemma snap_addVBc (h : m ∣ d) (x : GridV dim d) (y : GridV dim m) :
    snapVBc h (x + GridV.inc h y) = snapVBc h x + y := by
  apply GridV.ofCoord.symm.injective
  funext i
  simp [snapVBc, coord_incVBc, head_add]

@[simp] lemma snap_incVBc (h : m ∣ d) (y : GridV dim m) : snapVBc h (GridV.inc h y) = y := by
  simpa using snap_addVBc h 0 y

@[simp] lemma snap_selfVBc (x : GridV dim m) : snapVBc (dvd_refl m) x = x :=
  snap_incVBc (dvd_refl m) x

lemma snap_snapVBc (h : m ∣ d) (g : d ∣ D) (x : GridV dim D) :
    snapVBc h (snapVBc g x) = snapVBc (h.trans g) x := by simp [snapVBc, head_head]

lemma snap_eqVBc (h : m ∣ d) (x y : GridV dim d) :
    snapVBc h x = snapVBc h y ↔
      ∀ i, (GridV.ofCoord.symm x i).val / (d/m) = (GridV.ofCoord.symm y i).val / (d/m) := by
  simp only [snapVBc, EmbeddingLike.apply_eq_iff_eq, funext_iff]
  simp only [← head_val h, (ZMod.val_injective m).eq_iff]

private lemma norm_circleV (z : ZMod d) :
    ‖ZMod.toAddCircle z‖ = (z.valMinAbs.natAbs : ℝ) / d := by
  have h : z.valMinAbs.natAbs * 2 ≤ d :=
    (Nat.le_div_iff_mul_le (by decide)).mp (ZMod.natAbs_valMinAbs_le z)
  have h' : |(z.valMinAbs:ℝ)| * 2 ≤ d := by
    simpa using Nat.cast_le (α := ℝ) |>.mpr h
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  conv_lhs => rw [← ZMod.coe_valMinAbs z, ZMod.toAddCircle_intCast]
  rw [(AddCircle.norm_coe_eq_abs_iff _ (by norm_num)).mpr ?_]
  · simp [abs_div, abs_of_pos hd]
  · rw [abs_div, abs_of_pos hd, abs_one, div_le_div_iff₀ hd (by norm_num), one_mul]
    exact h'

lemma close_iffVBc (x y : GridV dim d) (r : ℕ) :
    d * dist (x : Xtor dim) (y : Xtor dim) ≤ (r:ℝ) ↔
      ∀ i, (GridV.ofCoord.symm x i - GridV.ofCoord.symm y i).valMinAbs.natAbs ≤ r := by
  obtain ⟨p,rfl⟩ := GridV.ofCoord.surjective x
  obtain ⟨q,rfl⟩ := GridV.ofCoord.surjective y
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [mul_comm, ← le_div_iff₀ hd, dist_pi_le_iff (by positivity)]
  simp only [GridV.coord_valBc, AddEquiv.symm_apply_apply, dist_eq_norm, ← map_sub,
    norm_circleV, div_le_div_iff_of_pos_right hd, Nat.cast_le]

lemma snap_closeVBc {h : m ∣ d} {x y : GridV dim d} (he : snapVBc h x = snapVBc h y) :
    dist (x : Xtor dim) (y : Xtor dim) ≤ 1 / m := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have e := (snap_eqVBc ..).mp he
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [← mul_le_mul_iff_right₀ hd, mul_one_div, ← Nat.cast_div h
    (by exact_mod_cast NeZero.ne m), close_iffVBc]
  exact fun i => Glaze.span_div hp (e i).symm

lemma snap_distVBc (h : m ∣ d) (x : GridV dim d) :
    dist (x : Xtor dim) (snapVBc h x) ≤ 1 / m := by
  rw [← GridV.coe_incBc h]
  exact snap_closeVBc (snap_incVBc h (snapVBc h x)).symm

open Finset Classical

def slabVBc (s : Finset (ZMod d)) (i : Fin (2*dim)) :=
  Fintype.piFinset fun j => if i = j then s else univ

lemma card_slabVBc (s : Finset (ZMod d)) (i : Fin (2*dim)) :
    d * (slabVBc s i).card = d ^ (2*dim) * s.card := by
  rw [slabVBc, Fintype.card_piFinset]
  have eqn (x : ℕ) : (∏ j, (if i = j then x else 1)) = x := by
    simp
  conv_lhs => lhs; rw [← eqn d]
  conv_rhs =>
    rhs; rw [← eqn s.card]
  rw [show d ^ (2*dim) = ∏ _ : Fin (2*dim), d by simp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h, ZMod.card]

def edgeVBc (_h : m ∣ d) (r : ℝ) : Finset (GridV dim d) :=
  let s := Glaze.strip d (d/m) ⌈d*r⌉₊
  (univ.biUnion (slabVBc s)).map GridV.ofCoord.toEquiv.toEmbedding

lemma agree_off_edgeVBc (h : m ∣ d) (x y : GridV dim d) (r : ℝ) (hx : x ∉ edgeVBc h r)
    (hxy : dist (x : Xtor dim) (y : Xtor dim) ≤ r) : snapVBc h x = snapVBc h y := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hxy' : d * dist (y : Xtor dim) (x : Xtor dim) ≤ (⌈d*r⌉₊ : ℝ) := by
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans (Nat.le_ceil _)
  rw [close_iffVBc] at hxy'
  rw [snap_eqVBc]
  intro i
  refine (Glaze.peel hp ?_ (hxy' i)).symm
  intro hi
  apply hx
  unfold edgeVBc
  refine mem_map.mpr ⟨GridV.ofCoord.symm x, ?_, GridV.ofCoord.apply_symm_apply x⟩
  refine mem_biUnion.mpr ⟨i, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  by_cases e : i = j
  · subst j; simpa
  · simp [e]

lemma edge_cardVBc (h : m ∣ d) (r : ℝ) (hr : 0 ≤ r) :
    ((edgeVBc (dim := dim) h r).card : ℝ) ≤
      Nat.card (GridV dim d) * (18 * dim * m * (r + 1/d)) := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hs := Glaze.strip_count (m := d) (d/m) ⌈d*r⌉₊
  rw [show d / (d/m) = m from Nat.div_eq_of_eq_mul_right hp (Nat.div_mul_cancel h).symm] at hs
  have he : d * (edgeVBc (dim := dim) h r).card ≤
      (2*dim) * (d^(2*dim) * ((m+2)*(2*⌈d*r⌉₊ + 1))) := by
    rw [edgeVBc, card_map]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simp_rw [card_slabVBc]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    gcongr
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [Nat.card_eq_fintype_card, GridV.cardBc, Nat.cast_pow]
  rw [← mul_le_mul_iff_right₀ hd]
  calc
    _ ≤ (2*dim:ℝ) * ((d:ℝ)^(2*dim) * ((m+2)*(2*(⌈d*r⌉₊ : ℝ) + 1))) := by exact_mod_cast he
    _ ≤ (2*dim:ℝ) * ((d:ℝ)^(2*dim) * (3*m*(3*(d*r+1)))) := by
      gcongr
      · linarith
      · linarith [mul_nonneg hd.le hr, Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ)*r by positivity)]
    _ = _ := by field_simp; ring

lemma agree_via_snapVBc (h : m ∣ d) (g : d ∣ D) (x y : GridV dim D) (r : ℝ)
    (hx : snapVBc g x ∉ edgeVBc h (r + 2/d)) (hxy : dist (x : Xtor dim) (y : Xtor dim) ≤ r) :
    snapVBc (h.trans g) x = snapVBc (h.trans g) y := by
  rw [← snap_snapVBc h g x, ← snap_snapVBc h g y]
  apply agree_off_edgeVBc _ _ _ _ hx
  apply (dist_triangle4 _ (x : Xtor dim) (y : Xtor dim) _).trans
  rw [dist_comm _ (x : Xtor dim)]
  rw [show r + 2/(d:ℝ) = 1/d + r + 1/d by ring]
  exact add_le_add (add_le_add (snap_distVBc g x) hxy) (snap_distVBc g y)

end OAI.NumberTheory.RFS.Photon
end
end
