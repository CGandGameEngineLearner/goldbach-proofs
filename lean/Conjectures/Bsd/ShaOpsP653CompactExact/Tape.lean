import Mathlib
import Conjectures.Bsd.ClosureShaOpsExactSupportsV2

/-
Adapted from OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness
Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
Sources in that directory
  Tape/Delay.lean
  Tape/History.lean
Changes for p653
Use the imported delay and history structures, weighted place function
and the existing rank topology API.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Filter Topology Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Set

namespace Delay
variable {L : Type*} [RankLat L]
namespace Good

variable {D : Delay L} (h : D.Good) {X Y : L} {s t : ℝ}

theorem le_leader (hX : D.Opt s X) : X ≤ D.leader s :=
  le_sSup (s := {Z | D.Opt s Z}) hX

include h

theorem gap_le (hX : D.Small X) (hY : D.Small Y) (s t : ℝ) :
    (t - s) * gap X Y ≤
      D.value s - (D.deg X + s * len X) + (D.value t - (D.deg Y + t * len Y)) := by
  rw [gap]
  linear_combination h.super hX hY + h.bound (h.inf hX hY) s + h.bound (h.sup hX hY) t
    - t * len_val X Y

theorem opt_mono (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y := by
  have q := h.gap_le hX.1 hY.1 s t
  rw [hX.2,hY.2,sub_self,sub_self,add_zero] at q
  exact le_of_gap (nonpos_of_mul_nonpos_right q (sub_pos.mpr hlt))

theorem right_limit {f : ℝ → L} (hf : ∀ t, s < t → D.Opt t (f t)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s)) := by
  let X := ⨅ t : Ioi s, f t
  have hm : Monotone fun t : Ioi s => f t := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hl
    · exact le_refl _
    exact h.opt_mono (hf a a.property) (hf b b.property) hl
  have hlim : Tendsto f (𝓝[>] s) (𝓝 X) := by
    rw [← map_coe_Ioi_atBot, tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  have hX : D.Opt s X := by
    obtain ⟨Y, hY⟩ := h.attain s
    have hr : Tendsto (fun t => t) (𝓝[>] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hbound := h.closed.mem_of_tendsto
      (hlim.prodMk_nhds
        (((tendsto_const_nhds (x := D.deg Y)).add (hr.mul_const (len Y))).sub
          (hr.mul (tendsto_len hlim)))) (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact ⟨(hf _ ht).1,
              sub_le_iff_le_add.mpr ((h.bound hY.1 t).trans_eq (hf _ ht).2.symm)⟩)
    exact ⟨hbound.1, le_antisymm (h.bound hbound.1 s)
      (hY.2 ▸ sub_le_iff_le_add.mp hbound.2)⟩
  have he : D.leader s = X :=
    le_antisymm
      (sSup_le fun _ hY => le_iInf fun t => h.opt_mono hY (hf _ t.property) t.property)
      (le_leader hX)
  rw [he]
  exact ⟨hX, hlim⟩

theorem opt_leader (s : ℝ) : D.Opt s (D.leader s) := by
  choose f hf using h.attain
  exact (h.right_limit (s := s) fun t _ => hf t).1

theorem mono : Monotone D.leader := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hl
  · exact le_refl _
  exact h.opt_mono (h.opt_leader _) (h.opt_leader _) hl

theorem right (s : ℝ) : Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (h.right_limit fun t _ => h.opt_leader t).2

theorem countable : Set.Countable {s | ¬ ContinuousAt D.leader s} := by
  have h' : Monotone (len ∘ D.leader) := len_mono.comp h.mono
  refine h'.countable_not_continuousAt.mono fun s hs => ?_
  intro hcont
  apply hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp hcont.tendsto).congr'
    (.of_forall fun t => ?_)
  change dist _ _ = dist _ _
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h' hst)), dist_comm,
      dist_rank_of_le (h.mono hst)]
    rfl
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h' hts)),
      dist_rank_of_le (h.mono hts)]
    rfl

theorem eq_of_continuousAt (hs : ContinuousAt D.leader s) (hX : D.Opt s X) :
    X = D.leader s := by
  refine le_antisymm (le_leader hX) ?_
  apply le_of_tendsto (hs.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.opt_mono (h.opt_leader _) hX ht

theorem stable (hs : ContinuousAt D.leader s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X, D.Small X → D.value s - (D.deg X + s * len X) < δ →
      dist X (D.leader s) < ε := by
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨a, ha, ha'⟩ : ∃ a < s, dist (D.leader a) (D.leader s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Iio s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  obtain ⟨b, hb, hb'⟩ : ∃ b > s, dist (D.leader b) (D.leader s) < ε / 4 :=
    ((eventually_mem_nhdsWithin (s := Ioi s)).and
      ((Metric.tendsto_nhds.mp hs.continuousWithinAt) _ hε')).exists
  refine ⟨min ((s-a) * (ε / 4)) ((b-s) * (ε / 4)), lt_min
    (mul_pos (sub_pos.mpr ha) hε') (mul_pos (sub_pos.mpr hb) hε'), ?_⟩
  intro X hX hdef
  have hl := h.gap_le (h.opt_leader a).1 hX a s
  have hr := h.gap_le hX (h.opt_leader b).1 s b
  rw [(h.opt_leader a).2, sub_self, zero_add] at hl
  rw [(h.opt_leader b).2, sub_self, add_zero] at hr
  have hl' := (mul_lt_mul_iff_right₀ (sub_pos.mpr ha)).mp (hl.trans_lt (lt_min_iff.mp hdef).1)
  have hr' := (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp (hr.trans_lt (lt_min_iff.mp hdef).2)
  rw [dist_comm, dist_eq_d1] at ha'
  rw [dist_eq_d1] at hb'
  rw [dist_eq_d1, d1]
  linear_combination gap_triangle X (D.leader b) (D.leader s) +
    gap_triangle (D.leader s) (D.leader a) X + hl' + hr' +
    ((gap_le_d1 ..).trans_lt ha') + ((gap_le_d1 ..).trans_lt hb')

end Good
end Delay
variable {K : Type} [Field K] {L M N : Type*}

namespace Move

def cost (m : Move K L) : ℝ := VPlaceWeight m.v.2 * m.d

theorem cost_nonneg [NumberField K] (m : Move K L) : 0 ≤ m.cost :=
  mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg

def map (f : L → M) (m : Move K L) : Move K M :=
  { m with X := f m.X }

@[simp] theorem map_v (f : L → M) (m : Move K L) : (m.map f).v = m.v := rfl

@[simp] theorem map_d (f : L → M) (m : Move K L) : (m.map f).d = m.d := rfl

@[simp] theorem map_X (f : L → M) (m : Move K L) : (m.map f).X = f m.X := rfl

@[simp] theorem cost_map (f : L → M) (m : Move K L) : (m.map f).cost = m.cost := rfl

end Move

namespace History

@[simp] theorem instCut_nil (f : L → M) : instCut (K := K) f [] = [] := rfl

@[simp] theorem instCut_cons (f : L → M) (m : Move K L) (B : History K L) :
    instCut f (m :: B) = m.map f :: B.instCut f := rfl

@[simp] theorem instCut_append (f : L → M) (B C : History K L) :
    instCut f (B ++ C) = B.instCut f ++ C.instCut f := List.map_append

@[simp] theorem instCut_id (B : History K L) : B.instCut id = B :=
  List.map_id B

theorem instCut_instCut (g : M → N) (f : L → M) (B : History K L) :
    (B.instCut f).instCut g = B.instCut (g ∘ f) :=
  List.map_map

theorem On.imp {P Q : L → Prop} {B : History K L}
    (h : B.On P) (hq : ∀ x, P x → Q x) : B.On Q :=
  fun m hm => hq _ (h m hm)

@[simp] theorem on_nil (P : L → Prop) : On (K := K) P [] := by
  simp [On]

@[simp] theorem on_cons (P : L → Prop) (m : Move K L) (B : History K L) :
    On P (m :: B) ↔ P m.X ∧ B.On P := List.forall_mem_cons

theorem On.head {P : L → Prop} {m : Move K L} {B : History K L}
    (h : On P (m :: B)) : P m.X :=
  ((on_cons ..).mp h).1

theorem On.tail {P : L → Prop} {m : Move K L} {B : History K L}
    (h : On P (m :: B)) : B.On P :=
  ((on_cons ..).mp h).2

theorem On.cons {P : L → Prop} {m : Move K L} {B : History K L}
    (h : B.On P) (hm : P m.X) : On P (m :: B) :=
  (on_cons ..).mpr ⟨hm, h⟩

@[simp] theorem on_append (P : L → Prop) (B C : History K L) :
    On P (B ++ C) ↔ B.On P ∧ C.On P := List.forall_mem_append

@[simp] theorem on_and (P Q : L → Prop) (B : History K L) :
    B.On (fun x => P x ∧ Q x) ↔ B.On P ∧ B.On Q := by simp [On, forall_and]

@[simp] theorem on_instCut (f : L → M) (P : M → Prop) (B : History K L) :
    (B.instCut f).On P ↔ B.On (fun x => P (f x)) := by
  simp [On, instCut]

theorem At.imp {P Q : AllVPlace K → Prop} {B : History K L}
    (h : B.At P) (hq : ∀ x, P x → Q x) : B.At Q :=
  fun m hm => hq _ (h m hm)

@[simp] theorem at_nil (P : AllVPlace K → Prop) : At (L := L) P [] := by
  simp [At]

@[simp] theorem at_cons (P : AllVPlace K → Prop) (m : Move K L) (B : History K L) :
    At P (m :: B) ↔ P m.v ∧ B.At P := List.forall_mem_cons

theorem At.head {P : AllVPlace K → Prop} {m : Move K L} {B : History K L}
    (h : At P (m :: B)) : P m.v :=
  ((at_cons ..).mp h).1

theorem At.tail {P : AllVPlace K → Prop} {m : Move K L} {B : History K L}
    (h : At P (m :: B)) : B.At P :=
  ((at_cons ..).mp h).2

theorem At.cons {P : AllVPlace K → Prop} {m : Move K L} {B : History K L}
    (h : B.At P) (hm : P m.v) : At P (m :: B) :=
  (at_cons ..).mpr ⟨hm, h⟩

@[simp] theorem at_append (P : AllVPlace K → Prop) (B C : History K L) :
    At P (B ++ C) ↔ B.At P ∧ C.At P := List.forall_mem_append

@[simp] theorem at_and (P Q : AllVPlace K → Prop) (B : History K L) :
    B.At (fun x => P x ∧ Q x) ↔ B.At P ∧ B.At Q := by simp [At, forall_and]

@[simp] theorem at_instCut (f : L → M) (P : AllVPlace K → Prop) (B : History K L) :
    (B.instCut f).At P ↔ B.At P := by
  simp [At, instCut]

open Filter in
theorem avoids (B : History K L) :
    ∀ᶠ q in cofinite, B.At (fun v => v.1 ≠ q) := by
  induction B with
  | nil => simp
  | cons m B ih =>
    filter_upwards [ih, eventually_cofinite_ne m.v.1] with q h hq
    exact h.cons hq.symm

def cost (B : History K L) : ℝ :=
  (B.map Move.cost).sum

@[simp] theorem cost_nil : cost ([] : History K L) = 0 := rfl

@[simp] theorem cost_cons (m : Move K L) (B : History K L) :
    cost (m :: B) = m.cost + B.cost := rfl

@[simp] theorem cost_append (B C : History K L) :
    cost (B ++ C) = B.cost + C.cost := by
  simp [cost]

@[simp] theorem cost_instCut (f : L → M) (B : History K L) :
    (B.instCut f).cost = B.cost := by
  simp only [cost, instCut, List.map_map]
  rfl

theorem cost_nonneg [NumberField K] (B : History K L) : 0 ≤ B.cost := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih => exact add_nonneg m.cost_nonneg ih

end History

end Conjectures.Bsd.ShaAvImpossibleV1
end


/-
Adapted from OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness
Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
Sources in that directory
  Bundle/Tower/Part.lean
  Tape/Cuts.lean
  Tape/Loss.lean
  Tape/LossCompare.lean
  Tape/LossAPI.lean
Changes for p653
Adapt lattice modifications to Tape.subPart. Use the fixed Tape.Valid fields
and the imported definition of the weighted degree. Only the required
optimization and comparison statements are retained.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Filter Topology Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Tower.Sub
open Stage Stage.Obj
variable {H : Stage} {M : H.Motion} {T : Tower M}

abbrev part (U : T.Sub) (L K : T.Lat) : T.Lat := Tape.subPart U L K

variable {U V W : T.Sub} {L K : T.Lat}

@[simp] theorem sg_part (U : T.Sub) (L K) :
    (U.part L K).sg = L.sg ⊓ U.sg ⊔ K.sg := rfl

theorem mem_part {x : T} :
    x ∈ U.part L K ↔ ∃ y, (y ∈ L ∧ y ∈ U) ∧ ∃ z ∈ K, y + z = x :=
  AddSubgroup.mem_sup

theorem mem_part_of_mem {x : T} (hl : x ∈ L) (hu : x ∈ U) : x ∈ U.part L K :=
  mem_part.mpr ⟨_, ⟨hl, hu⟩, _, K.zero_mem, add_zero _⟩

theorem le_part (U : T.Sub) (L K) : K ≤ U.part L K :=
  Lat.sg_le_sg.mp le_sup_right

theorem part_le (U : T.Sub) (h : K ≤ L) : U.part L K ≤ L :=
  Lat.sg_le_sg.mp (sup_le inf_le_left h)

theorem part_mono {L' K' : T.Lat} (h : U ≤ V) (hl : L ≤ L') (hk : K ≤ K') :
    U.part L K ≤ V.part L' K' :=
  Lat.sg_le_sg.mp (sup_le_sup (inf_le_inf hl h) hk)

theorem part_down (U : T.Sub) (L K : T.Lat) (s : ℝ) :
    U.part (L.down s) (K.down s) = (U.part L K).down s := by
  apply Lat.ext; intro x
  obtain ⟨x,rfl⟩ := (T.roll s).surjective x
  rw [Lat.roll_mem_down, mem_part, mem_part, (T.roll s).surjective.exists]
  simp_rw [(T.roll s).surjective.exists (p := fun z => z ∈ K.down s ∧ _)]
  simp [← map_add, Lat.roll_mem_down, U.roll_mem]

theorem subLat_part (hu : W ≤ U) (h : K ≤ L) :
    W.subLat (U.part L K) = W.subLat L :=
  le_antisymm (W.subLat_mono (U.part_le h))
    (fun x hl => mem_part_of_mem hl (hu x.property))

theorem idx_part_zero (hu : W ≤ U) (h : K ≤ L) : W.idx L (U.part L K) = 0 := by
  rw [← idx_subLat, subLat_part hu h, Lat.idx_self]

theorem cut_part_top (hu : U ≤ V) (L K) : V.cut (U.part L K) K = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨⟨x,hx⟩,rfl⟩ := (U.part L K).cls_surj K x
  obtain ⟨y,⟨hl,hy⟩,z,hz,rfl⟩ := mem_part.mp hx
  refine mem_cut.mpr ⟨⟨y,mem_part_of_mem hl hy⟩, hu hy, ?_⟩
  rw [eq_comm, Lat.cls_eq_cls]
  simpa

theorem idx_part_gain (hu : U ≤ V) (h : K ≤ L) :
    V.idx (U.part L K) K = U.idx L K := by
  rw [← U.idx_add L (U.part L K), idx_part_zero le_rfl h, zero_add,
    idx_of_le _ (le_part ..), idx_of_le _ (le_part ..), cut_part_top hu, cut_part_top le_rfl]

theorem idx_part (hu : U ≤ V) (h : K ≤ L) :
    V.idx L (U.part L K) = V.idx L K - U.idx L K := by
  rw [← idx_part_gain hu h, eq_sub_iff_add_eq, idx_add]

theorem idx_part_le (hu : W ≤ U) (hv : W ≤ V) (h : K ≤ L) :
    V.idx L (U.part L K) ≤ V.idx L K - W.idx L K := by
  rw [← idx_part hv h]
  exact V.idx_anti_right _ (part_mono hu le_rfl le_rfl)

def move (U : T.Sub) (d : ℝ) (L : T.Lat) : T.Lat := U.part L (L.down d)

variable {d : ℝ}

theorem mem_move {x : T} :
    x ∈ U.move d L ↔ ∃ y, (y ∈ L ∧ y ∈ U) ∧ ∃ z ∈ L.down d, y + z = x :=
  mem_part

theorem mem_move_of_mem {x : T} (hl : x ∈ L) (hu : x ∈ U) : x ∈ U.move d L :=
  mem_part_of_mem hl hu

theorem down_le_move (U : T.Sub) (d) (L : T.Lat) : L.down d ≤ U.move d L :=
  le_part ..

theorem move_le (U : T.Sub) (hd : 0 ≤ d) (L) : U.move d L ≤ L :=
  part_le _ (L.down_le hd)

theorem move_mono (hu : U ≤ V) (d) (hl : L ≤ K) : U.move d L ≤ V.move d K :=
  part_mono hu hl (Lat.down_mono d hl)

theorem move_down (U : T.Sub) (d) (L : T.Lat) (s) :
    U.move d (L.down s) = (U.move d L).down s := by
  rw [move, move, ← part_down, Lat.down_down, Lat.down_down, add_comm]

theorem idx_move (hu : U ≤ V) (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (U.move d L) = (V.rank - U.rank) * d := by
  rw [move, idx_part hu (L.down_le hd), idx_down, idx_down, sub_mul]

theorem idx_move_le (hu : W ≤ U) (hv : W ≤ V) (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (U.move d L) ≤ (V.rank - W.rank) * d := by
  rw [← idx_move hv hd L]
  exact V.idx_anti_right _ (move_mono hu _ le_rfl)

end Tower.Sub

instance validTapeFact {D : Script} [TapeTheory] (S : Square D) : Fact S.tape.Valid :=
  ⟨S.tape_valid⟩

namespace Tape
open Stage.Obj
variable {D : Script} {S : Square D} (t : Tape S)
theorem valid [Fact t.Valid] : t.Valid := Fact.out

variable {X Y : t.Cut} {f g : D.R}

@[simp] theorem lat_nil (v) : t.lat [] v = 0 := rfl

@[simp] theorem loss_nil (v X) : t.loss [] v X = 0 := (t.red v X).idx_self _

@[simp] theorem deg_nil (X) : t.deg [] X = -t.ht X := by simp [deg]

variable {t}

theorem Small.adm (h : t.Small X) : t.Adm X := subset_closure h

theorem Cheap.small (h : t.Cheap X) : t.Small X := h.1

theorem Cheap.adm (h : t.Cheap X) : t.Adm X := h.small.adm

theorem Cheap.ht (h : t.Cheap X) : t.ht X = 0 := h.2

theorem Small.defect_le (h : t.Small X) (w) : w * len X - len (t.sat X w) ≤ t.ht X := by
  obtain ⟨r,hr⟩ := h
  apply le_ciSup (f := fun v => v * len X - len (t.sat X v)) _ w
  exact ⟨r,by rintro _ ⟨v,rfl⟩; linarith [hr v]⟩

theorem Small.ht_nonneg (h : t.Small X) : 0 ≤ t.ht X := by
  have hs : len (t.sat X 0) = 0 := by
    refine le_antisymm ((len_mono le_top).trans ?_) (len_nonneg _)
    change (S.V 0).obj.vol ≤ 0
    rw [S.V_vol, max_self]
  simpa [hs] using h.defect_le 0
theorem Stable.hom (h : t.Stable f X) : (t.act f).Stable X := h

theorem Stable.inf (h : t.Stable f X) (k : t.Stable f Y) : t.Stable f (X ⊓ Y) := h.hom.inf k

theorem Stable.sup (h : t.Stable f X) (k : t.Stable f Y) : t.Stable f (X ⊔ Y) := h.hom.sup k

theorem Sp.inf (h : t.Sp X) (k : t.Sp Y) : t.Sp (X ⊓ Y) :=
  fun _ hf hp => (h hf hp).inf (k hf hp)

theorem Sp.sup (h : t.Sp X) (k : t.Sp Y) : t.Sp (X ⊔ Y) :=
  fun _ hf hp => (h hf hp).sup (k hf hp)

theorem Sp.iSup {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Sp (F i)) : t.Sp (⨆ i, F i) :=
  fun _ hf hp => Hom.Stable.iSup fun i => h i hf hp

theorem Sp.iInf {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Sp (F i)) : t.Sp (⨅ i, F i) :=
  fun _ hf hp => Hom.Stable.iInf fun i => h i hf hp

variable (t)

@[simp] theorem stable_top (f) : t.Stable f ⊤ := Hom.Stable.top

@[simp] theorem stable_bot (f) : t.Stable f ⊥ := Hom.Stable.bot

@[simp] theorem sp_top : t.Sp ⊤ := fun _ _ _ => Hom.Stable.top

@[simp] theorem sp_bot : t.Sp ⊥ := fun _ _ _ => Hom.Stable.bot

theorem isClosed_stable (f) : IsClosed {X | t.Stable f X} := Hom.isClosed_stable _

theorem isClosed_sp : IsClosed {X | t.Sp X} := by
  simp only [Sp,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    t.isClosed_stable _
variable [Fact t.Valid]
theorem len_top : len (⊤ : t.Cut) = 1 := t.valid.total_cut

@[simp] theorem small_top : t.Small ⊤ := t.valid.cheap_top.small

@[simp] theorem small_bot : t.Small ⊥ := t.valid.cheap_bot.small

@[simp] theorem adm_top : t.Adm ⊤ := t.small_top.adm

@[simp] theorem adm_bot : t.Adm ⊥ := t.small_bot.adm

@[simp] theorem ht_top : t.ht ⊤ = 0 := t.valid.cheap_top.ht

@[simp] theorem ht_bot : t.ht ⊥ = 0 := t.valid.cheap_bot.ht

variable {t}

theorem Small.inf (h : t.Small X) (k : t.Small Y) : t.Small (X ⊓ Y) :=
  (t.valid.delay_good []).inf h k

theorem Small.sup (h : t.Small X) (k : t.Small Y) : t.Small (X ⊔ Y) :=
  (t.valid.delay_good []).sup h k

end Tape

namespace Tape
open Function
variable {D : Script} {S : Square D} (t : Tape S)

lemma step_eq_move (v X d L) :
    t.step v X d L = (t.red v X).move d L := rfl

lemma lat_cons (m : Move D.K t.Cut) (B) (v) [Decidable (m.v = v)] :
    t.lat (m :: B) v =
      if m.v = v then (t.red v m.X).move m.d (t.lat B v) else t.lat B v := by
  by_cases h : m.v = v <;> simp [lat, h, step_eq_move]

@[simp]
lemma lat_cons_self (m : Move D.K t.Cut) (B) :
    t.lat (m :: B) m.v = (t.red m.v m.X).move m.d (t.lat B m.v) := by
  classical
  rw [lat_cons, ite_eq_left rfl]

lemma lat_cons_of_ne {m : Move D.K t.Cut} {v} (h : m.v ≠ v) (B) :
    t.lat (m :: B) v = t.lat B v := by
  classical
  rw [lat_cons, ite_eq_right h]

lemma lat_append (B) {A : t.Hist} {v} (h : A.At (· ≠ v)) :
    t.lat (A ++ B) v = t.lat B v := by
  induction A with
  | nil => rfl
  | cons m A ih => rw [List.cons_append, lat_cons_of_ne _ h.head, ih h.tail]

lemma lat_eq_zero {A : t.Hist} {v} (h : A.At (· ≠ v)) :
    t.lat A v = 0 := by
  rw [← List.append_nil A, lat_append _ _ h]
  rfl

lemma lat_cons_le (m : Move D.K t.Cut) (B v) :
    t.lat (m :: B) v ≤ t.lat B v := by
  classical
  rw [lat_cons]
  split
  · exact Tower.Sub.move_le _ m.nonneg _
  · exact le_rfl

lemma lat_append_le (A B v) : t.lat (A ++ B) v ≤ t.lat B v := by
  induction A with
  | nil => exact le_rfl
  | cons m A ih => exact (t.lat_cons_le m _ _).trans ih

lemma lat_nonpos (B v) : t.lat B v ≤ 0 := by
  rw [← List.append_nil B]
  exact t.lat_append_le B [] v

lemma lat_eventually (B) : ∀ᶠ v in cofinite, t.lat B v = 0 := by
  induction B with
  | nil => exact .of_forall fun _ => rfl
  | cons m B ih =>
    filter_upwards [ih, eventually_cofinite_ne m.v] with v hv hne
    rw [lat_cons_of_ne _ hne.symm, hv]

lemma loss_support_finite (B X) : HasFiniteSupport (fun v => t.loss B v X) :=
  (eventually_cofinite (p := fun v => t.loss B v X = 0)).mp (by
    filter_upwards [t.lat_eventually B] with v hv
    rw [loss, hv, Tower.Sub.idx_self])

lemma wloss_support_finite (B X) :
    HasFiniteSupport (fun v => VPlaceWeight v.2 * t.loss B v X) :=
  (eventually_cofinite (p := fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss B v X = 0)).mp (by
    filter_upwards [t.lat_eventually B] with v hv
    rw [loss, hv, Tower.Sub.idx_self, mul_zero])

lemma loss_nonneg (B v X) : 0 ≤ t.loss B v X :=
  Tower.Sub.idx_nonneg _ (t.lat_nonpos ..)

lemma idx_support_finite (A B X) :
    HasFiniteSupport (fun v => VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v)) := by
  apply (eventually_cofinite (p := fun v : AllVPlace D.K =>
    VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) = 0)).mp
  filter_upwards [t.lat_eventually A, t.lat_eventually B] with v h k
  rw [h, k, Tower.Sub.idx_self, mul_zero]

lemma deg_sub (A B X) :
    t.deg A X - t.deg B X =
      ∑ᶠ v, VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) := by
  rw [deg, deg, sub_sub_sub_cancel_left,
    ← finsum_sub_distrib (t.wloss_support_finite ..) (t.wloss_support_finite ..)]
  refine finsum_congr fun v => ?_
  rw [← mul_sub, loss, loss, ← (t.red v X).idx_add _ (t.lat A v) (t.lat B v)]
  ring

lemma deg_mono {A B} (h : ∀ v, t.lat A v ≤ t.lat B v) (X) :
    t.deg A X ≤ t.deg B X := by
  rw [← sub_nonneg, deg_sub]
  exact finsum_nonneg fun v => mul_nonneg (VPlaceWeight_pos v.2).le (Tower.Sub.idx_nonneg _ (h v))

lemma deg_cons (m : Move D.K t.Cut) (B X) :
    t.deg (m :: B) X = t.deg B X -
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v)
        ((t.red m.v m.X).move m.d (t.lat B m.v)) := by
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, deg_sub, finsum_eq_single _ m.v,
    lat_cons_self]
  intro v hv
  rw [lat_cons_of_ne _ hv.symm, Tower.Sub.idx_self, mul_zero]

@[simp]
lemma deg_cons_self (m B) : t.deg (m :: B) m.X = t.deg B m.X := by
  rw [deg_cons, Tower.Sub.idx_move le_rfl m.nonneg, sub_self, zero_mul, mul_zero, sub_zero]

lemma deg_cons_le (m B X) : t.deg (m :: B) X ≤ t.deg B X :=
  t.deg_mono (t.lat_cons_le _ _) X

lemma deg_append_le (A B X) : t.deg (A ++ B) X ≤ t.deg B X :=
  t.deg_mono (t.lat_append_le _ _) X

end Tape

namespace Tape
open Tower
variable {D : Script} {S : Square D} (t : Tape S)

variable {X Y : t.Cut}

theorem deg_diff_mono {A B} (h : ∀ v, t.lat A v ≤ t.lat B v)
    (k : ∀ v, t.red v X ≤ t.red v Y) :
    t.deg B X - t.deg A X ≤ t.deg B Y - t.deg A Y := by
  rw [deg_sub,deg_sub, ← sub_nonneg, ← finsum_sub_distrib
    (t.idx_support_finite ..) (t.idx_support_finite ..)]
  exact finsum_nonneg fun v => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Sub.idx_mono (k v) (h v)) (VPlaceWeight_pos v.2).le)

theorem deg_cons_rank {m : Move D.K t.Cut}
    (h : t.red m.v m.X ≤ t.red m.v X) (B) :
    t.deg (m :: B) X = t.deg B X -
      m.cost * ((t.red m.v X).rank - (t.red m.v m.X).rank) := by
  rw [deg_cons,Sub.idx_move h m.nonneg,Move.cost]
  ring

end Tape

namespace Tape
variable {D : Script} {S : Square D} (t : Tape S) {X Y : t.Cut}

lemma deg_le_neg_ht (B X) : t.deg B X ≤ - t.ht X := by
  simpa only [List.append_nil, deg_nil] using t.deg_append_le B [] X

lemma deg_nonpos (h : t.Small X) (B) : t.deg B X ≤ 0 :=
  (t.deg_le_neg_ht ..).trans (neg_nonpos.mpr h.ht_nonneg)

variable [Fact t.Valid]

lemma red_bot (v) : t.red v ⊥ = ⊥ :=
  (Tower.Sub.eq_of_rank bot_le (by rw [t.valid.rank_red _ t.adm_bot, len_bot, Tower.Sub.rank_bot])).symm

lemma red_top (v) : t.red v ⊤ = ⊤ :=
  Tower.Sub.eq_of_rank le_top (by
    rw [t.valid.rank_red _ t.adm_top, t.len_top, Tower.Sub.rank_top, t.valid.vert_rank])

@[simp]
lemma loss_bot (B v) : t.loss B v ⊥ = 0 := by
  rw [loss, red_bot, Tower.Sub.idx_bot]

@[simp]
lemma deg_bot (B) : t.deg B ⊥ = 0 := by simp [deg]

variable {m : Move D.K t.Cut}

lemma deg_cons_of_le (hX : t.Adm X) (hm : t.Adm m.X) (h : X ≤ m.X) (B) :
    t.deg (m :: B) X = t.deg B X := by
  rw [deg_cons, Tower.Sub.move, Tower.Sub.idx_part_zero (t.valid.red_mono _ hX hm h)
    (Tower.Lat.down_le _ m.nonneg), mul_zero, sub_zero]

lemma deg_cons_of_ge (hX : t.Adm X) (hm : t.Adm m.X) (h : m.X ≤ X) (B) :
    t.deg (m :: B) X = t.deg B X - m.cost * (len X - len m.X) := by
  rw [t.deg_cons_rank (t.valid.red_mono _ hm hX h), t.valid.rank_red _ hX, t.valid.rank_red _ hm]

lemma deg_cons_top (hm : t.Adm m.X) (B) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - m.cost * (1 - len m.X) := by
  rw [t.deg_cons_of_ge t.adm_top hm le_top, t.len_top]
lemma rel_deg_mono {A B} (h : ∀ v, t.lat A v ≤ t.lat B v)
    (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y) :
    t.deg A Y - t.deg A X ≤ t.deg B Y - t.deg B X := by
  linarith [t.deg_diff_mono h (fun v => t.valid.red_mono v hx hy hxy)]

lemma rel_deg_append_le (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y) (A B) :
    t.deg (A ++ B) Y - t.deg (A ++ B) X ≤ t.deg B Y - t.deg B X :=
  t.rel_deg_mono (t.lat_append_le _ _) hx hy hxy

lemma le_rel_deg_cons (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y)
    (m : Move D.K t.Cut) (B) :
    t.deg B Y - t.deg B X - m.cost * (len Y - len X) ≤
      t.deg (m :: B) Y - t.deg (m :: B) X := by
  let L := t.lat B m.v
  let K := (t.red m.v m.X).move m.d L
  let U := t.red m.v X
  let V := t.red m.v Y
  have k := Tower.Sub.idx_mono (show U ≤ V from t.valid.red_mono _ hx hy hxy)
    (show L.down m.d ≤ K from Tower.Sub.down_le_move ..)
  have r : U.rank = len X := t.valid.rank_red _ hx
  have s : V.rank = len Y := t.valid.rank_red _ hy
  have a := U.idx_add L K (L.down m.d)
  have b := V.idx_add L K (L.down m.d)
  rw [U.idx_down, r] at a
  rw [V.idx_down, s] at b
  rw [deg_cons, deg_cons, Move.cost]
  have hw := (VPlaceWeight_pos m.v.2)
  linear_combination VPlaceWeight m.v.2 * (b - a + k)

lemma le_rel_deg_append (hx : t.Adm X) (hy : t.Adm Y) (hxy : X ≤ Y)
    (A : t.Hist) (B) :
    t.deg B Y - t.deg B X - A.cost * (len Y - len X) ≤
      t.deg (A ++ B) Y - t.deg (A ++ B) X := by
  induction A with
  | nil => simp
  | cons m A ih =>
    rw [History.cost_cons, List.cons_append]
    linear_combination ih + t.le_rel_deg_cons hx hy hxy m (A ++ B)

lemma deg_append_lower (hx : t.Adm X) (A : t.Hist) (B) :
    t.deg B X - A.cost * len X ≤ t.deg (A ++ B) X := by
  simpa [len_bot] using t.le_rel_deg_append t.adm_bot hx bot_le A B

lemma deg_lower (hx : t.Adm X) (A : t.Hist) :
    -t.ht X - A.cost * len X ≤ t.deg A X := by
  simpa using t.deg_append_lower hx A []

lemma opt_of_forall_le {B s} (hX : t.Small X)
    (h : ∀ ⦃Y⦄, t.Small Y → t.deg B Y + s * len Y ≤ t.deg B X + s * len X) :
    t.Opt B s X := by
  change (t.delay B).Opt s X
  obtain ⟨Y,hY,eq⟩ := (t.valid.delay_good B).attain s
  exact ⟨hX, ((t.valid.delay_good B).bound hX s).antisymm (eq ▸ h hY)⟩

lemma opt_top (B : t.Hist) : t.Opt B B.cost ⊤ := by
  refine t.opt_of_forall_le t.small_top fun Y hy => ?_
  have k := t.le_rel_deg_append hy.adm t.adm_top le_top B []
  rw [List.append_nil, deg_nil, deg_nil, t.ht_top] at k
  linarith [hy.ht_nonneg]

lemma opt_bot (B : t.Hist) : t.Opt B 0 ⊥ := by
  refine t.opt_of_forall_le t.small_bot fun Y hy => ?_
  simpa using t.deg_nonpos hy B

lemma hn_top {B : t.Hist} {s} (h : B.cost ≤ s) : t.hn B s = ⊤ :=
  top_unique <| (Delay.Good.le_leader (D := t.delay B) (t.opt_top B)).trans
    ((t.valid.delay_good B).mono h)

lemma hn_bot (B : t.Hist) {s} (h : s < 0) : t.hn B s = ⊥ :=
  bot_unique <| (t.valid.delay_good B).opt_mono ((t.valid.delay_good B).opt_leader s) (t.opt_bot B) h

end Tape

end Conjectures.Bsd.ShaAvImpossibleV1
end


/-
Adapted from OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness
Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
Sources in that directory
  Op/Cost.lean
  Op/House.lean
  Op/Integral.lean
  Op/Rat.lean
  Tape/Motion.lean
  Tape/Cuts.lean
  Ops/States.lean
Changes for p653
Replace the internal matrix transfer argument with a direct evaluation
of the given germs. Use the gate action on the concrete state lattice.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Filter Topology Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR

open Conjectures.Bsd.FsRebuildFixed.OpExt

namespace Op
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvCoarseV1
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [NumberField K] [Group G] [HIdx S]
  {n : Hy ℕ}

omit [Group G] [HIdx S] in
theorem binary {A : Op S K G}
    {r : Reidx (obj_single_tok S).choose}
    {av : ∀ k, Matrix ((obj_single_tok S).choose_spec.choose (r k))
        ((obj_single_tok S).choose_spec.choose (r k)) (MonoidAlgebra K G)}
    (ha : pay r.stage av = payload A)
    (hb : ∀ᶠ k in base r.stage, ∀ i j g,
      (av k i j).coeff g = 0 ∨ (av k i j).coeff g = 1) :
    A.Integral ∧ A.logHouse = 0 := by
  classical
  let pm := exists_pay ((tok_payload A).trans (op_tok_eq S K G))
  have h := op_base_all_of_reidx
    (p := fun B => ∀ i j g, (B i j).coeff g = 0 ∨ (B i j).coeff g = 1)
    ha pm.choose_spec.choose_spec hb
  constructor
  · exact h.mono fun k hk i j g => (hk i j g).elim
      (fun q => q.symm ▸ isIntegral_zero) (fun q => q.symm ▸ isIntegral_one)
  · let house (k) := sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K),
        ‖v ((pm.choose_spec.choose k i j).coeff g)‖ ≤ Real.exp c}
    change germ pm.choose.stage house = std (0 : ℝ)
    refine germ_eq_std.mpr (h.mono fun k hk => ?_)
    have hm : IsLeast {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K),
        ‖v ((pm.choose_spec.choose k i j).coeff g)‖ ≤ Real.exp c} 0 := by
      refine ⟨⟨le_rfl, ?_⟩, fun _ he => he.1⟩
      intro i j g v
      rcases hk i j g with e|e <;> simp [e]
    exact hm.csInf_eq

theorem gate_binary (g : G) :
    (Op.gate (S := S) (K := K) g).Integral ∧
      (Op.gate (S := S) (K := K) g).logHouse = 0 := by
  classical
  obtain ⟨r, _, dv, _, _, hg⟩ := op_gate_pay (S := S) (K := K) g
  refine binary hg (.of_forall fun k i j h => ?_)
  let := dv k
  by_cases e : i = j
  · by_cases d : g = h <;> simp [MonoidAlgebra.coeff_single, e, d]
  · simp [e]

theorem good_gate (g : G) : Op.Good n (Op.gate (S := S) (K := K) g) := by
  obtain ⟨h,he⟩ := gate_binary (S := S) (K := K) g
  refine ⟨finiteSupport_gate g, h, 0, ?_⟩
  rw [he, abs_zero, pow_zero, one_mul]
  exact abs_nonneg _

theorem good_one : Op.Good n (1 : Op S K G) :=
  gate_one (S := S) (K := K) (G := G) ▸ good_gate 1

theorem Good.rat {A : Op S K G} (h : Op.Good n A) : Op.Rat n A :=
  ⟨1, one_ne_zero, by rw [scalar_one]; exact good_one, by rw [scalar_one, one_mul]; exact h⟩

theorem rat_gate (g : G) : Op.Rat n (Op.gate (S := S) (K := K) g) :=
  Good.rat (good_gate g)

theorem cost_gate (n : Hy ℕ) (g : G) : Op.cost n (Op.gate (S := S) (K := K) g) = 0 := by
  rw [Op.cost, (gate_binary g).2, zero_div, sts]
  have h : IsGreatest {a : ℝ | EmbedStd.up a ≤ (0 : Hy ℝ)} 0 := by
    refine ⟨(EmbedStd.zero (K := Hy ℝ)).le, fun a ha => ?_⟩
    exact (EmbedStd.mono (K := Hy ℝ)).le_iff_le.mp (ha.trans_eq EmbedStd.zero.symm)
  exact h.csSup_eq
end Op

open Conjectures.Bsd.FsRebuildFixed.OpExt

namespace Tape

open Stage.Obj
variable {D : Script} {S : Square D} (t : Tape S) [Fact t.Valid]

lemma act_gate_one : t.act (Op.gate 1) = 1 := by rw [gate_one, t.valid.act_one]

lemma act_gate_mul (g h : Gate) :
    t.act (Op.gate (g*h)) = t.act (Op.gate g) * t.act (Op.gate h) := by
  rw [gate_mul,t.valid.act_mul (Op.rat_gate _) (Op.rat_gate _)]

lemma motion_mul_map (g h : Gate) (X : t.Cut) :
    (t.act (Op.gate (g*h))).map X =
      (t.act (Op.gate g)).map ((t.act (Op.gate h)).map X) := by
  rw [t.act_gate_mul, Hom.mul_map]

lemma motion_undo (g : Gate) (X : t.Cut) :
    (t.act (Op.gate g⁻¹)).map ((t.act (Op.gate g)).map X) = X := by
  rw [← t.motion_mul_map, inv_mul_cancel, act_gate_one, Hom.one_map]

lemma motion_len (g : Gate) (X : t.Cut) :
    len ((t.act (Op.gate g)).map X) = len X := by
  refine le_antisymm (Hom.len_map_le ..) ?_
  exact (congrArg len (t.motion_undo g X)).symm.trans_le (Hom.len_map_le ..)

def motion : GateAction t.Cut where
  toFun g :=
    { toOrderIso :=
        { toFun := (t.act (Op.gate g)).map
          invFun := (t.act (Op.gate g⁻¹)).map
          left_inv := t.motion_undo g
          right_inv := by
            intro X
            rw [← t.motion_mul_map, mul_inv_cancel, act_gate_one, Hom.one_map]
          map_rel_iff' := by
            intro X Y
            refine ⟨fun h => ?_, fun h => Hom.map_mono _ h⟩
            exact (t.motion_undo g X).symm.le.trans
              ((Hom.map_mono _ h).trans_eq (t.motion_undo g Y)) }
      len_eq := t.motion_len g }
  map_one' := RIso.ext fun X => by
    change (t.act (Op.gate 1)).map X = X
    rw [act_gate_one, Hom.one_map]
  map_mul' g h := RIso.ext (t.motion_mul_map g h)

lemma motion_apply (g X) : t.motion g X = (t.act (Op.gate g)).map X := rfl

variable {t} {X : t.Cut}

theorem Sp.motion (h : t.Sp X) (g : Gate) : t.Sp (t.motion g X) := by
  intro f hf hp
  apply (h hf hp).hom.map
  change t.act f * t.act (Op.gate g) = t.act (Op.gate g) * t.act f
  rw [← t.valid.act_mul (Op.Good.rat hf) (Op.rat_gate _),
      ← t.valid.act_mul (Op.rat_gate _) (Op.Good.rat hf), (Pure.commute hp g).eq]

end Tape
end Conjectures.Bsd.ShaAvImpossibleV1

namespace Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Stage.Obj
variable {D : Script} [TapeTheory] (S : FoldedSqFixed D)

lemma states_le {L : CompleteSublattice S.tape.Cut}
    (h : ∀ ⦃X⦄, S.Nice X → X ∈ L) (k : ∀ g ⦃X⦄, X ∈ L → S.tape.motion g X ∈ L) :
    S.states ≤ L := sInf_le ⟨h,k⟩

lemma Nice.mem_states {S : FoldedSqFixed D} {X} (h : S.Nice X) : X ∈ S.states :=
  CompleteSublattice.Family.mem_sInf.mpr fun _ hL => hL.1 h

lemma stable_states (g) {X} (h : X ∈ S.states) : S.tape.motion g X ∈ S.states :=
  CompleteSublattice.Family.mem_sInf.mpr fun L hL =>
    hL.2 g (CompleteSublattice.Family.mem_sInf.mp h L hL)

private lemma exists_motion :
    ∃ ρ : GateAction S.states, ∀ g (X : S.states),
      (ρ g X).val = (S.tape.act (Op.gate g)).map X.val := by
  let act (g : Gate) (X : S.states) : S.states :=
    ⟨S.tape.motion g X.val, S.stable_states g X.property⟩
  let iso (g : Gate) : RIso S.states S.states :=
    { toOrderIso :=
        { toFun := act g
          invFun := act g⁻¹
          left_inv := fun X => Subtype.ext (S.tape.motion_undo g X.val)
          right_inv := fun X => Subtype.ext (by
            change (S.tape.act (Op.gate g)).map
              ((S.tape.act (Op.gate g⁻¹)).map X.val) = X.val
            rw [← S.tape.motion_mul_map, mul_inv_cancel, S.tape.act_gate_one, Hom.one_map])
          map_rel_iff' := (S.tape.motion g).toOrderIso.map_rel_iff }
      len_eq := fun X => (S.tape.motion g).len_eq X.val }
  refine ⟨{ toFun := iso, map_mul' := ?_, map_one' := ?_ }, fun _ _ => rfl⟩
  · exact RIso.ext fun X => Subtype.ext (by
      change (S.tape.act (Op.gate 1)).map X.val = X.val
      rw [S.tape.act_gate_one, Hom.one_map])
  · intro g h
    exact RIso.ext fun X => Subtype.ext (S.tape.motion_mul_map g h X.val)

lemma coe_motion (g) (X : S.states) : (S.motion g X).val = S.tape.motion g X.val :=
  Classical.epsilon_spec S.exists_motion g X

def Cheap (X : S.states) : Prop := S.tape.Cheap X.val

lemma total_states : total S.states = 1 := S.total_cut

lemma rate_state [FlagTheory.{1}] : rate S.State = 1 :=
  (CutTheory.total_obj (X := S.State)).symm.trans S.total_states

lemma nice_top : S.Nice ⊤ := ⟨⟨S.tie.top, S.tape.small_top⟩, S.tape.sp_top⟩
lemma nice_bot : S.Nice ⊥ := ⟨⟨S.tie.bot, S.tape.small_bot⟩, S.tape.sp_bot⟩

namespace Nice
variable {S} {X Y : S.tape.Cut}

lemma inf (h : S.Nice X) (k : S.Nice Y) : S.Nice (X ⊓ Y) := by
  refine ⟨⟨?_, h.small.inf k.small⟩, h.inv.inf k.inv⟩
  simpa only [S.tape_valid.act_one, Hom.one_comap] using (S.tie.grade h.good k.good Op.good_one).1

lemma sup (h : S.Nice X) (k : S.Nice Y) : S.Nice (X ⊔ Y) := by
  refine ⟨⟨?_, h.small.sup k.small⟩, h.inv.sup k.inv⟩
  simpa only [S.tape_valid.act_one, Hom.one_map] using (S.tie.grade h.good k.good Op.good_one).2

lemma motion (h : S.Nice X) (g : Gate) : S.Nice (S.tape.motion g X) := by
  refine ⟨⟨?_, S.tape_valid.small_map (Op.good_gate g) h.small⟩, h.inv.motion g⟩
  rw [Tape.motion_apply]
  simpa only [sup_bot_eq] using (S.tie.grade h.good S.tie.bot (Op.good_gate g)).2

end Nice
end Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed

namespace Conjectures.Bsd.ShaAvImpossibleV1

end Conjectures.Bsd.ShaAvImpossibleV1
end
