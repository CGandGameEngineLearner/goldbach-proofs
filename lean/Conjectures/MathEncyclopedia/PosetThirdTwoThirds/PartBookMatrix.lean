import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartBookOrder
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartCodeBits

/- BookMatrix -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable {F : Book I} (T : F.Passed u)

namespace Passed
include T

set_option maxRecDepth 8192 in
theorem matrix_eq (hj : J ∈ F.all u) (hh : Lower I H) :
    F.matrix u J H = if J = H then (0,(F.tariff u).rate J) else
      (F.tariff u).earn (F.reserve u) J H -
      (0,((F.setup u J).mu:ℝ)*((F.tariff u).earn (F.reserve u) J H).1) := by
  obtain ⟨hl,ha⟩ := F.in_all.mp hj
  rw [matrix,F.get_eq]
  dsimp only [Recipe.out]
  rw [(T.ok _ hl).read_nr (T.bound_g hl) ((F.is_active _ _).mp ha) (F.goodIx hh),
    T.g₀_eq hl hh,Tariff.ahead,F.fee_eq]
  have he : (F.setup u J).num = F.ix H ↔ J = H := F.ix_eq hl
  simp only [he]
  split <;> simp

theorem matrix_diag (hj : J ∈ F.all u) : F.matrix u J J = (0,(F.tariff u).rate J) := by
  rw [T.matrix_eq hj (F.in_all.mp hj).1,ite_eq_left rfl]

theorem matrix_end : F.matrix u I I = 0 := by
  rw [T.matrix_diag T.full,T.full_rate]
  rfl

theorem matrix_zero (hj : J ∈ F.all u) (hh : Lower I H) (hn : ¬ J ⊆ H) : F.matrix u J H = 0 := by
  rw [T.matrix_eq hj hh,ite_eq_right (fun e => hn (subset_of_eq e)),Tariff.earn_zero _ _ hn]
  simp

theorem matrix_edge (hj : J ∈ F.all u) (hh : Lower I H) (hl : J ⊆ H) :
    F.matrix u J H + (if J = H then ((1,0):Pair) else 0) =
      (F.tariff u).jump ((F.tariff u).height (F.reserve u)) J H := by
  rw [T.matrix_eq hj hh,Tariff.earn_jump _ _ hl]
  by_cases he : J = H
  · subst H
    simp only [ite_true,Tariff.earn_diag,Tariff.beginAt,combine,Prod.mk_add_mk]
    ext <;> simp
  have hn : J ≠ I := fun e => he (Subset.antisymm hl (e.symm ▸ hh.1))
  rw [ite_eq_right he,ite_eq_right he,add_zero,T.q_rate hj hn]
  ext <;> simp [combine]; ring

def table : Table (Finset P) where
  keys := F.all u
  top := I
  at_top := T.full
  bounded _ hj := (F.in_all.mp hj).1.1
  joins _ hj _ hh := T.join hj hh
  entry := F.matrix u
  nonneg _ _ _ _ _ := read_nonneg _ _
  diagonal _ hj := by rw [T.matrix_diag hj]
  last := T.matrix_end

theorem model :
    Model T.table I (F.tariff u) ((F.tariff u).height (F.reserve u)) where
  top := rfl
  final := T.top_height
  ideal _ hj := (F.in_all.mp hj).1
  upper _ hj _ hh hl := T.upper hj hh hl
  transfer J hj H hh hl := by
    rw [Table.edge,← T.matrix_edge hj (F.in_all.mp hh).1 hl]
    by_cases h : J = H <;> simp only [h,ite_true,ite_false] <;> rfl

end Passed

end Book

end Balance.Packet
end
end

/- LayoutPlay -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix
variable {α : Type} [SemilatticeSup α] {D : Table α} {U : Unit}
  {g h r t : α} {v : Vec α} {l : List Tree}

namespace Layout
variable (L : Layout D)

variable {w : ℕ} {s : List Tree}

theorem plays (e : play (padded L.size l) d z c (.mk U s) w ≠ 0) :
    (U.rows = [] ∧ quad (padded L.size l) z c U = true) ∨
    (U.rows ≠ [] ∧
      (run (padded L.size l) d (s ++ [.mk U s]) (L.net z U) 0 (Nat.shiftRight w 1) ≠ 0 ∨
       run (padded L.size l) d (s ++ [.mk U s]) (L.net z U + (z &&& U.incl)) c
        (Nat.shiftRight w 1) ≠ 0)) := by
  unfold play at e
  dsimp only at e
  rw [Bool.cond_eq_ite] at e
  split at e
  · rename_i h
    rw [Bool.cond_eq_ite] at e
    split at e
    · exact .inl ⟨List.isEmpty_iff.mp h,‹_›⟩
    exact (e rfl).elim
  rename_i h
  refine .inr ⟨mt List.isEmpty_iff.mpr h,?_⟩
  change run (padded L.size l) d (s ++ [.mk U s])
    (L.net z U + (z &&& U.incl) * (w &&& 1)) (c * (w &&& 1)) (Nat.shiftRight w 1) ≠ 0 at e
  have hi : w &&& 1 ≤ 1 := Nat.and_le_right
  rcases (show w &&& 1 = 0 ∨ w &&& 1 = 1 by omega) with h|h
  · rw [h,mul_zero,add_zero,mul_zero] at e
    exact .inl e
  rw [h,mul_one,mul_one] at e
  exact .inr e

def validRun (d : ℕ) (l : List Tree) :=
  ∀ {s : List Tree} {z c w : ℕ} {v : Vec α} {r : α},
    r ∈ D.keys ∨ (∀ t ∈ D.keys, r ≤ t) →
    L.lists s r → L.shows z v → D.supported r v →
    run (padded L.size l) d s z c w ≠ 0 → D.covers v c

theorem proceed (ih : L.validRun d l) (hr : r ∈ D.keys) (hz : Bound L.size z 96 198)
    (hv : L.shows z v) (he : (slack z (pads L.size).high : ℝ) = score (v D.top))
    (hc : c ≤ slack z (pads L.size).high)
    (e : play (padded L.size l) d z c (.mk U s) w ≠ 0)
    (hm : L.marks r U) (hf : U.rows = [] → L.lastNode r U)
    (ha : U.rows ≠ [] → L.matrixNode r U)
    (ht : L.lists (s ++ [.mk U s]) r) :
    D.covers (D.diff r v) 0 ∨ D.covers (D.step r v) c := by
  rcases L.plays e with ⟨hu,hq⟩|⟨hu,hb|hb⟩
  · exact .inr (L.last_ok (hf hu) hv he hc hq)
  · left
    have h := ih (.inl hr) ht (L.dot_correct hz hv (ha hu)).2 (D.support_diff v r) hb
    rw [Nat.cast_zero] at h
    exact h
  exact .inr (ih (.inl hr) ht (L.step_correct hz hv (ha hu) hm) (D.support_step v r) hb)

theorem correct (h : ∀ r ∈ D.keys, r ≠ D.top → L.ready r) (d : ℕ) :
    L.validRun d l := by
  induction d with
  | zero => intro s z c w v r _ _ _ _ e; exact (e rfl).elim
  | succ d ih =>
    intro s z c w v b hb hs hv ht e
    obtain ⟨hh,hg,hc,hw⟩ := run_head e
    have hz := mask_valid (m := L.size) hh
    have he := L.slack_eq (l := l) hz hv hg
    have hct : (c:ℝ) ≤ score (v D.top) := he ▸ (Nat.cast_le.mpr hc : (c:ℝ) ≤ _)
    apply D.by_requirements (L.regular hv) ht hb (Nat.cast_nonneg c) hct
    intro r hr hrb hne hn
    obtain ⟨u,us,hu,hm,hg',hf,ha,hk⟩ := h r hr hne
    rcases hw with hw|hw
    · obtain ⟨a,ha,_⟩ := hn.1
      exact (L.flag_zero hz hv ha hw).elim
    have hf' : Filtered (bad (padded L.size l) z) u = false := by
      rw [Filtered,L.flag_incl hz hv hn hm,L.flag_sections hz hv hn hg']
      rfl
    have hmem := hs r hr hrb hne
    rw [hu] at hmem
    obtain ⟨bits,ok⟩ := every_one (fun t => play_zero _ _ _ _ t (run_zero _ _)) hw hmem hf'
    exact L.proceed ih hr hz hv he hc ok hm hf ha (L.upper hu hk)

end Layout

end Balance.Packet
end
end

/- ExteriorBound -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Exterior
open Balance.Matrix
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S I J H K A : Finset P} {x y : P} {u v w zs : List P}

variable {t : Tariff P} {L : Finset P → ℝ} {D : Table (Finset P)}

def permitted (D : Table (Finset P)) (I : Finset P) (zs : List P) :=
  ∀ z us, zs = z::us → req I [z] ∈ D.keys

theorem permitted_prev (h : permitted D I (zs++[x])) : permitted D I zs := by
  rintro z us rfl
  exact h z (us++[x]) rfl

def admissible (D : Table (Finset P)) (I S : Finset P) :=
  ∀ x ∈ S \ I, down S x ⊆ I → down S x ∈ D.keys

theorem orders_permitted (h : admissible D I S) (hi : I ⊆ S)
    (hv : Ext (S \ I) zs) : permitted D I zs := by
  rintro z us rfl
  have hz := hv.drop_head.1
  have hm : down S z ⊆ I := by
    intro a ha
    obtain ⟨ha,hl⟩ := mem_filter.mp ha
    by_contra hn
    exact hz.blocks (mem_sdiff.mpr ⟨ha,hn⟩) hl
  rw [show req I [z] = down S z by
    ext a
    simp only [req,down,mem_filter,List.mem_singleton,exists_eq_left]
    exact ⟨fun h => ⟨hi h.1,h.2⟩,fun h => ⟨hm (mem_filter.mpr h),h.2⟩⟩]
  exact h z hz.1 hm

namespace Model
variable (M : Model D I t L)
include M

theorem req_mem (h : permitted D I (zs++[x])) : req I (zs++[x]) ∈ D.keys := by
  rcases zs with _|⟨z,u⟩
  · exact h x [] rfl
  have hm : [z].Sublist ((z::u)++[x]) := by simp
  exact M.upper _ (h z (u++[x]) rfl) _ (req_lower ..) (req_mono hm I)

theorem bound {w : List (Finset P)} (h : D.covers (t.startAt L) 1)
    (hz : valid I zs) (hb : barrier I zs) (ha : permitted D I zs)
    (hw : D.sorted w) (hk : ∀ a ∈ w, req I zs ⊆ a) :
    1 ≤ D.output w (t.value L I zs) := by
  induction zs using List.reverseRecOn generalizing w with
  | nil =>
    rw [D.congr_output (x := t.value L I []) (y := t.startAt L)
      (fun _ h => t.start_value L (M.ideal _ h).1)]
    exact h w hw
  | append_singleton zs x ih =>
    have hv := M.req_mem ha
    have h₁ : barrier I zs := fun y hy => hb y (List.mem_append_left _ hy)
    have h₂ : D.sorted (req I (zs++[x]) :: w) := by
      refine ⟨List.pairwise_cons.mpr ⟨hk,hw.1⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|he
      · exact hv
      exact hw.2 a he
    have h₃ : ∀ a ∈ req I (zs++[x]) :: w, req I zs ⊆ a := by
      intro a he
      have he' := req_mono (List.sublist_append_left zs [x]) I
      rcases List.mem_cons.mp he with rfl|he
      · exact he'
      exact Subset.trans he' (hk a he)
    rw [D.congr_output (x := t.value L I (zs++[x]))
      (y := D.step (req I (zs++[x])) (t.value L I zs)) (fun _ => M.advance hz hb hv)]
    exact ih (valid_prev hz) h₁ (permitted_prev ha) h₂ h₃

theorem conditional (h : D.covers (t.startAt L) 1) (hi : Lower S I)
    (ha : admissible D I S) (hz : Ext (S \ I) zs) :
    1 ≤ ∑ w ∈ (orders S).filter (fun w => outside I w = zs), t.total I w := by
  have he := M.bound h (valid_orders hz) (shielded hi fun _ e => hz.mem.mp e)
    (orders_permitted ha hi.1 hz) (w := []) ⟨List.Pairwise.nil,by simp⟩ (by simp)
  rw [Table.output,score,M.top,Tariff.value,full_basket hi.1 hz,M.final,Prod.fst_sum,Prod.snd_sum] at he
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at he
  linarith only [he]

theorem positive (h : D.covers (t.startAt L) 1) (hi : Lower S I) (ha : admissible D I S) :
    0 < av (orders S) (t.total I) := by
  apply div_pos _ (count_pos S)
  rw [sum_code (orders S) (orders (S \ I)) (outside I)
    (fun _ hw => mem_orders.mpr (out_orders (mem_orders.mp hw) I))]
  exact sum_pos (fun _ hw => zero_lt_one.trans_le (M.conditional h hi ha (mem_orders.mp hw)))
    (orders_nonempty _)

end Model

end Balance.Exterior
end
end

/- BookLayout -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable {F : Book I} (T : F.Passed u)

namespace Passed
include T

theorem all_small : (F.all u).card ≤ 127 := by
  exact (card_filter_le ..).trans ((List.toFinset_card_of_nodup F.nd).le.trans T.size_le)

theorem row_bound (hj : J ∈ F.all u) : Bound F.size (F.get u J).n 30 110 := by
  rw [F.get_eq]
  dsimp only [Recipe.out]
  exact (T.live hj).nr_bound

def layout : Layout T.table where
  size := F.size
  index := F.ix
  row J := (F.get u J).n
  tree := F.shape u
  small := T.all_small
  inside _ h := F.goodIx (F.in_all.mp h).1
  high := F.last_ix
  limit _ h := T.row_bound h
  entry J hj H hh := by
    split
    · rfl
    rename_i hn
    exact T.matrix_zero hj (F.in_all.mp hh).1 hn

theorem start : T.layout.shows (F.first u)
    ((F.tariff u).startAt ((F.tariff u).height (F.reserve u))) :=
  fun _ hh => T.first_read (F.in_all.mp hh).1

theorem row_mark (hj : J ∈ F.all u) :
    T.layout.marks J (F.setup u J).desc := by
  intro H hh
  have he := F.marks u (F.in_all.mp hj).1 (F.in_all.mp hh).1
  rw [F.get_eq] at he
  by_cases h : J ≤ H
  · rw [ite_eq_left h]
    rw [ite_eq_left (show J ⊆ H from h)] at he
    exact he
  rw [ite_eq_right h]
  rw [ite_eq_right (show ¬J ⊆ H from h)] at he
  exact he

theorem proper_keys (hj : J ∈ F.all u) (hn : J ≠ I) :
    Layout.supList (D := T.table) J (J::(F.upper J).tail) := by
  have hl := (F.in_all.mp hj).1
  refine ⟨List.nodup_cons.mpr ⟨?_,F.proper_nd J⟩,?_⟩
  · intro h
    exact ssubset_irrefl _ ((F.proper_mem hl hn).mp h).2.1
  intro H
  rw [List.mem_cons,F.proper_mem hl hn]
  constructor
  · rintro (rfl|⟨hh,h,he⟩)
    · exact ⟨hj,le_rfl,hn⟩
    exact ⟨T.upper hj hh h.1,h.1,he⟩
  rintro ⟨hm,hd,he⟩
  by_cases hx : H = J
  · exact .inl hx
  exact .inr ⟨(F.in_all.mp hm).1,ssubset_of_subset_of_ne hd (Ne.symm hx),he⟩

end Passed

end Book

end Balance.Packet
end
end

/- BookRoots -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable (F : Book I)

def activeList (u : Layer) := (F.keys.filter fun J => (F.get u J).active).reverse

theorem active_mem : J ∈ F.activeList u ↔ J ∈ F.all u := by
  rw [activeList,List.mem_reverse,List.mem_filter,F.mem,F.in_all]
  rfl

theorem finish_list (u : Layer) (s : List (Finset P)) (l : List Tree) :
    finish (s.map (F.get u)) l =
      ((((s.filter fun J => (F.get u J).active).reverse).map (F.shape u)) ++ l).tail := by
  induction s generalizing l with
  | nil => simp [finish]
  | cons J s ih =>
    rw [List.map_cons,finish,ih,List.filter_cons,Bool.cond_eq_ite]
    split <;> simp [shape]

theorem tail_map_eq {α β : Type} (l : List α) (f : α → β) :
    l.tail.map f = (l.map f).tail := by cases l <;> rfl

theorem root_eq (u : Layer) :
    F.root u = (F.activeList u).tail.map (F.shape u) := by
  rw [root,F.make_all,F.finish_list,List.append_nil,← tail_map_eq]
  rfl

theorem from_root (u : Layer) (hi : I ∈ F.all u) (hj : J ∈ F.all u) (hn : J ≠ I) :
    F.shape u J ∈ F.root u := by
  have hm : (F.activeList u).Pairwise (fun A B => F.code B < F.code A) := by
    rw [activeList,List.pairwise_reverse]
    exact F.ordered.sublist (List.filter_sublist ..)
  have ht := F.max_first hm (fun _ h => (F.in_all.mp (F.active_mem.mp h)).1) (F.active_mem.mpr hi)
  have he := F.active_mem.mpr hj
  rw [ht,List.mem_cons] at he
  rw [F.root_eq]
  exact List.mem_map_of_mem (he.resolve_left hn)

theorem setup_proper (u : Layer) (J : Finset P) :
    (F.setup u J).proper = (F.upper J).tail.map (F.get u) := by
  rw [tail_map_eq]
  rfl

theorem proper_nil (u : Layer) (J : Finset P) :
    (F.setup u J).proper = [] ↔ (F.upper J).tail = [] := by
  rw [F.setup_proper,List.map_eq_nil_iff]

theorem shape_eq (u : Layer) (J : Finset P) :
    F.shape u J = Tree.mk (F.setup u J).desc (trees (F.setup u J).proper) := by
  rw [shape,F.get_eq]
  rfl

theorem in_trees {s : List Item} (hx : w ∈ s) : w.t ∈ trees s := by
  induction s with
  | nil => simp at hx
  | cons v s ih =>
    rw [trees]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih hx)

theorem children (u : Layer) (hj : Lower I J) (hn : J ≠ I) (hh : Lower I H)
    (hl : J ⊂ H) (he : H ≠ I) :
    F.shape u H ∈ trees (F.setup u J).proper := by
  rw [F.setup_proper]
  exact in_trees (List.mem_map_of_mem ((F.proper_mem hj hn).mpr ⟨hh,hl,he⟩))

theorem strips_mem (j : ℕ) (s : List Item) (h : a ∈ strips j s) :
    ∃ x ∈ s, a = Nat.xor j x.incl := by
  induction s with
  | nil => simp [strips] at h
  | cons x s ih =>
    rw [strips] at h
    rcases List.mem_cons.mp h with he|he
    · exact ⟨x,List.mem_cons_self,he⟩
    obtain ⟨y,hy,he⟩ := ih he
    exact ⟨y,List.mem_cons_of_mem _ hy,he⟩

theorem collect_eq (u : Layer) (s : List (Finset P)) :
    collect (s.map (F.get u)) = s.map fun J => (spot (F.ix J),(F.get u J).n) := by
  induction s with
  | nil => rfl
  | cons J s ih => rw [List.map_cons,collect,ih,List.map_cons,F.get_off]

end Book

end Balance.Packet
end
end

/- BookBranch -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable {F : Book I} (T : F.Passed u)

namespace Passed
include T

theorem sections_ok (hj : J ∈ F.all u) : T.layout.sections J (F.setup u J).desc := by
  intro a ha
  have hl := (F.in_all.mp hj).1
  change a ∈ (F.setup u J).st at ha
  rw [Recipe.st,Bool.cond_eq_ite] at ha
  split at ha
  · simp at ha
  obtain ⟨x,hx,hxa⟩ := strips_mem _ _ ha
  rw [F.neighbors_eq,List.mem_map] at hx
  obtain ⟨K,hk,rfl⟩ := hx
  obtain ⟨hi,he⟩ := (F.upper_mem hl).mp (List.mem_filter.mp hk).1
  refine ⟨K,T.upper hj hi he.1,he,?_⟩
  intro H hh hjh hkh
  have hd := F.marks u hl (F.in_all.mp hh).1
  rw [F.get_eq,ite_eq_left (show J ⊆ H from hjh)] at hd
  dsimp only [Recipe.out] at hd
  change digit a (F.ix H) = _
  rw [hxa]
  change digit ((F.setup u J).incl ^^^ (F.get u K).incl) (F.ix H) = _
  rw [digit_xor,hd,F.marks u hi (F.in_all.mp hh).1,ite_eq_right (show ¬K ⊆ H from hkh),Nat.xor_zero]

omit T in
theorem active_rows {R : Recipe} (he : R.desc.rows ≠ []) :
    R.desc.rows = (R.p,R.nr)::collect R.proper := by
  change R.ln ≠ [] at he
  change R.ln = _
  rw [Recipe.ln,Bool.cond_eq_ite] at he ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact (he rfl).elim
  rfl

theorem names_eq : T.layout.names J = (spot (F.ix J),(F.get u J).n) := by
  simp only [Layout.names,layout]

theorem collect_names (l : List (Finset P)) :
    collect (l.map (F.get u)) = l.map T.layout.names := by
  rw [F.collect_eq]
  exact List.map_congr_left (fun _ _ => T.names_eq.symm)

theorem node_matrix (hj : J ∈ F.all u) (hn : J ≠ I) (he : (F.setup u J).desc.rows ≠ []) :
    T.layout.matrixNode J (F.setup u J).desc := by
  refine ⟨J::(F.upper J).tail,T.proper_keys hj hn,?_⟩
  simp only [active_rows he,F.setup_proper,T.collect_names,List.map_cons,T.names_eq]
  have hm := congrArg Item.n (F.get_eq u J)
  dsimp only [Recipe.out] at hm
  exact congrArg (fun n => (spot (F.ix J),n)::(F.upper J).tail.map T.layout.names) hm.symm

omit T in
theorem leaf_pair (hj : J ∈ F.all u) (hn : J ≠ I)
    (he : (F.setup u J).proper = []) (hh : H ∈ F.all u) (hl : J ⊆ H) :
    H = J ∨ H = I := by
  by_cases e : H = J
  · exact .inl e
  by_cases ht : H = I
  · exact .inr ht
  have hm := (F.proper_mem (F.in_all.mp hj).1 hn).mpr
    ⟨(F.in_all.mp hh).1,ssubset_of_subset_of_ne hl (Ne.symm e),ht⟩
  rw [(F.proper_nil _ _).mp he] at hm
  simp at hm

end Passed

end Book

end Balance.Packet
end
end

/- BookReady -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

open Balance.Matrix Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P]
    {S I H J K A B : Finset P} {u : Layer} {w : Item}

namespace Book
variable {F : Book I} (T : F.Passed u)

namespace Passed
include T

omit T in
theorem read_end (_hj : J ∈ F.all u) :
    F.matrix u J I = atSpot (F.setup u J).nr (pads F.size).high := by
  rw [matrix,F.get_eq,read_eq,F.last_ix]
  dsimp only [Recipe.out]
  rfl

theorem node_last (hj : J ∈ F.all u) (hn : J ≠ I) (he : (F.setup u J).desc.rows = []) :
    T.layout.lastNode J (F.setup u J).desc := by
  have hl := (F.in_all.mp hj).1
  have hp : (F.setup u J).proper = [] := by
    change (F.setup u J).ln = [] at he
    rw [Recipe.ln,Bool.cond_eq_ite] at he
    split at he
    · exact List.isEmpty_iff.mp ‹_›
    contradiction
  have hu : (F.setup u J).upper ≠ [] := by
    change (F.upper J).map (F.get u) ≠ []
    rw [F.upper_eq hl hn,List.map_cons]
    simp
  have hx := (T.live hj).last hp hu
  refine ⟨⟨hj,hn,?_,fun _ hh h => leaf_pair hj hn hp hh h⟩,rfl,?_,?_⟩
  · change (F.matrix u J I).1 = 1
    rw [read_end hj,atSpot,hx,Nat.cast_one]
  · change ((getV (F.setup u J).nr (F.setup u J).pad.high:ℕ):ℝ) = (F.matrix u J I).2
    rw [(T.ok _ hl).pads_eq,read_end hj]
    rfl
  change ((F.setup u J).r.toNat:ℝ) = (F.matrix u J J).2
  rw [(valid_signed (T.live hj).r_ok).1,F.fee_eq,T.matrix_diag hj]

theorem prepared (hj : J ∈ F.all u) (hn : J ≠ I) : T.layout.ready J := by
  refine ⟨(F.setup u J).desc,trees (F.setup u J).proper,F.shape_eq u J,T.row_mark hj,
    T.sections_ok hj,T.node_last hj hn,T.node_matrix hj hn,?_⟩
  intro H hh hl he
  exact F.children u (F.in_all.mp hj).1 hn (F.in_all.mp hh).1 hl he

theorem acceptance : T.table.covers
    ((F.tariff u).startAt ((F.tariff u).height (F.reserve u))) 1 := by
  obtain ⟨d,w,h⟩ := T.success
  have hs : T.layout.lists (F.root u) ∅ := fun _ hh _ hn => F.from_root u T.full hh hn
  have hl : ∀ t ∈ T.table.keys, (∅ : Finset P) ≤ t := fun _ _ => empty_subset _
  have ht := T.layout.correct (fun _ hj => T.prepared hj) d (.inr hl) hs T.start
    (fun t h hn => False.elim (hn (hl t h))) h
  rwa [Nat.cast_one] at ht

theorem positive (hi : Lower S I)
    (ha : ∀ x ∈ S \ I, down S x ⊆ I → F.enabled u (down S x)) :
    0 < (F.tariff u).expect S I := by
  apply T.model.positive T.acceptance hi
  intro x hx he
  refine F.in_all.mpr ⟨⟨he,?_⟩,ha x hx he⟩
  intro a ha b hb e
  exact mem_filter.mpr ⟨hi.1 ha,lt_of_le_of_lt e (mem_filter.mp hb).2⟩

end Passed

end Book

end Balance.Packet
end
end

/- CodeBook -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

def book (hn : n ≤ S.card) (h : L.Fits n p) : Book (L.pre n) where
  keys := (ideals n p).map L.decode
  code := L.code
  atom := L.atom
  mem _ := L.decoded_ideals hn h
  ordered := by
    have he := ideals_sorted n p
    rw [← L.keys_back hn p,List.pairwise_map] at he
    exact he
  inside _ hj _ hh := L.code_holds (Subset.trans hj.1 (L.pre_sub hn)) (Subset.trans hh.1 (L.pre_sub hn))
  strict _ _ _ hh hl := L.code_strict hl (Subset.trans hh.1 (L.pre_sub hn))
  immediate _ hj _ hh hl := L.single_iff hj hh (L.pre_sub hn) hl
  edge J hj x hx := by
    have ht := mem_sdiff.mp (choice_iff.mp hx).1
    refine ⟨by rw [L.code_insert ht.2,Nat.add_sub_cancel_left],?_⟩
    rw [atom,L.code_dis (Subset.trans hj.1 (L.pre_sub hn))]
    exact disjoint_singleton_right.mpr ht.2

theorem num_keys (hn : n ≤ S.card) (h : L.Fits n p) :
    (L.book hn h).size = (ideals n p).length := List.length_map _

theorem ready_keys (hn : n ≤ S.card) (h : L.Fits n p) :
    (L.book hn h).keys.map (L.book hn h).code = ideals n p := L.keys_back hn p

theorem ext_occurs (_hn : n ≤ S.card) (hx : x ∈ S \ L.pre n) :
    L.occurs n (down S x) := by
  obtain ⟨hx,hv⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,rfl⟩ := L.onto hx
  exact ⟨i,le_of_not_gt (fun t => hv (L.in_pre t)),hi,rfl⟩

theorem code_enabled (hn : n ≤ S.card) (h : L.Fits n p) (u : Layer)
    (hf : u.forbidden.testBit (L.code A) = false) :
    (L.book hn h).enabled u A := by
  change Nat.beq (Nat.land (Nat.shiftRight u.forbidden (L.code A)) 1) 0 = true
  rw [Nat.beq_eq]
  change (u.forbidden >>> L.code A) &&& 1 = 0
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at hf
  have := Nat.mod_lt (u.forbidden / 2^L.code A) (by decide : 0 < 2)
  omega

end Balance.Line
end
end
