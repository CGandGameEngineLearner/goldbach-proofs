import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartOrderMaps

/- ExteriorWords -/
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

def outside (I : Finset P) (w : List P) := w.filter (fun a => decide (a ∉ I))
def req (I : Finset P) (zs : List P) := I.filter fun a => ∃ z ∈ zs, a < z
def valid (I : Finset P) (zs : List P) := legal zs ∧ ∀ x ∈ zs, x ∉ I

def basket (I : Finset P) (zs : List P) (H : Finset P) :=
  (orders (H ∪ zs.toFinset)).filter fun w => outside I w = zs ∧ req I zs ⊆ H

theorem mem_basket :
    w ∈ basket I zs H ↔ Ext (H ∪ zs.toFinset) w ∧ outside I w = zs ∧ req I zs ⊆ H := by
  simp only [basket,mem_filter,mem_orders]

omit [PartialOrder P] in
theorem out_mem : x ∈ outside I w ↔ x ∈ w ∧ x ∉ I := by
  simp [outside]

omit [PartialOrder P] in
theorem out_empty : outside I w = [] ↔ ∀ x ∈ w, x ∈ I := by
  constructor
  · intro h a ha
    by_contra hn
    exact List.not_mem_nil (a := a) (h ▸ out_mem.mpr ⟨ha,hn⟩)
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨ha,hb⟩ := out_mem.mp ha
    exact hb (h _ ha)

omit [PartialOrder P] in
theorem out_cut (hx : x ∉ I) :
    outside I (u ++ x :: v) = outside I u ++ x :: outside I v := by
  simp [outside,List.filter_append,hx]

theorem out_orders (hw : Ext S w) (I : Finset P) :
    Ext (S \ I) (outside I w) := by
  refine ⟨hw.ok.sub (List.filter_sublist),?_⟩
  ext a
  rw [List.mem_toFinset,out_mem,hw.mem,mem_sdiff]

omit [DecidableEq P] in
theorem req_lower (I : Finset P) (zs : List P) : Lower I (req I zs) := by
  refine ⟨filter_subset _ _,?_⟩
  intro a ha b hb hl
  obtain ⟨z,hz,ht⟩ := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨ha,z,hz,hl.trans_lt ht⟩

omit [DecidableEq P] in
theorem req_mono (h : u.Sublist v) (I : Finset P) : req I u ⊆ req I v := by
  intro a ha
  obtain ⟨ha,z,hz,ht⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,z,h.subset hz,ht⟩

omit [DecidableEq P] in
theorem valid_prev (h : valid I (zs++[x])) : valid I zs :=
  ⟨(legal.append.mp h.1).1,fun _ ha => h.2 _ (List.mem_append_left _ ha)⟩

theorem empty_basket (h : H ⊆ I) : basket I [] H = orders H := by
  ext w
  rw [mem_basket,mem_orders,List.toFinset_nil,union_empty]
  exact ⟨And.left,fun he => ⟨he,out_empty.mpr fun _ hh => h (he.mem.mp hh),by simp [req]⟩⟩

theorem fully_named (hv : valid I zs) (hh : H ⊆ I) (hw : w ∈ basket I zs H) :
    w.toFinset ∩ I = H := by
  rw [(mem_basket.mp hw).1.letters]
  ext a
  simp only [mem_inter,mem_union,List.mem_toFinset]
  exact ⟨fun h => h.1.resolve_right (fun e => hv.2 _ e h.2),fun h => ⟨Or.inl h,hh h⟩⟩

theorem full_basket (hl : I ⊆ S) (hv : Ext (S \ I) zs) :
    basket I zs I = (orders S).filter (fun w => outside I w = zs) := by
  ext w
  rw [mem_basket,hv.letters,union_sdiff_of_subset hl,mem_filter,mem_orders]
  simp only [(req_lower I zs).1,and_true]

theorem valid_orders (hw : Ext (S \ I) zs) : valid I zs :=
  ⟨hw.ok,fun _ h => (mem_sdiff.mp (hw.mem.mp h)).2⟩

end Balance.Exterior
end
end

/- ExteriorCut -/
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

def barrier (I : Finset P) (zs : List P) := ∀ y ∈ zs, ∀ a ∈ I, ¬y ≤ a

theorem shielded (hi : Lower S I) (hw : ∀ x ∈ zs, x ∈ S \ I) :
    barrier I zs := by
  intro y hy a ha he
  obtain ⟨hs,hn⟩ := mem_sdiff.mp (hw y hy)
  exact hn (hi.2 hs ha he)

omit [DecidableEq P] in
theorem last_out (hv : valid I (zs++[x])) : x ∉ I :=
  hv.2 _ (by simp)

theorem req_inside (_h : valid I (zs++[x])) (hu : w ∈ basket I (zs++[x]) H)
    (e : w = u ++ x :: v) (he : outside I u = zs) :
    req I (zs++[x]) ⊆ u.toFinset ∩ I := by
  subst w
  obtain ⟨hw,_,hr⟩ := mem_basket.mp hu
  intro a ha
  have hh := hr ha
  obtain ⟨hi,b,hb,hl⟩ := mem_filter.mp ha
  refine mem_inter.mpr ⟨List.mem_toFinset.mpr ?_,hi⟩
  have hm := hw.mem.mpr (mem_union_left _ hh)
  rcases List.mem_append.mp hm with hu|hr
  · exact hu
  have hn (hg : b ∈ u) := (legal.append.mp hw.ok).2.2 b hg a hr hl.le
  rcases List.mem_append.mp hb with hb|hb
  · have he' : b ∈ outside I u := by rwa [he]
    exact (hn (out_mem.mp he').1).elim
  rw [List.mem_singleton.mp hb] at hl
  rcases List.mem_cons.mp hr with e|e
  · exact (hl.ne e).elim
  exact ((legal.cons.mp (legal.append.mp hw.ok).2.1).1 a e hl.le).elim

theorem cut (hv : valid I (zs++[x])) (hh : Lower I H)
    (hw : w ∈ basket I (zs++[x]) H) :
    ∃ J u v, Lower I J ∧ J ⊆ H ∧ req I (zs++[x]) ⊆ J ∧
      u ∈ basket I zs J ∧ v ∈ orders (H \ J) ∧ u ++ x :: v = w := by
  have he := (mem_basket.mp hw).1
  have hx : x ∈ w := he.mem.mpr (mem_union_right _ (by simp))
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hx
  have ha := (mem_basket.mp hw).2.1
  rw [out_cut (last_out hv)] at ha
  have hZ : Ext (zs++[x]).toFinset (zs++[x]) := ⟨hv.1,rfl⟩
  obtain ⟨hu,hv'⟩ := hZ.cut_eq ha.symm
  have hu' := hu.symm
  have hi := out_empty.mp hv'.symm
  let J := u.toFinset ∩ I
  have hj : J ⊆ H := by
    intro a h
    obtain ⟨hm,hn⟩ := mem_inter.mp h
    have hs := he.parts.1.1 hm
    exact (mem_union.mp hs).resolve_right fun e => hv.2 a (List.mem_toFinset.mp e) hn
  have hj' : Lower I J := by
    refine ⟨inter_subset_right,fun a ha b hb hab => mem_inter.mpr ⟨?_,ha⟩⟩
    exact he.parts.1.2 (mem_union_left _ (hh.2 ha (hj hb) hab)) (mem_inter.mp hb).1 hab
  have hr : req I (zs++[x]) ⊆ J := req_inside hv hw rfl hu'
  refine ⟨J,u,v,hj',hj,hr,mem_basket.mpr ⟨?_,hu',?_⟩,mem_orders.mpr ?_,rfl⟩
  · refine ⟨he.parts.2.1.ok,?_⟩
    ext a
    rw [mem_union,← hu',List.mem_toFinset,List.mem_toFinset,out_mem,show J = u.toFinset ∩ I from rfl,mem_inter]
    simp only [List.mem_toFinset]
    tauto
  · exact Subset.trans (req_mono (List.sublist_append_left ..) I) hr
  · refine ⟨(legal.cons.mp (legal.append.mp he.ok).2.1).2,?_⟩
    ext a
    rw [List.mem_toFinset,mem_sdiff]
    constructor
    · intro hm
      have hn := hi _ hm
      have h₁ := he.mem.mp (List.mem_append_right u (List.mem_cons_of_mem _ hm))
      refine ⟨(mem_union.mp h₁).resolve_right (fun e => hv.2 _ (List.mem_toFinset.mp e) hn),?_⟩
      exact fun h => (legal.append.mp he.ok).2.2 _ (List.mem_toFinset.mp (mem_inter.mp h).1)
        _ (List.mem_cons_of_mem _ hm) le_rfl
    · rintro ⟨h₁,h₂⟩
      have hm := he.mem.mpr (mem_union_left _ h₁)
      rcases List.mem_append.mp hm with e|e
      · exact (h₂ (mem_inter.mpr ⟨List.mem_toFinset.mpr e,hh.1 h₁⟩)).elim
      exact (List.mem_cons.mp e).resolve_left fun h => last_out hv (h ▸ hh.1 h₁)

end Balance.Exterior
end
end

/- ExteriorJoin -/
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

theorem join (hz : valid I (zs++[x])) (hb : barrier I (zs++[x]))
    (hh : Lower I H) (hj : Lower I J) (hs : J ⊆ H) (hr : req I (zs++[x]) ⊆ J)
    (hu : u ∈ basket I zs J) (hv : v ∈ orders (H \ J)) :
    u ++ x::v ∈ basket I (zs++[x]) H := by
  obtain ⟨he,ho,_⟩ := mem_basket.mp hu
  have ht := mem_orders.mp hv
  have hx := last_out hz
  have hv' (a : P) (ha : a ∈ v) := hh.1 (mem_sdiff.mp (ht.mem.mp ha)).1
  have hx' : x ∈ zs++[x] := by simp
  have hh' (b : P) (h : b ∈ v) (a : P) (ha : a ∈ zs++[x]) : ¬b ≤ a := by
    intro hl
    have hn := hv' b h
    have lt := hl.lt_of_ne (fun e => hz.2 a ha (e ▸ hn))
    exact (mem_sdiff.mp (ht.mem.mp h)).2 (hr (mem_filter.mpr ⟨hn,a,ha,lt⟩))
  apply mem_basket.mpr
  refine ⟨⟨legal.append.mpr ⟨he.ok,legal.cons.mpr ⟨fun a h => hh' a h x hx',ht.ok⟩,?_⟩,?_⟩,
    ?_,Subset.trans hr hs⟩
  · intro a ha b h
    rcases mem_union.mp (he.mem.mp ha) with e|e
    · rcases List.mem_cons.mp h with rfl|h
      · exact hb _ hx' _ (hj.1 e)
      exact fun hc => (mem_sdiff.mp (ht.mem.mp h)).2 (hj.2 (hv' b h) e hc)
    · have ha' := List.mem_toFinset.mp e
      rcases List.mem_cons.mp h with rfl|h
      · exact (legal.append.mp hz.1).2.2 a ha' _ List.mem_cons_self
      exact hh' b h a (List.mem_append_left _ ha')
  · ext a
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,he.mem,ht.mem,
      mem_union,mem_sdiff]
    by_cases h : a ∈ J
    · simp [h,hs h]
    simp only [h,not_false_eq_true,and_true,false_or]
    tauto
  · rw [out_cut hx,ho,out_empty.mpr hv']

theorem basket_sum {R : Type} [AddCommMonoid R] {G : Finset (Finset P)}
    (hz : valid I (zs++[x])) (hb : barrier I (zs++[x]))
    (hh : Lower I H) (ok : ∀ J ∈ G, Lower I J)
    (good : ∀ J, Lower I J → req I (zs++[x]) ⊆ J → J ∈ G) (f : List P → R) :
    ∑ w ∈ basket I (zs++[x]) H, f w =
      ∑ J ∈ G with req I (zs++[x]) ⊆ J ∧ J ⊆ H,
        ∑ u ∈ basket I zs J, ∑ v ∈ orders (H \ J), f (u ++ x :: v) := by
  let W := G.filter (fun J => req I (zs++[x]) ⊆ J ∧ J ⊆ H)
  let B := fun J => (basket I zs J) ×ˢ orders (H \ J)
  let flow := fun z : (J : Finset P) × List P × List P => z.2.1 ++ x :: z.2.2
  have maps (z) (hz' : z ∈ W.sigma (α := fun _ => List P × List P) B) :
      flow z ∈ basket I (zs++[x]) H := by
    obtain ⟨h,h'⟩ := mem_sigma.mp hz'
    obtain ⟨hj,hr,hs⟩ := mem_filter.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp h'
    exact join hz hb hh (ok _ hj) hs hr hu hv
  symm
  rw [← show (∑ z ∈ W.sigma (α := fun _ => List P × List P) B, f (flow z)) =
      ∑ J ∈ W, ∑ u ∈ basket I zs J, ∑ v ∈ orders (H \ J), f (u++x::v) by
    rw [sum_sigma]
    exact sum_congr rfl fun j _ => sum_product _ _ (fun q => f (q.1 ++ x :: q.2))]
  apply sum_bij (fun z _ => flow z) maps
  · rintro ⟨J,u,v⟩ h ⟨K,u',v'⟩ h' e
    have ht := (mem_basket.mp (maps _ h)).1
    obtain ⟨rfl,rfl⟩ := Ext.cut_eq (u := u) (v := v) (x := x) ht (m := u') (t := v') e
    have hu := (mem_product.mp (mem_sigma.mp h).2).1
    have hu' := (mem_product.mp (mem_sigma.mp h').2).1
    have hj := (mem_filter.mp (mem_sigma.mp h).1).1
    have hk := (mem_filter.mp (mem_sigma.mp h').1).1
    have he : J = K := (fully_named (valid_prev hz) (ok _ hj).1 hu).symm.trans
      (fully_named (valid_prev hz) (ok _ hk).1 hu')
    rw [he]
  · intro w hw
    obtain ⟨J,u,v,hj,hs,hr,hu,hv,rfl⟩ := cut hz hh hw
    exact ⟨⟨J,u,v⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨good J hj hr,hr,hs⟩,
      mem_product.mpr ⟨hu,hv⟩⟩,rfl⟩
  · exact fun _ _ => rfl

end Balance.Exterior
end
end

/- MatrixProduct -/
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

open Finset
open scoped Classical
noncomputable section
namespace Balance.Matrix
variable {α : Type} [SemilatticeSup α]

namespace Table
variable (D : Table α) {x y : Vec α} {k h i j b : α} {c : ℝ} {w : List α}

def edge (j h : α) := D.entry j h + (if j = h then ((1,0) : Pair) else 0)

theorem combine_edge (x : Vec α) (j h : α) : combine (D.edge j h) (x j) =
    combine (D.entry j h) (x j) + if j = h then x h else 0 := by
  by_cases h' : j = h
  · subst j
    ext <;> simp [combine,edge] <;> ring
  · simp [edge,h']

theorem as_sum (hh : h ∈ D.keys) (k : α) (x : Vec α) :
    D.step k x h = ∑ j ∈ D.keys with k ≤ j ∧ j ≤ h, combine (D.edge j h) (x j) := by
  simp only [combine_edge,sum_add_distrib,step,Pi.add_apply,diff,action]
  rw [sum_ite_eq',add_comm]
  apply congrArg₂ (· + ·)
  · rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases he : j ≤ h
    · by_cases hl : k ≤ j
      · simp only [he,hl,choose,ite_true,true_and]
      · simp only [he,hl,choose,ite_true,ite_false,false_and,combine_zero]
    · simp [he]
  · simp [choose,hh]

end Table

theorem combine_sum {β : Type} (x : Pair) (U : Finset β) (f : β → Pair) :
    combine x (∑ u ∈ U, f u) = ∑ u ∈ U, combine x (f u) := by
  ext <;> simp only [combine,Prod.fst_sum,Prod.snd_sum,mul_sum,sum_add_distrib]

namespace Table

end Table

end Balance.Matrix
end
end

/- ExteriorValue -/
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

namespace Tariff
variable (t : Tariff P) (L : Finset P → ℝ)

def jump (J H : Finset P) : Pair :=
  (count (H \ J), t.travel J H + count (H \ J)*(t.rate J + L H - L J))

def startAt (H : Finset P) : Pair :=
  (count H,t.travel ∅ H + count H*(t.start + L H) - t.tax ∅ H)

def value (I : Finset P) (zs : List P) : Vec (Finset P) :=
  fun H => ∑ w ∈ basket I zs H, ((1,t.total I w + L H) : Pair)

theorem start_value (hh : H ⊆ I) : t.value L I [] H = t.startAt L H := by
  rw [value,empty_basket hh,startAt]
  apply Prod.ext
  · simp [Prod.fst_sum,count]
  · simp only [Prod.snd_sum,travel,tax,sdiff_empty,count]
    rw [sum_congr (s₂ := orders H) rfl (g := fun w =>
      fare t.named ∅ w + (t.start+L H) - (fare t.take ∅ w + t.stop H))
      (fun w hw => by rw [t.start_total (mem_orders.mp hw) hh];ring)]
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]

theorem end_value (hh : H ⊆ I) (hu : u ∈ basket I zs J)
    (hj : J ⊆ H) (hz : valid I (zs++[x])) :
    ∑ v ∈ orders (H \ J), ((1,t.total I (u++x::v) + L H) : Pair) =
      combine (t.jump L J H) (1,t.total I u + L J) := by
  apply Prod.ext
  · simp [Prod.fst_sum,combine,jump,count]
  · simp only [Prod.snd_sum,combine,jump,travel,count]
    have hm := fully_named (valid_prev hz) (Subset.trans hj hh) hu
    rw [sum_congr (s₂ := orders (H \ J)) rfl (g := fun v =>
      fare t.named J v + (t.total I u + t.rate J + L H)) (fun v hv => by
        rw [t.split_total (last_out hz) (fun _ h => hh (mem_sdiff.mp ((mem_orders.mp hv).mem.mp h)).1) hm]
        ring)]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    ring

theorem stage_value (hh : H ⊆ I) (hj : J ⊆ H) (hz : valid I (zs++[x])) :
    ∑ u ∈ basket I zs J, ∑ v ∈ orders (H \ J), ((1,t.total I (u++x::v) + L H) : Pair) =
      combine (t.jump L J H) (t.value L I zs J) := by
  rw [value,combine_sum]
  exact sum_congr rfl fun _ hu => t.end_value L hh hu hj hz

end Tariff

structure Model (D : Table (Finset P)) (I : Finset P) (t : Tariff P) (L : Finset P → ℝ) : Prop where
  top : D.top = I
  final : L I = shift
  ideal : ∀ J ∈ D.keys, Lower I J
  upper : ∀ J ∈ D.keys, ∀ H, Lower I H → J ⊆ H → H ∈ D.keys
  transfer : ∀ J ∈ D.keys, ∀ H ∈ D.keys, J ⊆ H → D.edge J H = t.jump L J H

namespace Model
variable {t : Tariff P} {L : Finset P → ℝ} {D : Table (Finset P)} (M : Model D I t L)
include M

theorem advance (hz : valid I (zs++[x])) (hb : barrier I (zs++[x]))
    (hr : req I (zs++[x]) ∈ D.keys) (hh : H ∈ D.keys) :
    t.value L I (zs++[x]) H = D.step (req I (zs++[x])) (t.value L I zs) H := by
  rw [D.as_sum hh,Tariff.value,basket_sum hz hb (M.ideal H hh) M.ideal (M.upper _ hr)]
  apply sum_congr
  · ext J
    simp only [mem_filter]
  intro J hj
  simp only [mem_filter] at hj
  have hm := hj
  rw [M.transfer J hm.1 H hh hm.2.2]
  exact t.stage_value L (M.ideal H hh).1 hm.2.2 hz

end Model

end Balance.Exterior
end
end

/- FarePaths -/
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

def choices (I J : Finset P) := (I \ J).filter (available (I \ J))

theorem choice_iff : x ∈ choices I J ↔ available (I \ J) x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

theorem choice_spec (hj : Lower I J) (hx : x ∉ J) :
    x ∈ choices I J ↔ Lower I (insert x J) := by
  rw [choice_iff]
  constructor
  · intro h
    refine ⟨insert_subset (mem_sdiff.mp h.1).1 hj.1,?_⟩
    intro a ha b hb e
    rcases mem_insert.mp hb with rfl|h
    · by_cases hm : a ∈ J
      · exact mem_insert_of_mem hm
      exact mem_insert.mpr (.inl (h.2 _ (mem_sdiff.mpr ⟨ha,hm⟩) e))
    exact mem_insert_of_mem (hj.2 ha h e)
  intro h
  refine ⟨mem_sdiff.mpr ⟨h.1 (mem_insert_self ..),hx⟩,?_⟩
  intro a ha e
  exact (mem_insert.mp (h.2 (mem_sdiff.mp ha).1 (mem_insert_self ..) e)).resolve_right
    (mem_sdiff.mp ha).2

theorem choices_cut (hh : Lower I H) :
    choices H J = (choices I J).filter (· ∈ H) := by
  ext x
  rw [mem_filter,choice_iff,choice_iff]
  constructor
  · intro h
    obtain ⟨hx,hn⟩ := mem_sdiff.mp h.1
    refine ⟨⟨mem_sdiff.mpr ⟨hh.1 hx,hn⟩,?_⟩,hx⟩
    intro a ha e
    obtain ⟨hm,he⟩ := mem_sdiff.mp ha
    exact h.2 a (mem_sdiff.mpr ⟨hh.2 hm hx e,he⟩) e
  rintro ⟨h,hx⟩
  refine ⟨mem_sdiff.mpr ⟨hx,(mem_sdiff.mp h.1).2⟩,fun a ha e => ?_⟩
  obtain ⟨hm,he⟩ := mem_sdiff.mp ha
  exact h.2 a (mem_sdiff.mpr ⟨hh.1 hm,he⟩) e

omit [PartialOrder P] in
theorem cut_after (H J : Finset P) (x : P) :
    H \ insert x J = (H \ J).erase x := by
  ext z
  simp only [mem_sdiff,mem_insert,mem_erase]
  tauto

theorem fare_sum (hn : ¬H ⊆ J) (f : List P → ℝ) :
    ∑ w ∈ orders (H \ J), f w =
      ∑ x ∈ choices H J, ∑ v ∈ orders (H \ insert x J), f (x::v) := by
  rw [av_eq',av_head (sdiff_nonempty.mpr hn),mul_sum,choices,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : available (H \ J) x
  · rw [ite_eq_left h,← mul_assoc,mul_comm _ (startP _ _),show startP (H \ J) x * ((orders (H \ J)).card : ℝ) = _ from startP_eq h,cut_after,av_eq']
    rfl
  rw [ite_eq_right h,startP_zero h,zero_mul,mul_zero]

theorem count_sum (hn : ¬H ⊆ J) :
    count (H \ J) = ∑ x ∈ choices H J, count (H \ insert x J) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,count] using fare_sum hn (fun _ => 1)

end Balance.Exterior
end
end

/- FareLedger -/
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

namespace Tariff
def extra : ℝ := 2^76

variable (t : Tariff P) (q : Finset P → ℝ)

def height (J : Finset P) := q J - t.start + J.card * extra

def earn (J H : Finset P) :=
  if J ⊆ H then ((count (H \ J),t.travel J H +
    count (H \ J)*(q H + (H.card - (J.card : ℝ))*extra)) : Pair) else 0

def debt (J H : Finset P) : ℝ := if J ⊆ H then t.tax J H else 0

def beginAt (J : Finset P) := ((1,q J) : Pair)

theorem earn_diag (J : Finset P) : t.earn q J J = beginAt q J := by
  simp [earn,travel,orders_empty,count_empty,beginAt,fare]

theorem debt_diag (J : Finset P) : t.debt J J = t.stop J := by
  simp [debt,tax,orders_empty,fare]

theorem earn_zero (hn : ¬J ⊆ H) : t.earn q J H = 0 := ite_eq_right hn
theorem debt_zero (hn : ¬J ⊆ H) : t.debt J H = 0 := ite_eq_right hn

theorem earn_start (H : Finset P) :
    t.startAt (t.height q) H = t.earn q ∅ H - (0,t.debt ∅ H) := by
  ext <;> simp [height,earn,startAt,debt] ; ring_nf; simp

theorem earn_jump (hj : J ⊆ H) :
    t.jump (t.height q) J H = combine (1,t.rate J - q J) (t.earn q J H) := by
  ext <;> simp [jump,height,earn,combine,hj] ; ring

theorem travel_sum (hn : ¬H ⊆ J) :
    t.travel J H = ∑ x ∈ choices H J,
      (t.named J x*count (H \ insert x J) + t.travel (insert x J) H) := by
  rw [travel,fare_sum hn]
  apply sum_congr rfl
  intro x _
  simp only [fare,sum_add_distrib,sum_const,nsmul_eq_mul,travel,count,mul_comm]

theorem tax_sum (hn : ¬H ⊆ J) :
    t.tax J H = ∑ x ∈ choices H J,
      (t.tax (insert x J) H + t.take J x*count (H \ insert x J)) := by
  rw [tax,fare_sum hn]
  apply sum_congr rfl
  intro x _
  simp only [fare,sum_add_distrib,sum_const,nsmul_eq_mul,tax,count]
  ring

theorem earn_cut (hn : ¬H ⊆ J) (hj : J ⊆ H) :
    t.earn q J H = ∑ x ∈ choices H J,
      combine (1,extra + t.named J x) (t.earn q (insert x J) H) := by
  rw [earn,ite_eq_left hj,t.travel_sum hn,count_sum hn,sum_mul,← sum_add_distrib]
  ext
  · rw [Prod.fst_sum]
    apply sum_congr rfl
    intro x hx
    have hi := insert_subset (mem_sdiff.mp (choice_iff.mp hx).1).1 hj
    simp [combine,earn,hi]
  · rw [Prod.snd_sum]
    apply sum_congr rfl
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (choice_iff.mp hx).1
    simp only [combine,earn,ite_eq_left (insert_subset h₁ hj),card_insert_of_notMem h₂]
    push_cast
    ring

theorem debt_cut (hn : ¬H ⊆ J) (hj : J ⊆ H) :
    t.debt J H = ∑ x ∈ choices H J, (t.debt (insert x J) H +
      t.take J x*(t.earn q (insert x J) H).1) := by
  rw [debt,ite_eq_left hj,t.tax_sum hn]
  apply sum_congr rfl
  intro x hx
  have hi := insert_subset (mem_sdiff.mp (choice_iff.mp hx).1).1 hj
  rw [debt,earn,ite_eq_left hi,ite_eq_left hi]

end Tariff

end Balance.Exterior
end
end

/- FareRecur -/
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

theorem by_choices {V : Type} [AddCommMonoid V] (hh : Lower I H) (F : V) (g : P → V)
    (hz : ∀ x ∈ choices I J, ¬insert x J ⊆ H → g x = 0)
    (ho : ¬ J ⊆ H → F = 0)
    (he : (J ⊆ H) → ¬H ⊆ J → F = ∑ x ∈ choices H J, g x) :
    (if J = H then 0 else F) = ∑ x ∈ choices I J, g x := by
  by_cases hn : J = H
  · rw [ite_eq_left hn]
    symm
    apply sum_eq_zero
    intro x hx
    exact hz x hx (fun h => (mem_sdiff.mp (choice_iff.mp hx).1).2 (hn.symm ▸ h (mem_insert_self ..)))
  rw [ite_eq_right hn]
  by_cases hj : J ⊆ H
  · rw [he hj (fun h => hn (Subset.antisymm hj h)),choices_cut hh,sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases h : x ∈ H
    · exact ite_eq_left h
    rw [ite_eq_right h,hz x hx (fun e => h (e (mem_insert_self ..)))]
  rw [ho hj]
  symm
  exact sum_eq_zero fun x hx => hz x hx (fun e => hj (Subset.trans (subset_insert ..) e))

namespace Tariff
variable (t : Tariff P) (q : Finset P → ℝ)

def ahead (J H : Finset P) : Pair := if J = H then 0 else t.earn q J H

theorem ahead_sum (hh : Lower I H) (J : Finset P) :
    t.ahead q J H = ∑ x ∈ choices I J,
      combine (1,extra+t.named J x) (t.earn q (insert x J) H) := by
  apply by_choices hh _ _ _ (t.earn_zero q) (fun hj hn => t.earn_cut q hn hj)
  intro x _ hn
  rw [t.earn_zero q hn,combine_zero]

theorem earn_sum (J H : Finset P) :
    t.earn q J H = t.ahead q J H + (if J = H then beginAt q J else 0) := by
  by_cases h : J = H
  · simp [ahead,h,t.earn_diag]
  simp [ahead,h]

theorem debt_sum (hh : Lower I H) (J : Finset P) :
    t.debt J H = (∑ x ∈ choices I J,
      (t.debt (insert x J) H + t.take J x*(t.earn q (insert x J) H).1)) +
      (if J = H then t.stop J else 0) := by
  have he := by_choices (J := J) hh (t.debt J H) (fun x =>
    t.debt (insert x J) H + t.take J x*(t.earn q (insert x J) H).1)
    (fun x _ hn => by simp [t.debt_zero hn,t.earn_zero q hn])
    t.debt_zero (fun hj hn => t.debt_cut q hn hj)
  rw [← he]
  split
  · rename_i h
    simp [h,t.debt_diag]
  simp

end Tariff

end Balance.Exterior
end
end

/- Book -/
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

structure Book (I : Finset P) where
  keys : List (Finset P)
  code : Finset P → ℕ
  atom : P → ℕ
  mem : ∀ J, J ∈ keys ↔ Lower I J
  ordered : keys.Pairwise (fun J H => code J < code H)
  inside : ∀ J, Lower I J → ∀ H, Lower I H → (holds (code J) (code H) = true ↔ J ⊆ H)
  strict : ∀ J, Lower I J → ∀ H, Lower I H → J ⊂ H → code J < code H
  immediate : ∀ J, Lower I J → ∀ H, Lower I H → J ⊂ H →
    (single (code H - code J) = true ↔ ∃ x ∈ choices I J, insert x J = H)
  edge : ∀ J, Lower I J → ∀ x ∈ choices I J,
    code (insert x J) - code J = atom x ∧ dis (code J) (atom x) = true

omit [DecidableEq P] in
theorem lower_self (I : Finset P) : Lower I I := ⟨Subset.rfl,fun _ h _ _ _ => h⟩

omit [DecidableEq P] in
theorem lower_nil (I : Finset P) : Lower I ∅ := ⟨empty_subset _,fun _ _ _ h => False.elim (notMem_empty _ h)⟩

namespace Book
variable (F : Book I)

def size := F.keys.length
def ix (J : Finset P) := F.keys.idxOf J
def after (J : Finset P) := F.keys.drop (F.ix J+1)

theorem nd : F.keys.Nodup := F.ordered.imp (fun {_ _} h e => h.ne (congrArg _ e))

theorem atKey (hi : i < F.size) : Lower I F.keys[i] := (F.mem _).mp (List.getElem_mem hi)

theorem goodIx (hj : Lower I J) : F.ix J < F.size := List.idxOf_lt_length_iff.mpr ((F.mem J).mpr hj)

theorem ix_eq (hj : Lower I J) : F.ix J = F.ix H ↔ J = H := List.idxOf_inj ((F.mem _).mpr hj)

theorem get_ix (hj : Lower I J) : F.keys[F.ix J]'(F.goodIx hj) = J :=
  List.getElem_idxOf (F.goodIx hj)

theorem ix_lt (hj : Lower I J) (hh : Lower I H) :
    F.ix J < F.ix H ↔ F.code J < F.code H := by
  have hf : ∀ J H, Lower I J → Lower I H → F.ix J < F.ix H → F.code J < F.code H := by
    intro J H hj hh h
    have he := List.pairwise_iff_getElem.mp F.ordered _ _ (F.goodIx hj) (F.goodIx hh) h
    rw [F.get_ix hj,F.get_ix hh] at he
    exact he
  refine ⟨hf J H hj hh,fun h => ?_⟩
  rcases lt_trichotomy (F.ix J) (F.ix H) with hl|he|hl
  · exact hl
  · exact (h.ne (congrArg _ ((F.ix_eq hj).mp he))).elim
  exact (h.not_ge (hf H J hh hj hl).le).elim

theorem strict_ix (hj : Lower I J) (hh : Lower I H) (hl : J ⊂ H) : F.ix J < F.ix H :=
  (F.ix_lt hj hh).mpr (F.strict J hj H hh hl)

theorem last_ix : F.ix I = F.size - 1 := by
  have h := F.goodIx (lower_self I)
  by_contra hn
  have hp : F.size-1 < F.size := by omega
  have hh := F.atKey hp
  have hh' : F.ix F.keys[F.size-1] = F.size - 1 := F.nd.idxOf_getElem _ hp
  have hne : F.keys[F.size-1] ≠ I := fun he => hn ((congrArg F.ix he.symm).trans hh')
  have hl := F.strict_ix hh (lower_self I) (ssubset_of_subset_of_ne hh.1 hne)
  omega

theorem first_ix : F.ix ∅ = 0 := by
  have h := F.goodIx (lower_nil I)
  by_contra hn
  have hp : 0 < F.size := by omega
  have hh := F.atKey hp
  have hh' : F.ix F.keys[0] = 0 := F.nd.idxOf_getElem _ hp
  have hne : ∅ ≠ F.keys[0] := fun he => hn ((congrArg F.ix he).trans hh')
  have hl := F.strict_ix (lower_nil I) hh (ssubset_of_subset_of_ne (empty_subset _) hne)
  omega

end Book

end Balance.Packet
end
end
