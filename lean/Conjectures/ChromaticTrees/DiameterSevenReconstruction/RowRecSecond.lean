import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecThreeRows

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecNeighbors
/-!
# Size-two rows as edges, including loops

The neighbor multiset at i contains j once per edge {i,j}, with loops
counted twice. Its weighted sum is the polarized quadratic moment less
the contribution of the vertex itself.
-/

noncomputable section
namespace D7.RowRec

def neighbors (W : Side) (i : ℕ) : Row :=
  (W.map (fun c => c.count i • c.erase i)).sum

lemma neighbors_add (W U : Side) (i : ℕ) :
    neighbors (W+U) i=neighbors W i+neighbors U i := by simp [neighbors]

lemma neighbors_cons (c : Row) (W : Side) (i : ℕ) :
    neighbors (c ::ₘ W) i=c.count i • c.erase i+neighbors W i := by simp [neighbors]

lemma neighbor_symmetry (W : Side) (i j : ℕ) :
    (neighbors W i).count j=(neighbors W j).count i := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors]
  | cons c W ih =>
    by_cases he : i=j
    · rw [he]
    · rw [neighbors_cons,neighbors_cons,Multiset.count_add,Multiset.count_add,
        Multiset.count_nsmul,Multiset.count_nsmul,Multiset.count_erase_of_ne he,
        Multiset.count_erase_of_ne (Ne.symm he),ih,Nat.mul_comm]

lemma neighbor_form (W : Side) (i : ℕ) (v : Vector) :
    mixed W v (coordinate i) 1 1 =
      form v (neighbors W i) + (W.sum.count i : ℚ)*v i := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors,form,mixed]
  | cons c W ih =>
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,ih,pow_one,pow_one,
      form_coordinate,neighbors_cons,Multiset.sum_cons,Multiset.count_add,Nat.cast_add]
    have add : form v (c.count i • c.erase i+neighbors W i) =
        (c.count i : ℚ)*form v (c.erase i)+form v (neighbors W i) := by
      simp [form,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]
    rw [add]
    by_cases hi : i∈c
    · have he : form v c=v i+form v (c.erase i) := by
        calc
          _ = form v (i ::ₘ c.erase i) := by rw [Multiset.cons_erase hi]
          _ = _ := by simp [form]
      rw [he]; ring
    · rw [Multiset.count_eq_zero.mpr hi,Nat.cast_zero]; ring

variable {W U : Side} {i j : ℕ}

lemma rowsOf.tail {p : ℕ} {c : Row} (h : rowsOf p (c ::ₘ W)) : rowsOf p W :=
  fun d hd => h d (Multiset.mem_cons.mpr (Or.inr hd))

lemma edge_volume (sw : rowsOf 2 W) : W.sum.card=2*W.card := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons c W ih =>
    rw [Multiset.sum_cons,Multiset.card_add,sw c (by simp),ih sw.tail,Multiset.card_cons]
    omega

lemma neighbor_degree (sw : rowsOf 2 W) (i : ℕ) :
    (neighbors W i).card=W.sum.count i := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors]
  | cons c W ih =>
    rw [neighbors_cons,Multiset.card_add,Multiset.card_nsmul,ih sw.tail,
      Multiset.sum_cons,Multiset.count_add]
    by_cases hi : i∈c
    · rw [Multiset.card_erase_of_mem hi,sw c (by simp)]; simp
    · rw [Multiset.count_eq_zero.mpr hi,zero_mul]

lemma neighbor_edge (sw : rowsOf 2 W) (hm : j∈neighbors W i) : ({i,j}:Row)∈W := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors] at hm
  | cons c W ih =>
    rw [neighbors_cons,Multiset.mem_add,Multiset.mem_nsmul] at hm
    apply Multiset.mem_cons.mpr
    rcases hm with ⟨hi,hj⟩|h
    · have he := Multiset.count_ne_zero.mp hi
      have hc := Multiset.card_erase_add_one he
      rw [sw c (by simp)] at hc
      obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (show (c.erase i).card=1 by omega)
      rw [hx,Multiset.mem_singleton] at hj
      have eq := Multiset.cons_erase he
      rw [hx,←hj] at eq
      exact Or.inl eq
    · exact Or.inr (ih sw.tail h)

lemma neighbor_label (sw : rowsOf 2 W) (hm : j∈neighbors W i) : j∈W.sum := by
  have he := neighbor_edge sw hm
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [Multiset.sum_cons,Multiset.mem_add]
  exact Or.inl (by simp)

lemma reciprocal_injective : Function.Injective reciprocal := inv_injective.comp Nat.cast_injective

structure EdgeResidual (W U : Side) : Prop where
  sw : rowsOf 2 W
  su : rowsOf 2 U
  nonempty : W≠0
  cap : W.card≤3
  agg : W.sum=U.sum
  disjoint : ∀ c∈W, c∉U
  same : ∀ i, form reciprocal (neighbors W i)=form reciprocal (neighbors U i)

lemma EdgeResidual.separate (e : EdgeResidual W U) (hi : j∈neighbors W i) :
    j∉neighbors U i :=
  fun h => e.disjoint _ (neighbor_edge e.sw hi) (neighbor_edge e.su h)

lemma EdgeResidual.degrees (e : EdgeResidual W U) (i : ℕ) :
    (neighbors W i).card=(neighbors U i).card := by
  rw [neighbor_degree e.sw,neighbor_degree e.su,e.agg]

lemma EdgeResidual.at_least_two (e : EdgeResidual W U) (hi : i∈W.sum) :
    2≤W.sum.count i := by
  by_contra! h
  have pos := Multiset.count_pos.mpr hi
  have hc : (neighbors W i).card=1 := by rw [neighbor_degree e.sw]; omega
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp hc
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp ((e.degrees i).symm.trans hc)
  have he := e.same i
  rw [ha,hb] at he
  have eq : a=b := reciprocal_injective (by simpa [form] using he)
  exact e.separate (i:=i) (j:=a) (by rw [ha]; simp) (by rw [hb,eq]; simp)

end D7.RowRec
end

-- Original module D7.RowRecEdgeCard
/-!
# Counting the vertices of a residual three-edge comparison

Equality of the reciprocal neighbor sums is impossible on one or two
vertices after cancellation. Each remaining vertex uses two incidences,
so precisely three vertices would have to remain, all of degree two.
-/

noncomputable section
namespace D7.RowRec

lemma form_all (v : Vector) {L : Row} {a : ℕ} (h : ∀ x∈L, x=a) :
    form v L=(L.card:ℚ)*v a := by
  have he : L.map v=L.map (fun _ => v a) :=
    Multiset.map_congr rfl (fun x hx => congrArg v (h x hx))
  rw [form,he,←form,form_const]

variable {W U : Side}

lemma EdgeResidual.some (e : EdgeResidual W U) : W.sum.toFinset.Nonempty := by
  rw [Multiset.toFinset_nonempty,←Multiset.card_pos,edge_volume e.sw]
  exact Nat.mul_pos (by decide) (Multiset.card_pos.mpr e.nonempty)

lemma EdgeResidual.right_label (e : EdgeResidual W U) {i j : ℕ} (h : j∈neighbors U i) :
    j∈W.sum := by
  rw [e.agg]
  exact neighbor_label e.su h

lemma EdgeResidual.many (e : EdgeResidual W U) : 3≤W.sum.toFinset.card := by
  obtain ⟨i,hi⟩ := e.some
  have hd : 0<(neighbors W i).card := by
    rw [neighbor_degree e.sw]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hd)
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (hd.trans_eq (e.degrees i)))
  have hxy : x≠y := fun h => e.separate hx (h.symm ▸ hy)
  by_contra! less
  have sub : ({x,y} : Finset ℕ) ⊆ W.sum.toFinset := by
    intro t ht
    rcases (show t=x ∨ t=y by simpa using ht) with rfl|rfl
    · exact Multiset.mem_toFinset.mpr (neighbor_label e.sw hx)
    · exact Multiset.mem_toFinset.mpr (e.right_label hy)
  have all := Finset.eq_of_subset_of_card_le sub (by simp [hxy]; omega)
  have either {t : ℕ} (ht : t∈W.sum) : t=x ∨ t=y := by
    have h := Multiset.mem_toFinset.mpr ht
    rw [←all] at h
    simpa using h
  have left : ∀ t∈neighbors W i, t=x := by
    intro t ht
    exact (either (neighbor_label e.sw ht)).resolve_right (fun h => e.separate ht (h.symm ▸ hy))
  have right : ∀ t∈neighbors U i, t=y := by
    intro t ht
    exact (either (e.right_label ht)).resolve_left (fun h => e.separate hx (h ▸ ht))
  have eq := e.same i
  rw [form_all reciprocal left,form_all reciprocal right,←e.degrees] at eq
  exact hxy (reciprocal_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') eq))

lemma EdgeResidual.support_card (e : EdgeResidual W U) : W.sum.toFinset.card=3 := by
  have low : ∑ _i ∈ W.sum.toFinset, 2 ≤ ∑ i ∈ W.sum.toFinset, W.sum.count i :=
    Finset.sum_le_sum (fun _ hi => e.at_least_two (Multiset.mem_toFinset.mp hi))
  rw [Finset.sum_const,smul_eq_mul,
    Multiset.sum_count_eq_card (fun _ => Multiset.mem_toFinset.mpr),edge_volume e.sw] at low
  have := e.cap
  have := e.many
  omega

lemma EdgeResidual.degree_two (e : EdgeResidual W U) {i : ℕ} (hi : i∈W.sum) :
    (neighbors W i).card=2 := by
  rw [neighbor_degree e.sw]
  apply le_antisymm _ (e.at_least_two hi)
  by_contra! gt
  have h : ∑ _i ∈ W.sum.toFinset, 2 < ∑ i ∈ W.sum.toFinset, W.sum.count i :=
    Finset.sum_lt_sum (fun _ hm => e.at_least_two (Multiset.mem_toFinset.mp hm))
      ⟨i,Multiset.mem_toFinset.mpr hi,gt⟩
  rw [Finset.sum_const,smul_eq_mul,e.support_card,
    Multiset.sum_count_eq_card (fun _ => Multiset.mem_toFinset.mpr),edge_volume e.sw] at h
  have := e.cap
  omega

end D7.RowRec
end

-- Original module D7.RowRecEdgeMiddle
/-!
# The remaining three-edge possibility is impossible

On three labels, two disjoint neighbor pairs with the same reciprocal
sum must consist of a double label and the other two labels. The doubled
label is uniquely determined by the average of all three reciprocals.
Using the same doubled label at every vertex violates edge symmetry.
-/

noncomputable section
namespace D7.RowRec

def doubled (S : Finset ℕ) (R : Row) : Prop :=
  ∃ m∈S, 3*reciprocal m=∑ j ∈ S, reciprocal j ∧
    ∀ j∈S, R.count j=if j=m then 2 else 1

lemma doubled_left {S : Finset ℕ} {a b c d : ℕ} (hS : S.card=3)
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (ne : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (same : reciprocal a+reciprocal b=reciprocal c+reciprocal d) :
    doubled S (({a,b}:Row)+{c,d}) := by
  have sub : ({a,b,c} : Finset ℕ) ⊆ S := by
    intro j hj
    rcases (show j=a ∨ j=b ∨ j=c by simpa using hj) with rfl|rfl|rfl <;> assumption
  have all := Finset.eq_of_subset_of_card_le sub (by simp [hS,ne,ac,bc])
  have eq : d=c := by
    rw [←all] at hd
    simpa [ad.symm,bd.symm] using hd
  subst d
  refine ⟨c,hc,?_,?_⟩
  · rw [←all,Finset.sum_insert (by simp [ne,ac] : a ∉ ({b,c}:Finset ℕ)),Finset.sum_pair bc]
    linarith
  · intro j hj
    rw [←all] at hj
    rcases (show j=a ∨ j=b ∨ j=c by simpa using hj) with rfl|rfl|rfl <;>
      simp [ne,ac,bc,ne.symm,ac.symm,bc.symm]

lemma disjoint_doubled {S : Finset ℕ} {X Y : Row} (hS : S.card=3)
    (xs : ∀ j∈X, j∈S) (ys : ∀ j∈Y, j∈S) (xc : X.card=2) (yc : Y.card=2)
    (sep : ∀ j∈X, j∉Y) (same : form reciprocal X=form reciprocal Y) :
    doubled S (X+Y) := by
  obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp xc
  obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp yc
  have ha := xs a (by simp)
  have hb := xs b (by simp)
  have hc := ys c (by simp)
  have hd := ys d (by simp)
  have ac : a≠c := fun h => sep a (by simp) (by simp [h])
  have ad : a≠d := fun h => sep a (by simp) (by simp [h])
  have bc : b≠c := fun h => sep b (by simp) (by simp [h])
  have bd : b≠d := fun h => sep b (by simp) (by simp [h])
  have he : reciprocal a+reciprocal b=reciprocal c+reciprocal d := by
    simpa [form] using same
  by_cases hab : a=b
  · have hcd : c≠d := by
      intro hcd
      rw [hab,hcd] at he
      exact bd (reciprocal_injective (by linarith))
    rw [add_comm]
    exact doubled_left hS hc hd ha hb hcd ac.symm bc.symm ad.symm bd.symm he.symm
  · exact doubled_left hS ha hb hc hd hab ac ad bc bd he

variable {W U : Side}

theorem EdgeResidual.impossible (e : EdgeResidual W U) : False := by
  let S := W.sum.toFinset
  have hS : S.card=3 := e.support_card
  have each (i : ℕ) (hi : i∈S) : doubled S (neighbors W i+neighbors U i) :=
    disjoint_doubled hS
      (fun j hj => Multiset.mem_toFinset.mpr (neighbor_label e.sw hj))
      (fun j hj => Multiset.mem_toFinset.mpr (e.right_label hj))
      (e.degree_two (Multiset.mem_toFinset.mp hi))
      ((e.degrees i).symm.trans (e.degree_two (Multiset.mem_toFinset.mp hi)))
      (fun _ hi => e.separate hi) (e.same i)
  obtain ⟨a,ha⟩ := e.some
  obtain ⟨m,hm,avg,_⟩ := each a ha
  have counts (i j : ℕ) (hi : i∈S) (hj : j∈S) :
      (neighbors (W+U) i).count j=if j=m then 2 else 1 := by
    obtain ⟨x,_,val,h⟩ := each i hi
    have eq : x=m := reciprocal_injective (by linarith)
    rw [neighbors_add,←eq,h j hj]
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(S.erase m).card by
    rw [Finset.card_erase_of_mem hm,hS]; decide)
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hb
  have he := neighbor_symmetry (W+U) b m
  rw [counts b m mem hm,counts m b hm mem,ite_eq_left rfl,ite_eq_right ne] at he
  omega

lemma zero_polar (sw : rowsOf 2 W) (v : Vector) :
    mixed W (reciprocalPower 0) v 1 1=2*form v W.sum := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,form]
  | cons c W ih =>
    have h : form (reciprocalPower 0) c=2 := by
      rw [show reciprocalPower 0=(fun _ => 1) by funext i; simp [reciprocalPower],
        form_const,sw c (by simp)]; norm_num
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,ih sw.tail,h,pow_one,pow_one,
      Multiset.sum_cons,show form v (c+W.sum)=form v c+form v W.sum by simp [form]]
    ring

theorem weak_three_pairs (sw : rowsOf 2 W) (su : rowsOf 2 U)
    (card : W.card=3) (agg : W.sum=U.sum) (ne : W≠U) : halfDetected W U 2 := by
  refine ⟨1,by decide,rfl,?_,?_⟩
  · intro i hi v
    rw [show i=0 by omega,bilinearChange,zero_polar sw,zero_polar su,agg,sub_self]
  by_contra! bad
  have hform (i : ℕ) : form reciprocal (neighbors W i)=form reciprocal (neighbors U i) := by
    have h := bad (coordinate i)
    rw [bilinearChange,show reciprocalPower 1=reciprocal by funext j; simp [reciprocalPower],
      neighbor_form,neighbor_form,agg,sub_eq_zero,add_right_cancel_iff] at h
    exact h
  have hc : W.card=U.card := by
    have h := congrArg Multiset.card agg
    rw [edge_volume sw,edge_volume su] at h
    omega
  apply EdgeResidual.impossible (W:=W-U) (U:=U-W)
  refine ⟨fun c h => sw c (Multiset.mem_of_le (Multiset.sub_le_self _ _) h),
    fun c h => su c (Multiset.mem_of_le (Multiset.sub_le_self _ _) h),
    side_residual hc ne,(Multiset.card_le_card (Multiset.sub_le_self _ _)).trans card.le,?_,
    fun _ h => no_common h,?_⟩
  · apply add_right_cancel (b:=(W∩U).sum)
    rw [←Multiset.sum_add,←Multiset.sum_add,Multiset.sub_add_inter,Multiset.inter_comm,
      Multiset.sub_add_inter,agg]
  · intro i
    have he (A B : Side) :
        form reciprocal (neighbors (A+B) i)=form reciprocal (neighbors A i)+form reciprocal (neighbors B i) := by
      simp [neighbors_add,form]
    apply add_right_cancel (b:=form reciprocal (neighbors (W∩U) i))
    rw [←he,←he,Multiset.sub_add_inter,Multiset.inter_comm,Multiset.sub_add_inter,hform i]

end D7.RowRec
end

-- Original module D7.RowRecTriRank
/-!
# Triangular rank tests for simultaneous quadratic changes

A direction supplies a vector of the projection space. A polarization
is the difference of three such vectors. For each family of first
detection indices the resulting triangular system is independent.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def coordBoth (F G : Directions) (p : ℕ) : Module.Dual ℚ (projections F G) :=
  coordLeft F G p+coordRight F G p

def polarForm (H : Directions) (p i : ℕ) (z : Vector) :=
  H (reciprocalPower i+z) p-H (reciprocalPower i) p-H z p

def polarTest (F G : Directions) (i : ℕ) (z : Vector) : projections F G :=
  point F G (reciprocalPower i+z)-point F G (reciprocalPower i)-point F G z

def halfTest (H : Directions) (p : ℕ) : Prop :=
  ∃ d, 0<d ∧ 2*d=p ∧ (∀ i, i<d → ∀ z, polarForm H p i z=0) ∧
    ∃ z, polarForm H p d z≠0

lemma point_value (F G : Directions) (p : ℕ) (z : Vector) :
    coordBoth F G p (point F G z)=(F+G) z p := rfl

lemma polar_value (F G : Directions) (p i : ℕ) (z : Vector) :
    coordBoth F G p (polarTest F G i z)=polarForm (F+G) p i z := by
  rw [polarTest,map_sub,map_sub,point_value,point_value,point_value]; rfl

variable {L M : Multiset ℕ} {F G : Directions} {h : ℕ}

theorem Family.triangular (e : Family L M h F G) (S : Finset ℕ)
    (tests : ∀ p∈S, ∃ v : projections F G, coordBoth F G p v≠0 ∧
      ∀ q∈S, p<q → coordBoth F G q v=0) : S.card≤rho F G := by
  choose v hv using fun p : S => tests p.val p.property
  have independent : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    by_contra ne
    let T : Finset S := Finset.univ.filter (fun j => a j≠0)
    have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    let m := T.max' ht
    have hm : m ∈ T := Finset.max'_mem _ _
    have h₀ := congrArg (coordBoth F G m.val) ha
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem m (Finset.mem_univ _),map_smul,smul_eq_mul] at h₀
    · exact mul_ne_zero (Finset.mem_filter.mp hm).2 (hv m).1 h₀
    · intro j _ hj
      rw [map_smul]
      by_cases hn : a j=0
      · rw [hn,zero_smul]
      have le : j≤m := Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      have lt : j.val<m.val := lt_of_le_of_ne le (fun eq => hj (Subtype.ext eq))
      rw [(hv j).2 m.val m.property lt,smul_zero]
  let _ := Module.Finite.of_injective _ e.injective_combined
  simpa only [Fintype.card_coe,rho] using independent.fintype_card_le_finrank

theorem Family.half_rank (e : Family L M h F G) (S : Finset ℕ)
    (all : ∀ p∈S, halfTest (F+G) p) : S.card≤rho F G := by
  apply e.triangular S
  intro p hp
  obtain ⟨d,_,hd,_,z,hz⟩ := all p hp
  refine ⟨polarTest F G d z,by rwa [polar_value],?_⟩
  intro q hq lt
  obtain ⟨k,_,hk,low,_⟩ := all q hq
  rw [polar_value,low d (by omega)]

lemma convert_half {H : Directions} {p : ℕ} {W U : Side} {a : ℚ} (ha : a≠0)
    (eq : ∀ z, H z p=a*quadraticChange W U z) (det : halfDetected W U p) :
    halfTest H p := by
  have he (i : ℕ) (z : Vector) :
      polarForm H p i z=(a*2)*bilinearChange W U (reciprocalPower i) z := by
    rw [polarForm,eq,eq,eq,mul_assoc,bilinear_identity,mul_sub,mul_sub]
  obtain ⟨d,hd,half,low,z,nz⟩ := det
  refine ⟨d,hd,half,fun i hi v => ?_,z,?_⟩
  · rw [he,low i hi,mul_zero]
  · rw [he]
    exact mul_ne_zero (mul_ne_zero ha (by norm_num)) nz

end D7.RowRec
end

-- Original module D7.RowRecTriLimits
/-!
# The two triple allowances

At order two, a triple is a single group of three after removing an
opposite group of length at most two. Among initial positions all but
the last of these vanish on the enlarged reciprocal test space.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def tripleAt (A B : Side) (p : ℕ) : Prop :=
  ((profile A).count p=3 ∧ (profile B).count p≤2) ∨
    ((profile B).count p=3 ∧ (profile A).count p≤2)

def visibleAt (H : Directions) (p : ℕ) : Prop := ∃ z∈tests (p+1), H z p≠0

lemma isolated_half {A B U V : Side} {p : ℕ} (hp : 0<p)
    (data : Weak (A+B) (U+V)) (agg : (group A p).sum=(group U p).sum)
    (off : group B p=group V p) (count : (profile A).count p=3)
    (mem : p∈totalSizes A B U V 2)
    (hidden : ¬visibleAt (differences A U 2+differences B V 2) p) :
    halfTest (differences A U 2+differences B V 2) p := by
  have eq (z : Vector) : (differences A U 2+differences B V 2) z p =
      scalar 2*quadraticChange (group A p) (group U p) z := by
    rw [Pi.add_apply,Pi.add_apply,entry_expr,entry_expr,off,sub_self,mul_zero,add_zero]; rfl
  have hc := (group_card A p).trans count
  have ne : group A p≠group U p := by
    intro he
    obtain ⟨_,z,hn⟩ := moving_mem.mp mem
    exact hn (by rw [eq,he,quadraticChange,sub_self,mul_zero])
  have sa := group_rows A p
  have su := group_rows U p
  apply convert_half (scalar_ne (by decide : 0<2)) eq
  rcases (show p=1 ∨ p=2 ∨ 3≤p by omega) with rfl|rfl|ge
  · exact False.elim (ne ((first_aggregate agg).singles le_rfl sa su))
  · exact weak_three_pairs sa su hc agg ne
  · apply three_rows hp sa su (data.residual off ge) hc agg ne
    intro v hv
    by_contra hn
    exact hidden ⟨v,hv,by rw [eq]; exact mul_ne_zero (scalar_ne (by decide)) hn⟩

variable {A B U V : Side} {p : ℕ}

lemma DifferentData.triple_half (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V 2)
    (whereAt : initial (totalSizes A B U V 2) (A.card-2) p ∨
      rho (differences A U 2) (differences B V 2)=1)
    (tri : tripleAt A B p) (hidden : ¬visibleAt (differences A U 2+differences B V 2) p) :
    halfTest (differences A U 2+differences B V 2) p := by
  have pos : 0<p := (Multiset.mem_add.mp (moving_mem.mp mem).1).elim
    (e.positiveA p) (e.positiveB p)
  have lim := e.short_removed o data mem whereAt
  rcases tri with ⟨hc,hb⟩|⟨hc,ha⟩
  · exact isolated_half pos data (e.labelsA p) (lim.2 hb) hc mem hidden
  · rw [add_comm]
    apply isolated_half pos data.flip (e.labelsB p) (lim.1 ha) hc
    · rwa [totalSizes,add_comm,add_comm (differences B V 2),←totalSizes]
    · rwa [add_comm]

theorem DifferentData.initial_triples (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (S : Finset ℕ) (sub : S ⊆ totalSizes A B U V 2)
    (early : ∀ p∈S, initial (totalSizes A B U V 2) (A.card-2) p)
    (tri : ∀ p∈S, tripleAt A B p) : S.card≤rho (differences A U 2) (differences B V 2)+1 := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  let q := S.max' ne
  have hq : q∈S := Finset.max'_mem _ _
  have half (p : ℕ) (hp : p∈S.erase q) :
      halfTest (differences A U 2+differences B V 2) p := by
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hp
    have lt : p<q := lt_of_le_of_ne (Finset.le_max' S p hm) hn
    apply e.triple_half o data (sub hm) (Or.inl (early p hm)) (tri p hm)
    rintro ⟨z,hz,bad⟩
    have ev := (e.family o).initial_value (p:=q) (z:=z) (by rw [profile_card]; exact early q hq)
      (fun i _ le => e.restriction o data i (by omega) (tests_mono (lt.trans_le le) hz))
    exact bad (by rw [Pi.add_apply,ev.1,ev.2,zero_add]; rfl)
  have limit := (e.family o).half_rank (S.erase q) half
  rw [Finset.card_erase_of_mem hq] at limit
  omega

theorem DifferentData.all_triples (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (S : Finset ℕ) (sub : S ⊆ totalSizes A B U V 2)
    (one : rho (differences A U 2) (differences B V 2)=1)
    (tri : ∀ p∈S, tripleAt A B p) : S.card≤2 := by
  let F := differences A U 2
  let G := differences B V 2
  let test := visibleAt (F+G)
  have first : (S.filter test).card ≤ rho F G := by
    apply (e.family o).triangular
    intro p hp
    obtain ⟨z,hz,ne⟩ := (Finset.mem_filter.mp hp).2
    refine ⟨point F G z,ne,?_⟩
    intro q _ lt
    exact e.restriction o data q (by omega) (tests_mono lt hz)
  have second : (S.filter (fun p => ¬test p)).card ≤ rho F G := by
    apply (e.family o).half_rank
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
    exact e.triple_half o data (sub hm) (Or.inr one) (tri p hm) hn
  have hc := Finset.card_filter_add_card_filter_not (s:=S) test
  change rho F G=1 at one
  omega

end D7.RowRec
end

-- Original module D7.RowRecSecond
/-!
# Second order and the exceptional saving at triples

A residual triple saves one unit. At length five the other three initial
positions already use all available charged copies and savings on the
larger side. Three copies at the occupied smaller position cannot suffice.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def saving (A B : Side) (p : ℕ) := if tripleAt A B p then 1 else 0

variable {A B U V : Side} {p : ℕ}

lemma DifferentData.second_price (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V 2)
    (atP : initial (totalSizes A B U V 2) (A.card-2) p) :
    let a := (profile A).count p
    let b := largerCost B V 2 p
    let t := saving A B p
    (a≤2 → 2≤b+t) ∧ (2<a → 2+2≤a+b+t) ∧ (a=3 → 1≤b+t) := by
  have lim := (e.opposite_min o data mem atP).1
  change (profile A).count p≤2 → 3≤(profile B).count p at lim
  have le : (profile B).count p-2 ≤ largerCost B V 2 p := charge_le _ _ _ _
  dsimp only
  unfold saving tripleAt
  split <;> omega

lemma DifferentData.second_cost (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) :
    A.card≤5 ∧ (4≤A.card → ∃ p, A.card-1≤(profile A).count p) := by
  let F := differences A U 2
  let G := differences B V 2
  let a := fun p => (profile A).count p
  let b := largerCost B V 2
  let t := saving A B
  obtain ⟨P,sub,card,init⟩ := e.initial_set o
  have hm := o.upper
  have len : P.card=A.card-1 := by omega
  have w := e.family o
  have prices (p : ℕ) (hp : p∈P) :
      (a p≤2 → 2≤b p+t p) ∧ (2<a p → 2+2≤a p+b p+t p) ∧ (a p=3 → 1≤b p+t p) :=
    e.second_price o data (sub hp) (init p hp)
  have ht : ∑ p ∈ P, t p ≤ rho F G + 1 := by
    have hh := e.initial_triples o data (P.filter (tripleAt A B))
      ((Finset.filter_subset _ _).trans sub)
      (fun p hp => init p (Finset.mem_filter.mp hp).1) (fun _ hp => (Finset.mem_filter.mp hp).2)
    simpa only [t,saving,Finset.sum_boole,Nat.cast_id,F,G] using hh
  have hB : (∑ p ∈ P, b p)+rho F G ≤ A.card := by
    simpa only [profile_card,b,largerCost,F,G] using w.charges P
  have all := sum_budget P a b t 2 A.card (rho F G)
    (by simpa only [a,profile_card] using subset_cost (profile A) P) hB
    (fun p hp => ⟨(prices p hp).1,(prices p hp).2.1⟩)
  dsimp only at all
  rw [len] at all
  let J := occupied P a 2
  have subJ : J.card≤A.card-1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans len.le
  have bound := D7.Bounds.order_two hm subJ ht all.1 all.2
  refine ⟨bound.2.1,?_⟩
  intro h₄
  have jpos : 0<J.card := by
    by_contra! bad
    have := bound.2.2.1 (Nat.eq_zero_of_le_zero bad)
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp jpos
  have occ : 2<a p := (Finset.mem_filter.mp hp).2
  refine ⟨p,?_⟩
  change A.card-1≤a p
  by_contra! small
  have m5 : A.card=5 := by omega
  have hp3 : a p=3 := by omega
  have hs : ∑ q ∈ P, (if 2<a q then 1 else 2) ≤ ∑ q ∈ P, (b q+t q) := by
    apply Finset.sum_le_sum
    intro q hq
    split
    · have he : q=p := by
        have hqm : q∈J := Finset.mem_filter.mpr ⟨hq,‹_›⟩
        have hlen : J.card=1 := by omega
        obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hlen
        rw [hx,Finset.mem_singleton] at hp hqm
        exact hqm.trans hp.symm
      exact (prices q hq).2.2 (he.symm ▸ hp3)
    · exact (prices q hq).1 (by omega)
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,Finset.sum_add_distrib] at hs
  have hc := Finset.card_filter_add_card_filter_not (s:=P) (fun q => 2<a q)
  unfold J occupied at bound jpos
  omega

theorem DifferentData.order_two (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) :
    A.card≤5 ∧ (∃ p, moving (profile A) (differences A U 2)={p} ∧
      A.card-1≤(profile A).count p) ∧ rho (differences A U 2) (differences B V 2)=1 := by
  obtain ⟨bound,large⟩ := e.second_cost o data
  have w := e.family o
  obtain ⟨p,hp⟩ := w.moving_left
  have lower := moving_cost (fun z => (w.valid z).left) hp
  have need : A.card-1≤(profile A).count p := by
    by_cases h : 4≤A.card
    · obtain ⟨q,hq⟩ := large h
      by_cases eq : p=q
      · rwa [eq]
      have he := pair_count_upper (profile A) eq
      rw [profile_card] at he
      omega
    · omega
  have he : moving (profile A) (differences A U 2)={p} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      have hq' := moving_cost (fun z => (w.valid z).left) hq
      by_contra ne
      have hd := pair_count_upper (profile A) ne
      rw [profile_card] at hd
      omega
    · rintro rfl; exact hp
  exact ⟨bound,⟨p,he,need⟩,w.one_active he⟩

end D7.RowRec
end
