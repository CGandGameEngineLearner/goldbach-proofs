import Mathlib
import Conjectures.Cuts.Refutea6fec08df7e001086334a16f.DyadicBase

noncomputable section

namespace Conjectures.Cuts.DyadicRefute

open scoped BigOperators Classical
open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet

/-! ## 5. Associative Element Product mulEl and Rectangle -/

def kronVec {X Y : GObj} (u : Fin X.dim → KB) (v : Fin Y.dim → KB) :
    Fin (X * Y).dim → KB :=
  fun k => u ⟨k.val / Y.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩ *
    v ⟨k.val % Y.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩

lemma kronVec_zero_left {X Y : GObj} (v : Fin Y.dim → KB) : kronVec (X := X) 0 v = 0 := by
  funext k; simp [kronVec]

lemma kronVec_zero_right {X Y : GObj} (u : Fin X.dim → KB) : kronVec (Y := Y) u 0 = 0 := by
  funext k; simp [kronVec]

lemma kronVec_add_left {X Y : GObj} (u1 u2 : Fin X.dim → KB) (v : Fin Y.dim → KB) :
    kronVec (u1 + u2) v = kronVec u1 v + kronVec u2 v := by
  funext k; simp [kronVec, add_mul]

lemma kronVec_add_right {X Y : GObj} (u : Fin X.dim → KB) (v1 v2 : Fin Y.dim → KB) :
    kronVec u (v1 + v2) = kronVec u v1 + kronVec u v2 := by
  funext k; simp [kronVec, mul_add]

lemma kronVec_smul_left {X Y : GObj} (a : KB) (u : Fin X.dim → KB) (v : Fin Y.dim → KB) :
    kronVec (a • u) v = a • kronVec u v := by
  funext k; simp [kronVec, mul_assoc]

lemma kronVec_smul_right {X Y : GObj} (a : KB) (u : Fin X.dim → KB) (v : Fin Y.dim → KB) :
    kronVec u (a • v) = a • kronVec u v := by
  funext k; simp only [kronVec, Pi.smul_apply, smul_eq_mul]; ring

lemma kronVec_deg {X Y : GObj} {d1 d2 : ℕ} {u : Fin X.dim → KB} {v : Fin Y.dim → KB}
    (hu : u ∈ degSpace X d1) (hv : v ∈ degSpace Y d2) :
    kronVec u v ∈ degSpace (X * Y) (d1 + d2) := by
  intro k hk
  change u ⟨k.val / Y.dim, _⟩ * v ⟨k.val % Y.dim, _⟩ = 0
  by_cases h1 : X.deg ⟨k.val / Y.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩ = d1
  · have h2 : Y.deg ⟨k.val % Y.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩ ≠ d2 := by
      intro h2; apply hk; change X.deg _ + Y.deg _ = d1 + d2; rw [h1, h2]
    rw [hv _ h2, mul_zero]
  · rw [hu _ h1, zero_mul]

def mulEl (x y : ElD) : ElD :=
  ∑ X ∈ x.down.support, ∑ Y ∈ y.down.support, mkEl (X * Y) (kronVec (x.down X) (y.down Y))

lemma mulEl_eq_sum_of_subset {x y : ElD} {s t : Finset GObj}
    (hs : x.down.support ⊆ s) (ht : y.down.support ⊆ t) :
    mulEl x y = ∑ X ∈ s, ∑ Y ∈ t, mkEl (X * Y) (kronVec (x.down X) (y.down Y)) := by
  unfold mulEl
  rw [Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.sum_subset ht]
    intro Y _ hY
    have hy0 : y.down Y = 0 := DFinsupp.notMem_support_iff.mp hY
    rw [hy0, kronVec_zero_right, mkEl_zero]
  · intro X _ hX
    have hx0 : x.down X = 0 := DFinsupp.notMem_support_iff.mp hX
    apply Finset.sum_eq_zero
    intro Y _
    rw [hx0, kronVec_zero_left, mkEl_zero]

lemma mulEl_mkEl (X Y : GObj) (u : Fin X.dim → KB) (v : Fin Y.dim → KB) :
    mulEl (mkEl X u) (mkEl Y v) = mkEl (X * Y) (kronVec u v) := by
  have hs : (mkEl X u).down.support ⊆ {X} := DFinsupp.support_single_subset
  have ht : (mkEl Y v).down.support ⊆ {Y} := DFinsupp.support_single_subset
  rw [mulEl_eq_sum_of_subset hs ht]
  simp [mkEl_apply_same]

lemma mulEl_zero_left (y : ElD) : mulEl 0 y = 0 := by
  unfold mulEl; simp

lemma mulEl_zero_right (x : ElD) : mulEl x 0 = 0 := by
  unfold mulEl; simp

lemma mulEl_add_left (x1 x2 y : ElD) : mulEl (x1 + x2) y = mulEl x1 y + mulEl x2 y := by
  let s := x1.down.support ∪ x2.down.support
  have hs1 : x1.down.support ⊆ s := Finset.subset_union_left
  have hs2 : x2.down.support ⊆ s := Finset.subset_union_right
  have hs12 : (x1 + x2).down.support ⊆ s := DFinsupp.support_add
  rw [mulEl_eq_sum_of_subset hs12 subset_rfl, mulEl_eq_sum_of_subset hs1 subset_rfl,
    mulEl_eq_sum_of_subset hs2 subset_rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  change mkEl (X * Y) (kronVec (x1.down X + x2.down X) (y.down Y)) = _
  rw [kronVec_add_left, mkEl_add]

lemma mulEl_add_right (x y1 y2 : ElD) : mulEl x (y1 + y2) = mulEl x y1 + mulEl x y2 := by
  let t := y1.down.support ∪ y2.down.support
  have ht1 : y1.down.support ⊆ t := Finset.subset_union_left
  have ht2 : y2.down.support ⊆ t := Finset.subset_union_right
  have ht12 : (y1 + y2).down.support ⊆ t := DFinsupp.support_add
  rw [mulEl_eq_sum_of_subset subset_rfl ht12, mulEl_eq_sum_of_subset subset_rfl ht1,
    mulEl_eq_sum_of_subset subset_rfl ht2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  change mkEl (X * Y) (kronVec (x.down X) (y1.down Y + y2.down Y)) = _
  rw [kronVec_add_right, mkEl_add]

lemma mulEl_neg_left (x y : ElD) : mulEl (-x) y = -mulEl x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mulEl_add_left, neg_add_cancel, mulEl_zero_left]

lemma mulEl_neg_right (x y : ElD) : mulEl x (-y) = -mulEl x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mulEl_add_right, neg_add_cancel, mulEl_zero_right]

lemma mulEl_smul_left (a : KB) (x y : ElD) : mulEl (smulEl a x) y = smulEl a (mulEl x y) := by
  have hs : (smulEl a x).down.support ⊆ x.down.support := DFinsupp.support_smul a x.down
  rw [mulEl_eq_sum_of_subset hs subset_rfl, mulEl]
  have hsum : ∀ (s : Finset GObj) (f : GObj → ElD),
      smulEl a (∑ i ∈ s, f i) = ∑ i ∈ s, smulEl a (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [smulEl_zero]
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, smulEl_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  change mkEl (X * Y) (kronVec (a • x.down X) (y.down Y)) = _
  rw [kronVec_smul_left, mkEl_smul]

lemma mulEl_smul_right (a : KB) (x y : ElD) : mulEl x (smulEl a y) = smulEl a (mulEl x y) := by
  have ht : (smulEl a y).down.support ⊆ y.down.support := DFinsupp.support_smul a y.down
  rw [mulEl_eq_sum_of_subset subset_rfl ht, mulEl]
  have hsum : ∀ (s : Finset GObj) (f : GObj → ElD),
      smulEl a (∑ i ∈ s, f i) = ∑ i ∈ s, smulEl a (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [smulEl_zero]
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, smulEl_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  change mkEl (X * Y) (kronVec (x.down X) (a • y.down Y)) = _
  rw [kronVec_smul_right, mkEl_smul]

lemma mulEl_sum_left {ι : Type*} (s : Finset ι) (f : ι → ElD) (y : ElD) :
    mulEl (∑ i ∈ s, f i) y = ∑ i ∈ s, mulEl (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [mulEl_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mulEl_add_left, ih]

lemma mulEl_sum_right {ι : Type*} (s : Finset ι) (x : ElD) (g : ι → ElD) :
    mulEl x (∑ i ∈ s, g i) = ∑ i ∈ s, mulEl x (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [mulEl_zero_right]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mulEl_add_right, ih]

lemma el_eq_sum_mkEl (x : ElD) : x = ∑ X ∈ x.down.support, mkEl X (x.down X) := by
  apply ULift.ext; apply DFinsupp.ext; intro Y
  have hsum : (∑ X ∈ x.down.support, mkEl X (x.down X)).down Y =
      ∑ X ∈ x.down.support, (mkEl X (x.down X)).down Y := by
    generalize x.down.support = s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (mkEl a (x.down a)).down Y + (∑ X ∈ t, mkEl X (x.down X)).down Y = _
      rw [ih]
  rw [hsum]
  by_cases h : Y ∈ x.down.support
  · rw [Finset.sum_eq_single Y]
    · exact (mkEl_apply_same Y _).symm
    · intro Z _ hZ; exact mkEl_apply_ne (Ne.symm hZ) _
    · intro hn; exact (hn h).elim
  · rw [DFinsupp.notMem_support_iff.mp h]
    symm; apply Finset.sum_eq_zero; intro Z hZ
    exact mkEl_apply_ne (fun heq => h (by rw [heq]; exact hZ)) _

lemma mulEl_mkEl_assoc (X Y Z : GObj) (u : Fin X.dim → KB) (v : Fin Y.dim → KB) (w : Fin Z.dim → KB) :
    mulEl (mulEl (mkEl X u) (mkEl Y v)) (mkEl Z w) =
      mulEl (mkEl X u) (mulEl (mkEl Y v) (mkEl Z w)) := by
  rw [mulEl_mkEl, mulEl_mkEl, mulEl_mkEl, mulEl_mkEl]
  apply ULift.ext; apply DFinsupp.ext; intro W
  by_cases hW : W = (X * Y) * Z
  · subst hW
    rw [mkEl_apply_same, mkEl_down_cast (mul_assoc X Y Z).symm]
    funext k
    change (u ⟨(k.val / Z.dim) / Y.dim, _⟩ * v ⟨(k.val / Z.dim) % Y.dim, _⟩) *
        w ⟨k.val % Z.dim, _⟩ =
      u ⟨k.val / (Y.dim * Z.dim), _⟩ *
        (v ⟨(k.val % (Y.dim * Z.dim)) / Z.dim, _⟩ *
          w ⟨(k.val % (Y.dim * Z.dim)) % Z.dim, _⟩)
    have h1 : (k.val / Z.dim) / Y.dim = k.val / (Y.dim * Z.dim) := by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    have h2 : (k.val / Z.dim) % Y.dim = (k.val % (Y.dim * Z.dim)) / Z.dim :=
      GObj.div_mod_assoc_mid k.val Y.dim Z.dim
    have h3 : k.val % Z.dim = (k.val % (Y.dim * Z.dim)) % Z.dim :=
      (GObj.mod_mul_right_mod' k.val Y.dim Z.dim).symm
    rw [mul_assoc]
    congr 1
    · congr 1; exact Fin.ext h1
    · congr 1
      · congr 1; exact Fin.ext h2
      · congr 1; exact Fin.ext h3
  · rw [mkEl_apply_ne hW, mkEl_apply_ne (by rwa [← mul_assoc])]

lemma mulEl_assoc (x y z : ElD) : mulEl (mulEl x y) z = mulEl x (mulEl y z) := by
  have h1 : ∀ (a b c : ElD), mulEl (mulEl a b) c =
      ∑ X ∈ a.down.support, ∑ Y ∈ b.down.support, ∑ Z ∈ c.down.support,
        mulEl (mulEl (mkEl X (a.down X)) (mkEl Y (b.down Y))) (mkEl Z (c.down Z)) := by
    intro a b c
    conv_lhs => rw [el_eq_sum_mkEl a]
    rw [mulEl_sum_left, mulEl_sum_left]
    refine Finset.sum_congr rfl fun X _ => ?_
    conv_lhs => rw [el_eq_sum_mkEl b]
    rw [mulEl_sum_right, mulEl_sum_left]
    refine Finset.sum_congr rfl fun Y _ => ?_
    conv_lhs => rw [el_eq_sum_mkEl c]
    rw [mulEl_sum_right]
  have h2 : ∀ (a b c : ElD), mulEl a (mulEl b c) =
      ∑ X ∈ a.down.support, ∑ Y ∈ b.down.support, ∑ Z ∈ c.down.support,
        mulEl (mkEl X (a.down X)) (mulEl (mkEl Y (b.down Y)) (mkEl Z (c.down Z))) := by
    intro a b c
    conv_lhs => rw [el_eq_sum_mkEl a]
    rw [mulEl_sum_left]
    refine Finset.sum_congr rfl fun X _ => ?_
    conv_lhs => rw [el_eq_sum_mkEl b]
    rw [mulEl_sum_left, mulEl_sum_right]
    refine Finset.sum_congr rfl fun Y _ => ?_
    conv_lhs => rw [el_eq_sum_mkEl c]
    rw [mulEl_sum_right, mulEl_sum_right]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ =>
    mulEl_mkEl_assoc X Y Z _ _ _

def oneEl : ElD := mkEl (1 : GObj) (fun _ => 1)

lemma oneEl_mem_one_full : oneEl ∈ (1 : D.Ob).full :=
  mkEl_mem_fiberD (1 : D.Ob) _

lemma mulEl_one_left (x : ElD) : mulEl oneEl x = x := by
  conv_lhs => rw [el_eq_sum_mkEl x]
  conv_rhs => rw [el_eq_sum_mkEl x]
  rw [mulEl_sum_right]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [oneEl, mulEl_mkEl]
  apply ULift.ext; apply DFinsupp.ext; intro Y
  by_cases hY : Y = X
  · subst hY
    rw [mkEl_apply_same, mkEl_down_cast (one_mul Y)]
    funext k
    change (1 : KB) * x.down Y ⟨k.val % Y.dim, _⟩ = x.down Y k
    rw [one_mul]; exact congrArg (x.down Y) (Fin.ext (Nat.mod_eq_of_lt k.isLt))
  · rw [mkEl_apply_ne (by rwa [one_mul]), mkEl_apply_ne hY]

lemma mulEl_one_right (x : ElD) : mulEl x oneEl = x := by
  conv_lhs => rw [el_eq_sum_mkEl x]
  conv_rhs => rw [el_eq_sum_mkEl x]
  rw [mulEl_sum_left]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [oneEl, mulEl_mkEl]
  apply ULift.ext; apply DFinsupp.ext; intro Y
  by_cases hY : Y = X
  · subst hY
    rw [mkEl_apply_same, mkEl_down_cast (mul_one Y)]
    funext k
    change x.down Y ⟨k.val / 1, _⟩ * (1 : KB) = x.down Y k
    rw [mul_one]; exact congrArg (x.down Y) (Fin.ext (Nat.div_one k.val))
  · rw [mkEl_apply_ne (by rwa [mul_one]), mkEl_apply_ne hY]

lemma arrLin_kron_vec (f g : D.Arr) (u : Fin f.src.down.dim → KB) (v : Fin g.src.down.dim → KB) :
    arrLin (f * g) (kronVec u v) = kronVec (arrLin f u) (arrLin g v) := by
  change arrLin (kronArr f g) (kronVec u v) = _
  funext k
  have hL := arrLin_apply_eq_sum (kronArr f g) (kronVec u v) k
  rw [hL]
  change ∑ j : Fin (f.src.down * g.src.down).dim, _ =
    arrLin f u ⟨k.val / g.tgt.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩ *
      arrLin g v ⟨k.val % g.tgt.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩
  rw [arrLin_apply_eq_sum, arrLin_apply_eq_sum, Finset.sum_mul_sum]
  let hequiv : Fin f.src.down.dim × Fin g.src.down.dim ≃ Fin (f.src.down * g.src.down).dim :=
    { toFun := fun p => ⟨p.1.val * g.src.down.dim + p.2.val, by
        change p.1.val * g.src.down.dim + p.2.val < f.src.down.dim * g.src.down.dim
        calc p.1.val * g.src.down.dim + p.2.val < p.1.val * g.src.down.dim + g.src.down.dim := Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.val + 1) * g.src.down.dim := by ring
          _ ≤ f.src.down.dim * g.src.down.dim := Nat.mul_le_mul_right _ p.1.isLt⟩
      invFun := fun q => (⟨q.val / g.src.down.dim, GObj.div_lt_of_lt_mul_left q.isLt⟩,
        ⟨q.val % g.src.down.dim, GObj.mod_lt_of_lt_mul_right q.isLt⟩)
      left_inv := fun p => by
        have hd := div_add_mod_unique (a := p.1.val) p.2.isLt
        exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
      right_inv := fun q => Fin.ext (by
        change q.val / g.src.down.dim * g.src.down.dim + q.val % g.src.down.dim = q.val
        rw [mul_comm]; exact Nat.div_add_mod q.val g.src.down.dim) }
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv hequiv _ _ fun p => ?_).symm
  have hk_lt : k.val < (f.tgt.down * g.tgt.down).dim := k.isLt
  have hq : p.1.val * g.src.down.dim + p.2.val < (f.src.down * g.src.down).dim := (hequiv p).isLt
  change _ = matEntry (kronArr f g) k.val (p.1.val * g.src.down.dim + p.2.val) *
      (u ⟨(p.1.val * g.src.down.dim + p.2.val) / g.src.down.dim, _⟩ *
        v ⟨(p.1.val * g.src.down.dim + p.2.val) % g.src.down.dim, _⟩)
  rw [matEntry_kron f g hk_lt hq]
  have hd := div_add_mod_unique (a := p.1.val) p.2.isLt
  simp only [hd.1, hd.2]
  ring

lemma kron_run_mulEl (f g : D.Arr) {u v : ElD} (hu : u ∈ fiberD f.src) (hv : v ∈ fiberD g.src) :
    (f * g).run (mulEl u v) = mulEl (f.run u) (g.run v) := by
  change (kronArr f g).run (mulEl u v) = _
  have hu' : u = mkEl f.src.down (u.down f.src.down) := (prD_self f.src hu).symm
  have hv' : v = mkEl g.src.down (v.down g.src.down) := (prD_self g.src hv).symm
  rw [hu', hv', mulEl_mkEl, arr_run_eq_arrLin (kronArr f g), arr_run_eq_arrLin f, arr_run_eq_arrLin g,
    mkEl_apply_same, mkEl_apply_same, mulEl_mkEl]
  have hdown : (mkEl (f.src.down * g.src.down) (kronVec (u.down f.src.down) (v.down g.src.down))).down (kronArr f g).src.down =
      kronVec (u.down f.src.down) (v.down g.src.down) := mkEl_apply_same _ _
  rw [hdown]
  exact congrArg (mkEl (f.tgt.down * g.tgt.down)) (arrLin_kron_vec f g (u.down f.src.down) (v.down g.src.down))

lemma swap_run_mulEl (X Y : D.Ob) {u v : ElD} (hu : u ∈ fiberD X) (hv : v ∈ fiberD Y) :
    (X.swap Y).run (mulEl u v) = mulEl v u := by
  change (braidArr X Y).run (mulEl u v) = _
  have hu' : u = mkEl X.down (u.down X.down) := (prD_self X hu).symm
  have hv' : v = mkEl Y.down (v.down Y.down) := (prD_self Y hv).symm
  rw [hu', hv', mulEl_mkEl, mulEl_mkEl, arr_run_eq_arrLin (braidArr X Y)]
  have hdown : (mkEl (X.down * Y.down) (kronVec (u.down X.down) (v.down Y.down))).down (braidArr X Y).src.down =
      kronVec (u.down X.down) (v.down Y.down) := mkEl_apply_same _ _
  rw [hdown]
  congr 1; funext i
  have hL := arrLin_apply_eq_sum (braidArr X Y) (kronVec (u.down X.down) (v.down Y.down)) i
  rw [hL]
  have hi1 := GObj.div_lt_of_lt_mul_left i.isLt
  have hi2 := GObj.mod_lt_of_lt_mul_right i.isLt
  let j0 := i.val % X.down.dim * Y.down.dim + i.val / X.down.dim
  have hj0 : j0 < (X.down * Y.down).dim := by
    calc i.val % X.down.dim * Y.down.dim + i.val / X.down.dim
        < i.val % X.down.dim * Y.down.dim + Y.down.dim := Nat.add_lt_add_left hi1 _
      _ = (i.val % X.down.dim + 1) * Y.down.dim := by ring
      _ ≤ X.down.dim * Y.down.dim := Nat.mul_le_mul_right _ hi2
  rw [Finset.sum_eq_single ⟨j0, hj0⟩]
  · change matEntry (braidArr X Y) i.val j0 * kronVec (u.down X.down) (v.down Y.down) ⟨j0, hj0⟩ = _
    rw [matEntry_braid X Y i.isLt hj0]
    have hd := div_add_mod_unique (a := i.val % X.down.dim) hi1
    simp only [j0, hd.1, hd.2, and_self, ↓reduceIte, one_mul, kronVec]
    rw [mul_comm]
  · intro j _ hj
    change matEntry (braidArr X Y) i.val j.val * _ = 0
    rw [matEntry_braid X Y i.isLt j.isLt, if_neg, zero_mul]
    rintro ⟨h1, h2⟩; apply hj; apply Fin.ext
    change j.val = i.val % X.down.dim * Y.down.dim + i.val / X.down.dim
    rw [h1, h2, mul_comm]; exact (Nat.div_add_mod j.val Y.down.dim).symm
  · intro h; exact (h (Finset.mem_univ _)).elim

def cutMulSG (U V : AddSubgroup ElD) : AddSubgroup ElD :=
  AddSubgroup.closure { z | ∃ u ∈ U, ∃ v ∈ V, z = mulEl u v }

lemma mulEl_mem_cutMulSG {U V : AddSubgroup ElD} {u v : ElD} (hu : u ∈ U) (hv : v ∈ V) :
    mulEl u v ∈ cutMulSG U V :=
  AddSubgroup.subset_closure ⟨u, hu, v, hv, rfl⟩

lemma addSubgroup_map_closure (f : ElD →+ ElD) (s : Set ElD) :
    (AddSubgroup.closure s).map f = AddSubgroup.closure (f '' s) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine AddSubgroup.closure_induction (p := fun x _ => f x ∈ AddSubgroup.closure (f '' s))
      (fun y hy => AddSubgroup.subset_closure ⟨y, hy, rfl⟩)
      (by rw [map_zero]; exact AddSubgroup.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
      (fun a _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha)
      hx
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact AddSubgroup.mem_map.mpr ⟨x, AddSubgroup.subset_closure hx, rfl⟩

lemma cutMulSG_adm {U V : D.Cut} : admD (cutMulSG U.sg V.sg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z hz
    refine AddSubgroup.closure_induction (p := fun z _ => smulEl a z ∈ cutMulSG U.sg V.sg)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [← mulEl_smul_left]; exact mulEl_mem_cutMulSG (U.adm.1 a u hu) hv
    · rw [smulEl_zero]; exact AddSubgroup.zero_mem _
    · intro x y _ _ hx hy; rw [smulEl_add]; exact AddSubgroup.add_mem _ hx hy
    · intro x _ hx
      have : smulEl a (-x) = -smulEl a x := by apply ULift.ext; exact smul_neg a x.down
      rw [this]; exact AddSubgroup.neg_mem _ hx
  · intro Z z hz
    refine AddSubgroup.closure_induction (p := fun z _ => prD Z z ∈ cutMulSG U.sg V.sg)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [el_eq_sum_mkEl u, el_eq_sum_mkEl v, mulEl_sum_left]
      simp_rw [mulEl_sum_right, map_sum]
      refine AddSubgroup.sum_mem _ fun X _ => AddSubgroup.sum_mem _ fun Y _ => ?_
      rw [mulEl_mkEl]
      by_cases h : Z.down = X * Y
      · have hZ : Z = ULift.up (X * Y) := ULift.ext h
        subst hZ
        rw [prD_self _ (mkEl_mem_fiberD (ULift.up (X * Y)) _), ← mulEl_mkEl]
        have huX : mkEl X (u.down X) ∈ U.sg := U.adm.2.1 (ULift.up X) u hu
        have hvY : mkEl Y (v.down Y) ∈ V.sg := V.adm.2.1 (ULift.up Y) v hv
        exact mulEl_mem_cutMulSG huX hvY
      · rw [prD_ne (fun heq => h (congrArg ULift.down heq)) (mkEl_mem_fiberD (ULift.up (X * Y)) _)]
        exact AddSubgroup.zero_mem _
    · rw [map_zero]; exact AddSubgroup.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    · intro x _ hx; rw [map_neg]; exact AddSubgroup.neg_mem _ hx
  · intro Z m z hz
    refine AddSubgroup.closure_induction (p := fun z _ => projDegEl Z m z ∈ cutMulSG U.sg V.sg)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [el_eq_sum_mkEl u, el_eq_sum_mkEl v, mulEl_sum_left]
      simp_rw [mulEl_sum_right, map_sum]
      refine AddSubgroup.sum_mem _ fun X _ => AddSubgroup.sum_mem _ fun Y _ => ?_
      rw [mulEl_mkEl]
      by_cases h : Z = X * Y
      · subst h
        have hu_sum : u.down X = ∑ d1 ∈ Finset.range (X.maxDeg + 1), projDegVec X d1 (u.down X) :=
          (sum_projDegVec X (u.down X)).symm
        have hv_sum : v.down Y = ∑ d2 ∈ Finset.range (Y.maxDeg + 1), projDegVec Y d2 (v.down Y) :=
          (sum_projDegVec Y (v.down Y)).symm
        have hmk : mkEl (X * Y) (kronVec (u.down X) (v.down Y)) =
            ∑ d1 ∈ Finset.range (X.maxDeg + 1), ∑ d2 ∈ Finset.range (Y.maxDeg + 1),
              mkEl (X * Y) (kronVec (projDegVec X d1 (u.down X)) (projDegVec Y d2 (v.down Y))) := by
          conv_lhs => rw [← mulEl_mkEl, hu_sum, hv_sum]
          have h1 : ∀ {W : GObj} (s : Finset ℕ) (f : ℕ → Fin W.dim → KB),
              mkEl W (∑ i ∈ s, f i) = ∑ i ∈ s, mkEl W (f i) := by
            intro W s f
            induction s using Finset.induction_on with
            | empty => simp [mkEl_zero]
            | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mkEl_add, ih]
          rw [h1, h1, mulEl_sum_left]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [mulEl_sum_right]
          refine Finset.sum_congr rfl fun d2 _ => mulEl_mkEl X Y _ _
        rw [hmk, map_sum]
        refine AddSubgroup.sum_mem _ fun d1 _ => ?_
        rw [map_sum]
        refine AddSubgroup.sum_mem _ fun d2 _ => ?_
        by_cases hdm : d1 + d2 = m
        · have hmemDeg : kronVec (projDegVec X d1 (u.down X)) (projDegVec Y d2 (v.down Y)) ∈ degSpace (X * Y) m := by
            rw [← hdm]
            exact kronVec_deg (d1 := d1) (d2 := d2) (fun i hi => by simp [projDegVec, hi]) (fun i hi => by simp [projDegVec, hi])
          have hproj : projDegEl (X * Y) m (mkEl (X * Y) (kronVec (projDegVec X d1 (u.down X)) (projDegVec Y d2 (v.down Y)))) =
              mkEl (X * Y) (kronVec (projDegVec X d1 (u.down X)) (projDegVec Y d2 (v.down Y))) := by
            change mkEl (X * Y) (projDegVec (X * Y) m ((mkEl (X * Y) _).down (X * Y))) = _
            rw [mkEl_apply_same, projDegVec_eq_self_of_mem_degSpace hmemDeg]
          rw [hproj, ← mulEl_mkEl]
          exact mulEl_mem_cutMulSG (U.adm.2.2.1 X d1 u hu) (V.adm.2.2.1 Y d2 v hv)
        · have hz0 : projDegEl (X * Y) m (mkEl (X * Y) (kronVec (projDegVec X d1 (u.down X)) (projDegVec Y d2 (v.down Y)))) = 0 := by
            change mkEl (X * Y) (projDegVec (X * Y) m ((mkEl (X * Y) _).down (X * Y))) = 0
            rw [mkEl_apply_same]
            have : projDegVec (X * Y) m (kronVec (projDegVec X d1 (u.down X)) (projDegVec Y d2 (v.down Y))) = 0 := by
              funext k; simp only [projDegVec, Pi.zero_apply]
              split_ifs with hk
              · exact kronVec_deg (d1 := d1) (d2 := d2)
                  (fun i hi => by simp [projDegVec, hi]) (fun i hi => by simp [projDegVec, hi])
                  k (by omega)
              · rfl
            rw [this, mkEl_zero]
          rw [hz0]; exact AddSubgroup.zero_mem _
      · rw [projDegEl_ne_fiber h m (mkEl_mem_fiberD (ULift.up (X * Y)) _)]
        exact AddSubgroup.zero_mem _
    · rw [map_zero]; exact AddSubgroup.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    · intro x _ hx; rw [map_neg]; exact AddSubgroup.neg_mem _ hx
  · rcases U.adm.2.2.2 with ⟨sU, hsU⟩
    rcases V.adm.2.2.2 with ⟨sV, hsV⟩
    refine ⟨(sU ×ˢ sV).image (fun p => p.1 * p.2), fun z hz => ?_⟩
    refine AddSubgroup.closure_induction
      (p := fun z _ => ∀ Z : GObj, z.down Z ≠ 0 → ULift.up Z ∈ (sU ×ˢ sV).image (fun p => p.1 * p.2))
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, v, hv, rfl⟩ Z hZ
      have hne : ∃ X ∈ u.down.support, ∃ Y ∈ v.down.support, Z = X * Y := by
        by_contra hall
        push_neg at hall
        apply hZ
        unfold mulEl
        have hsum : ∀ (s : Finset GObj) (f : GObj → ElD),
            (∑ i ∈ s, f i).down Z = ∑ i ∈ s, (f i).down Z := by
          intro s f
          induction s using Finset.induction_on with
          | empty => rfl
          | insert i t hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            change (f i).down Z + (∑ j ∈ t, f j).down Z = _
            rw [ih]
        rw [hsum]
        apply Finset.sum_eq_zero; intro X hX
        rw [hsum]
        apply Finset.sum_eq_zero; intro Y hY
        exact mkEl_apply_ne (hall X hX Y hY) _
      rcases hne with ⟨X, hX, Y, hY, rfl⟩
      refine Finset.mem_image.mpr ⟨(ULift.up X, ULift.up Y), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hsU u hu X (DFinsupp.mem_support_iff.mp hX),
        hsV v hv Y (DFinsupp.mem_support_iff.mp hY)⟩
    · intro Z hZ; exact absurd rfl hZ
    · intro x y _ _ hx hy Z hZ
      by_cases hx0 : x.down Z = 0
      · have hy0 : y.down Z ≠ 0 := by intro h; apply hZ; change x.down Z + y.down Z = 0; rw [hx0, h, add_zero]
        exact hy Z hy0
      · exact hx Z hx0
    · intro x _ hx Z hZ
      exact hx Z (by intro h; apply hZ; change -x.down Z = 0; rw [h, neg_zero])

abbrev cutMul (U V : D.Cut) : D.Cut := ⟨cutMulSG U.sg V.sg, cutMulSG_adm⟩

lemma cutMulSG_assoc (U V W : AddSubgroup ElD) :
    cutMulSG (cutMulSG U V) W = cutMulSG U (cutMulSG V W) := by
  apply le_antisymm
  · rw [cutMulSG, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, w, hw, rfl⟩
    refine AddSubgroup.closure_induction (p := fun z _ => mulEl z w ∈ cutMulSG U (cutMulSG V W))
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [mulEl_assoc]; exact mulEl_mem_cutMulSG hu (mulEl_mem_cutMulSG hv hw)
    · rw [mulEl_zero_left]; exact AddSubgroup.zero_mem _
    · intro x y _ _ hx hy; rw [mulEl_add_left]; exact AddSubgroup.add_mem _ hx hy
    · intro x _ hx; rw [mulEl_neg_left]; exact AddSubgroup.neg_mem _ hx
  · rw [cutMulSG, AddSubgroup.closure_le]
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine AddSubgroup.closure_induction (p := fun z _ => mulEl u z ∈ cutMulSG (cutMulSG U V) W)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨v, hv, w, hw, rfl⟩
      rw [← mulEl_assoc]; exact mulEl_mem_cutMulSG (mulEl_mem_cutMulSG hu hv) hw
    · rw [mulEl_zero_right]; exact AddSubgroup.zero_mem _
    · intro x y _ _ hx hy; rw [mulEl_add_right]; exact AddSubgroup.add_mem _ hx hy
    · intro x _ hx; rw [mulEl_neg_right]; exact AddSubgroup.neg_mem _ hx

abbrev cutMonoidD : Monoid D.Cut where
  one := (1 : D.Ob).full
  mul := cutMul
  mul_assoc U V W := Cut.sg_injective (cutMulSG_assoc U.sg V.sg W.sg)
  one_mul U := by
    apply Cut.sg_injective; apply le_antisymm
    · change cutMulSG (fiberD (1 : D.Ob)) U.sg ≤ U.sg
      rw [cutMulSG, AddSubgroup.closure_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hu' : u = smulEl (u.down (1 : GObj) ⟨0, by decide⟩) oneEl := by
        have hp : u = mkEl (1 : GObj) (u.down (1 : GObj)) := (prD_self (1 : D.Ob) hu).symm
        conv_lhs => rw [hp]
        rw [oneEl, ← mkEl_smul]
        congr 1; funext ⟨i, hi⟩
        have hi0 : i = 0 := by change i < 1 at hi; omega
        subst hi0; simp
      rw [hu', mulEl_smul_left, mulEl_one_left]
      exact U.adm.1 _ v hv
    · intro v hv
      rw [← mulEl_one_left v]
      exact mulEl_mem_cutMulSG oneEl_mem_one_full hv
  mul_one U := by
    apply Cut.sg_injective; apply le_antisymm
    · change cutMulSG U.sg (fiberD (1 : D.Ob)) ≤ U.sg
      rw [cutMulSG, AddSubgroup.closure_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hv' : v = smulEl (v.down (1 : GObj) ⟨0, by decide⟩) oneEl := by
        have hp : v = mkEl (1 : GObj) (v.down (1 : GObj)) := (prD_self (1 : D.Ob) hv).symm
        conv_lhs => rw [hp]
        rw [oneEl, ← mkEl_smul]
        congr 1; funext ⟨i, hi⟩
        have hi0 : i = 0 := by change i < 1 at hi; omega
        subst hi0; simp
      rw [hv', mulEl_smul_right, mulEl_one_right]
      exact U.adm.1 _ u hu
    · intro u hu
      rw [← mulEl_one_right u]
      exact mulEl_mem_cutMulSG hu oneEl_mem_one_full

instance instRectangleD : D.Rectangle where
  cutMonoid := cutMonoidD
  full_one := rfl
  full_mul X Y := by
    apply Cut.sg_injective; apply le_antisymm
    · intro z hz
      have hfz : z ∈ fiberD (X * Y) := hz
      have hz' : z = mkEl (X.down * Y.down) (z.down (X.down * Y.down)) := (prD_self (X * Y) hfz).symm
      rw [hz', vec_eq_sum_basis (X.down * Y.down).dim (z.down (X.down * Y.down))]
      have hmk_sum : ∀ {W : GObj} (s : Finset (Fin (X.down * Y.down).dim))
          (f : Fin (X.down * Y.down).dim → Fin W.dim → KB),
          mkEl W (∑ i ∈ s, f i) = ∑ i ∈ s, mkEl W (f i) := by
        intro W s f
        induction s using Finset.induction_on with
        | empty => simp [mkEl_zero]
        | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mkEl_add, ih]
      rw [hmk_sum]
      refine AddSubgroup.sum_mem _ fun k _ => ?_
      rw [mkEl_smul]
      have hbk : basisVec (X.down * Y.down).dim k.val =
          kronVec (basisVec X.down.dim (k.val / Y.down.dim))
            (basisVec Y.down.dim (k.val % Y.down.dim)) := by
        funext l
        simp only [basisVec, kronVec]
        by_cases hl : l.val = k.val
        · simp [hl]
        · rw [if_neg hl]
          by_cases h1 : l.val / Y.down.dim = k.val / Y.down.dim
          · by_cases h2 : l.val % Y.down.dim = k.val % Y.down.dim
            · exfalso; apply hl
              rw [← Nat.div_add_mod l.val Y.down.dim, ← Nat.div_add_mod k.val Y.down.dim, h1, h2]
            · simp [h1, h2]
          · simp [h1]
      rw [hbk, ← mulEl_mkEl, ← mulEl_smul_left]
      exact mulEl_mem_cutMulSG ((X.full).adm.1 _ _ (mkEl_mem_fiberD X _)) (mkEl_mem_fiberD Y _)
    · change cutMulSG (fiberD X) (fiberD Y) ≤ fiberD (X * Y)
      rw [cutMulSG, AddSubgroup.closure_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hu' : u = mkEl X.down (u.down X.down) := (prD_self X hu).symm
      have hv' : v = mkEl Y.down (v.down Y.down) := (prD_self Y hv).symm
      rw [hu', hv', mulEl_mkEl]
      exact mkEl_mem_fiberD (X * Y) _
  bot_mul U := by
    apply Cut.sg_injective; apply le_antisymm _ bot_le
    change cutMulSG ⊥ U.sg ≤ ⊥
    rw [cutMulSG, AddSubgroup.closure_le]
    rintro _ ⟨u, hu, v, _, rfl⟩
    rw [AddSubgroup.mem_bot.mp hu, mulEl_zero_left]; exact AddSubgroup.zero_mem _
  mul_bot U := by
    apply Cut.sg_injective; apply le_antisymm _ bot_le
    change cutMulSG U.sg ⊥ ≤ ⊥
    rw [cutMulSG, AddSubgroup.closure_le]
    rintro _ ⟨u, _, v, hv, rfl⟩
    rw [AddSubgroup.mem_bot.mp hv, mulEl_zero_right]; exact AddSubgroup.zero_mem _
  sup_mul U V W := by
    apply Cut.sg_injective; apply le_antisymm
    · change cutMulSG (U.sg ⊔ V.sg) W.sg ≤ cutMulSG U.sg W.sg ⊔ cutMulSG V.sg W.sg
      rw [cutMulSG, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, w, hw, rfl⟩
      rcases AddSubgroup.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
      rw [mulEl_add_left]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (mulEl_mem_cutMulSG hu hw))
        (AddSubgroup.mem_sup_right (mulEl_mem_cutMulSG hv hw))
    · change cutMulSG U.sg W.sg ⊔ cutMulSG V.sg W.sg ≤ cutMulSG (U.sg ⊔ V.sg) W.sg
      refine sup_le ?_ ?_
      · rw [cutMulSG, AddSubgroup.closure_le]
        rintro _ ⟨u, hu, w, hw, rfl⟩
        exact mulEl_mem_cutMulSG (AddSubgroup.mem_sup_left hu) hw
      · rw [cutMulSG, AddSubgroup.closure_le]
        rintro _ ⟨v, hv, w, hw, rfl⟩
        exact mulEl_mem_cutMulSG (AddSubgroup.mem_sup_right hv) hw
  mul_sup U V W := by
    apply Cut.sg_injective; apply le_antisymm
    · change cutMulSG U.sg (V.sg ⊔ W.sg) ≤ cutMulSG U.sg V.sg ⊔ cutMulSG U.sg W.sg
      rw [cutMulSG, AddSubgroup.closure_le]
      rintro _ ⟨u, hu, z, hz, rfl⟩
      rcases AddSubgroup.mem_sup.mp hz with ⟨v, hv, w, hw, rfl⟩
      rw [mulEl_add_right]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (mulEl_mem_cutMulSG hu hv))
        (AddSubgroup.mem_sup_right (mulEl_mem_cutMulSG hu hw))
    · change cutMulSG U.sg V.sg ⊔ cutMulSG U.sg W.sg ≤ cutMulSG U.sg (V.sg ⊔ W.sg)
      refine sup_le ?_ ?_
      · rw [cutMulSG, AddSubgroup.closure_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact mulEl_mem_cutMulSG hu (AddSubgroup.mem_sup_left hv)
      · rw [cutMulSG, AddSubgroup.closure_le]
        rintro _ ⟨u, hu, w, hw, rfl⟩
        exact mulEl_mem_cutMulSG hu (AddSubgroup.mem_sup_right hw)
  map_mul {f g U V} hU hV := by
    apply Cut.sg_injective
    change (cutMulSG U.sg V.sg).map (f * g).run = cutMulSG (U.sg.map f.run) (V.sg.map g.run)
    rw [cutMulSG, addSubgroup_map_closure]
    congr 1; ext z
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨f.run u, AddSubgroup.mem_map.mpr ⟨u, hu, rfl⟩,
        g.run v, AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩, kron_run_mulEl f g (hU hu) (hV hv)⟩
    · rintro ⟨_, hu, _, hv, rfl⟩
      rcases AddSubgroup.mem_map.mp hu with ⟨u, hu', rfl⟩
      rcases AddSubgroup.mem_map.mp hv with ⟨v, hv', rfl⟩
      exact ⟨mulEl u v, ⟨u, hu', v, hv', rfl⟩, kron_run_mulEl f g (hU hu') (hV hv')⟩
  map_swap {X Y U V} hU hV := by
    apply Cut.sg_injective
    change (cutMulSG U.sg V.sg).map (X.swap Y).run = cutMulSG V.sg U.sg
    rw [cutMulSG, addSubgroup_map_closure]
    congr 1; ext z
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, u, hu, swap_run_mulEl X Y (hU hu) (hV hv)⟩
    · rintro ⟨v, hv, u, hu, rfl⟩
      exact ⟨mulEl u v, ⟨u, hu, v, hv, rfl⟩, swap_run_mulEl X Y (hU hu) (hV hv)⟩

/-! ## 6. Dyadic Length, ProductLength, and Rank Non-Closure at 1/3 -/

def degEval (X : ObD) (U : D.Cut) : ℝ :=
  ∑ d ∈ Finset.range (X.down.maxDeg + 1),
    (1 / 2 : ℝ) ^ d * (Module.finrank KB (sliceDeg U X.down d) : ℝ)

lemma sliceDeg_eq_bot_of_gt {U : D.Cut} {X : GObj} {d : ℕ} (hd : X.maxDeg < d) :
    sliceDeg U X d = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  funext i
  exact hv.2 i (ne_of_lt (lt_of_le_of_lt (X.deg_le_maxDeg i) hd))

lemma degEval_eq_sum_of_ge (X : ObD) (U : D.Cut) {N : ℕ} (hN : X.down.maxDeg + 1 ≤ N) :
    degEval X U = ∑ d ∈ Finset.range N,
      (1 / 2 : ℝ) ^ d * (Module.finrank KB (sliceDeg U X.down d) : ℝ) := by
  unfold degEval
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro d _ hd
  have hgt : X.down.maxDeg < d := by rw [Finset.mem_range] at hd; omega
  rw [sliceDeg_eq_bot_of_gt hgt, finrank_bot, Nat.cast_zero, mul_zero]

lemma degEval_eq_zero_of_disjoint {U : D.Cut} {X : ObD}
    (h : ∀ x ∈ U, x.down X.down = 0) : degEval X U = 0 := by
  unfold degEval
  apply Finset.sum_eq_zero; intro d _
  have hbot : sliceDeg U X.down d = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    have := h (mkEl X.down v) hv.1
    rwa [mkEl_apply_same] at this
  rw [hbot, finrank_bot, Nat.cast_zero, mul_zero]

def dyadicEval (U : D.Cut) : ℝ :=
  ∑ᶠ X : ObD, degEval X U

lemma dyadicEval_eq_sum {U : D.Cut} {s : Finset ObD}
    (hs : ∀ x ∈ U, ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ s) :
    dyadicEval U = ∑ X ∈ s, degEval X U := by
  unfold dyadicEval
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  intro X hX
  rw [Function.mem_support] at hX
  by_contra hnot
  apply hX
  apply degEval_eq_zero_of_disjoint
  intro x hx
  by_contra hne
  exact hnot (hs x hx X.down hne)

lemma dyadicEval_of_le_full {X : D.Ob} {U : D.Cut} (hU : U ≤ X.full) :
    dyadicEval U = degEval X U := by
  have hs : ∀ x ∈ U, ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ ({X} : Finset ObD) := by
    intro x hx Y hne
    rw [Finset.mem_singleton]
    by_contra hne'
    exact hne (hU hx Y (fun h => hne' (ULift.ext h)))
  rw [dyadicEval_eq_sum hs, Finset.sum_singleton]

lemma degEval_mono {X : ObD} {U V : D.Cut} (h : U ≤ V) : degEval X U ≤ degEval X V := by
  unfold degEval
  refine Finset.sum_le_sum fun d _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Submodule.finrank_mono (show sliceDeg U X.down d ≤ sliceDeg V X.down d from
    fun v hv => ⟨h hv.1, hv.2⟩)

lemma degEval_val (X : ObD) (U V : D.Cut) :
    degEval X (U ⊓ V) + degEval X (U ⊔ V) = degEval X U + degEval X V := by
  unfold degEval
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sliceDeg_inf, sliceDeg_sup, ← mul_add, ← mul_add]
  congr 1
  let A : Submodule KB (Fin X.down.dim → KB) := sliceDeg U X.down d
  let B : Submodule KB (Fin X.down.dim → KB) := sliceDeg V X.down d
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h' : (Module.finrank KB (A ⊓ B : Submodule KB _) : ℝ) +
      (Module.finrank KB (A ⊔ B : Submodule KB _) : ℝ) =
      (Module.finrank KB A : ℝ) + (Module.finrank KB B : ℝ) := by
    exact_mod_cast (add_comm _ _).trans h
  exact h'

instance instLengthD : D.Length where
  eval := dyadicEval
  zero := by
    have hs : ∀ x ∈ (⊥ : D.Cut), ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ (∅ : Finset ObD) := by
      intro x hx Y hne; exact absurd (by rw [AddSubgroup.mem_bot.mp hx]; rfl) hne
    rw [dyadicEval_eq_sum hs, Finset.sum_empty]
  val U V := by
    rcases U.adm.2.2.2 with ⟨sU, hsU⟩
    rcases V.adm.2.2.2 with ⟨sV, hsV⟩
    let s := sU ∪ sV
    have hU : ∀ x ∈ U, ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ s :=
      fun x hx Y hY => Finset.mem_union_left _ (hsU x hx Y hY)
    have hV : ∀ x ∈ V, ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ s :=
      fun x hx Y hY => Finset.mem_union_right _ (hsV x hx Y hY)
    have hInf : ∀ x ∈ U ⊓ V, ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ s :=
      fun x hx Y hY => hU x hx.1 Y hY
    have hSup : ∀ x ∈ U ⊔ V, ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ s := by
      intro x hx Y hY
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      by_cases hu0 : u.down Y = 0
      · have hv0 : v.down Y ≠ 0 := by intro h; apply hY; change u.down Y + v.down Y = 0; rw [hu0, h, add_zero]
        exact hV v hv Y hv0
      · exact hU u hu Y hu0
    rw [dyadicEval_eq_sum hInf, dyadicEval_eq_sum hSup, dyadicEval_eq_sum hU, dyadicEval_eq_sum hV,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ => degEval_val X U V
  map f {U} hU := by
    have hmap : f.map U ≤ f.tgt.full := fun z hz => by
      rcases AddSubgroup.mem_map.mp hz with ⟨u, _, rfl⟩; exact f.good.2.1 u
    have hker : U ⊓ f.ker ≤ f.src.full := inf_le_left.trans hU
    rw [dyadicEval_of_le_full hmap, dyadicEval_of_le_full hker, dyadicEval_of_le_full hU]
    let N := max f.src.down.maxDeg f.tgt.down.maxDeg + 1
    rw [degEval_eq_sum_of_ge f.tgt (f.map U) (by omega : f.tgt.down.maxDeg + 1 ≤ N),
      degEval_eq_sum_of_ge f.src (U ⊓ f.ker) (by omega : f.src.down.maxDeg + 1 ≤ N),
      degEval_eq_sum_of_ge f.src U (by omega : f.src.down.maxDeg + 1 ≤ N),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sliceDeg_map f hU d, sliceDeg_inf_ker f U d, ← mul_add]
    congr 1
    let g := (arrLin f).domRestrict (sliceDeg U f.src.down d)
    have hrk := LinearMap.finrank_range_add_finrank_ker g
    have hrange : LinearMap.range g = (sliceDeg U f.src.down d).map (arrLin f) := by
      ext w; simp [g]
    have hker_eq : Module.finrank KB (LinearMap.ker g) =
        Module.finrank KB (sliceDeg U f.src.down d ⊓ LinearMap.ker (arrLin f) : Submodule KB _) := by
      let e : LinearMap.ker g ≃ₗ[KB] (sliceDeg U f.src.down d ⊓ LinearMap.ker (arrLin f) : Submodule KB _) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    rw [hrange, hker_eq] at hrk
    exact_mod_cast hrk
  mono {U V} hUV := by
    rcases U.adm.2.2.2 with ⟨sU, hsU⟩
    rcases V.adm.2.2.2 with ⟨sV, hsV⟩
    let s := sU ∪ sV
    rw [dyadicEval_eq_sum (s := s) (fun x hx Y hY => Finset.mem_union_left _ (hsU x hx Y hY)),
      dyadicEval_eq_sum (s := s) (fun x hx Y hY => Finset.mem_union_right _ (hsV x hx Y hY))]
    exact Finset.sum_le_sum fun X _ => degEval_mono hUV

lemma finrank_sliceDeg_mul {X Y : D.Ob} {U V : D.Cut} (hU : U ≤ X.full) (hV : V ≤ Y.full) (m : ℕ) :
    Module.finrank KB (sliceDeg (U * V) (X * Y).down m) =
      ∑ p ∈ Finset.range (X.down.maxDeg + 1) ×ˢ Finset.range (Y.down.maxDeg + 1),
        if p.1 + p.2 = m then
          Module.finrank KB (sliceDeg U X.down p.1) * Module.finrank KB (sliceDeg V Y.down p.2)
        else 0 := by
  let M1 := X.down.maxDeg + 1
  let M2 := Y.down.maxDeg + 1
  let rU (d : Fin M1) : ℕ := Module.finrank KB (sliceDeg U X.down d.val)
  let rV (d : Fin M2) : ℕ := Module.finrank KB (sliceDeg V Y.down d.val)
  let bU (d : Fin M1) : Module.Basis (Fin (rU d)) KB (sliceDeg U X.down d.val) :=
    Module.finBasis KB (sliceDeg U X.down d.val)
  let bV (d : Fin M2) : Module.Basis (Fin (rV d)) KB (sliceDeg V Y.down d.val) :=
    Module.finBasis KB (sliceDeg V Y.down d.val)
  let Pairs := { p : Fin M1 × Fin M2 // p.1.val + p.2.val = m }
  let Idx := Σ p : Pairs, Fin (rU p.1.1) × Fin (rV p.1.2)
  let vec : Idx → sliceDeg (U * V) (X * Y).down m := fun q =>
    ⟨kronVec ((bU q.1.1.1 q.2.1 : sliceDeg U X.down q.1.1.1.val) : Fin X.down.dim → KB)
      ((bV q.1.1.2 q.2.2 : sliceDeg V Y.down q.1.1.2.val) : Fin Y.down.dim → KB),
     ⟨by
        change mkEl (X.down * Y.down) (kronVec _ _) ∈ cutMulSG U.sg V.sg
        rw [← mulEl_mkEl]
        exact mulEl_mem_cutMulSG (bU q.1.1.1 q.2.1).property.1 (bV q.1.1.2 q.2.2).property.1,
      by
        have hkd := kronVec_deg (bU q.1.1.1 q.2.1).property.2 (bV q.1.1.2 q.2.2).property.2
        rwa [q.1.2] at hkd⟩⟩
  have hli : LinearIndependent KB vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q0
    have hc_val : ∑ q : Idx, c q • (vec q : Fin (X.down * Y.down).dim → KB) = 0 := by
      have := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this
    let d1 := q0.1.1.1
    let d2 := q0.1.1.2
    have hpair_zero : ∀ (i : Fin X.down.dim) (j : Fin Y.down.dim),
        ∑ a : Fin (rU d1), ∑ b : Fin (rV d2),
          c ⟨q0.1, (a, b)⟩ * ((bU d1 a : sliceDeg U X.down d1.val) : Fin X.down.dim → KB) i *
            ((bV d2 b : sliceDeg V Y.down d2.val) : Fin Y.down.dim → KB) j = 0 := by
      intro i j
      by_cases hi : X.down.deg i = d1.val
      · by_cases hj : Y.down.deg j = d2.val
        · let k : Fin (X.down * Y.down).dim := ⟨i.val * Y.down.dim + j.val, by
            change i.val * Y.down.dim + j.val < X.down.dim * Y.down.dim
            calc i.val * Y.down.dim + j.val < i.val * Y.down.dim + Y.down.dim := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * Y.down.dim := by ring
              _ ≤ X.down.dim * Y.down.dim := Nat.mul_le_mul_right _ i.isLt⟩
          have hk0 := congrFun hc_val k
          rw [Finset.sum_apply, Fintype.sum_sigma] at hk0
          have hd := div_add_mod_unique (a := i.val) j.isLt
          rw [Finset.sum_eq_single q0.1] at hk0
          · rw [Fintype.sum_prod_type] at hk0
            convert hk0 using 1
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [vec, Pi.smul_apply, smul_eq_mul, kronVec, k]
            have h1 : (⟨(i.val * Y.down.dim + j.val) / Y.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩ : Fin X.down.dim) = i :=
              Fin.ext hd.1
            have h2 : (⟨(i.val * Y.down.dim + j.val) % Y.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩ : Fin Y.down.dim) = j :=
              Fin.ext hd.2
            rw [h1, h2, mul_assoc]
          · intro p _ hp
            apply Finset.sum_eq_zero; intro ab _
            simp only [vec, Pi.smul_apply, smul_eq_mul, kronVec, k]
            have h1 : (⟨(i.val * Y.down.dim + j.val) / Y.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩ : Fin X.down.dim) = i :=
              Fin.ext hd.1
            have h2 : (⟨(i.val * Y.down.dim + j.val) % Y.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩ : Fin Y.down.dim) = j :=
              Fin.ext hd.2
            rw [h1, h2]
            by_cases h1eq : p.1.1 = d1
            · have h2ne : p.1.2 ≠ d2 := fun h2eq => hp (Subtype.ext (Prod.ext h1eq h2eq))
              have hdeg2 : Y.down.deg j ≠ p.1.2.val := fun heq => h2ne (Fin.ext (heq.symm.trans hj))
              rw [(bV p.1.2 ab.2).property.2 j hdeg2, mul_zero, mul_zero]
            · have hdeg1 : X.down.deg i ≠ p.1.1.val := fun heq => h1eq (Fin.ext (heq.symm.trans hi))
              rw [(bU p.1.1 ab.1).property.2 i hdeg1, zero_mul, mul_zero]
          · intro h; exact (h (Finset.mem_univ q0.1)).elim
        · apply Finset.sum_eq_zero; intro a _
          apply Finset.sum_eq_zero; intro b _
          rw [(bV d2 b).property.2 j hj, mul_zero]
      · apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        rw [(bU d1 a).property.2 i hi, mul_zero, zero_mul]
    have hinner_zero : ∀ (j : Fin Y.down.dim) (a : Fin (rU d1)),
        ∑ b : Fin (rV d2), c ⟨q0.1, (a, b)⟩ * ((bV d2 b : sliceDeg V Y.down d2.val) : Fin Y.down.dim → KB) j = 0 := by
      intro j a
      have hcomb : ∑ a' : Fin (rU d1),
          (∑ b : Fin (rV d2), c ⟨q0.1, (a', b)⟩ * ((bV d2 b : sliceDeg V Y.down d2.val) : Fin Y.down.dim → KB) j) •
            (bU d1 a') = 0 := by
        apply Subtype.ext; funext i
        rw [Submodule.coe_sum, Finset.sum_apply]
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        have := hpair_zero i j
        convert this using 1
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring
      exact Fintype.linearIndependent_iff.mp (bU d1).linearIndependent _ hcomb a
    have hcomb2 : ∑ b : Fin (rV d2), c ⟨q0.1, (q0.2.1, b)⟩ • (bV d2 b) = 0 := by
      apply Subtype.ext; funext j
      rw [Submodule.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact hinner_zero j q0.2.1
    exact Fintype.linearIndependent_iff.mp (bV d2).linearIndependent _ hcomb2 q0.2.2
  have hsp : ⊤ ≤ Submodule.span KB (Set.range vec) := by
    intro w _
    have hmem : mkEl (X.down * Y.down) w.1 ∈ cutMulSG U.sg V.sg := w.2.1
    let mkSD (z : ElD) (hz : z ∈ cutMulSG U.sg V.sg) : sliceDeg (U * V) (X * Y).down m :=
      ⟨projDegVec (X.down * Y.down) m (z.down (X.down * Y.down)),
       ⟨(cutMulSG_adm (U := U) (V := V)).2.2.1 (X.down * Y.down) m z hz,
        fun k hk => by
          have hk' : (X.down * Y.down).deg k ≠ m := hk
          simp [projDegVec, hk']⟩⟩
    have hspan_gen : ∀ z (hz : z ∈ cutMulSG U.sg V.sg),
        mkSD z hz ∈ Submodule.span KB (Set.range vec) := by
      intro z hz
      refine AddSubgroup.closure_induction
        (p := fun z hz => mkSD z hz ∈ Submodule.span KB (Set.range vec))
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        have hu' : u = mkEl X.down (u.down X.down) := (prD_self X (hU hu)).symm
        have hv' : v = mkEl Y.down (v.down Y.down) := (prD_self Y (hV hv)).symm
        have heq_vec : projDegVec (X.down * Y.down) m ((mulEl u v).down (X.down * Y.down)) =
            ∑ p : Pairs, kronVec (projDegVec X.down p.1.1.val (u.down X.down))
              (projDegVec Y.down p.1.2.val (v.down Y.down)) := by
          conv_lhs => rw [hu', hv', mulEl_mkEl, mkEl_apply_same]
          funext k
          rw [Finset.sum_apply]
          simp only [projDegVec]
          by_cases hk : (X.down * Y.down).deg k = m
          · rw [if_pos hk]
            let p0 : Pairs := ⟨(⟨X.down.deg ⟨k.val / Y.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩,
                Nat.lt_succ_of_le (X.down.deg_le_maxDeg _)⟩,
              ⟨Y.down.deg ⟨k.val % Y.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩,
                Nat.lt_succ_of_le (Y.down.deg_le_maxDeg _)⟩), hk⟩
            rw [Finset.sum_eq_single p0]
            · simp [p0, kronVec, projDegVec]
            · intro p _ hp
              simp only [kronVec, projDegVec]
              by_cases h1 : X.down.deg ⟨k.val / Y.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩ = p.1.1.val
              · have h2 : Y.down.deg ⟨k.val % Y.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩ ≠ p.1.2.val :=
                  fun h2 => hp (Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
                simp [h1, h2]
              · simp [h1]
            · intro h; exact (h (Finset.mem_univ p0)).elim
          · rw [if_neg hk]
            symm; apply Finset.sum_eq_zero; intro p _
            exact kronVec_deg (d1 := p.1.1.val) (d2 := p.1.2.val)
              (fun i hi => by simp [projDegVec, hi])
              (fun i hi => by simp [projDegVec, hi]) k (by rw [p.2]; exact hk)
        have hsub_eq : mkSD (mulEl u v) (mulEl_mem_cutMulSG hu hv) =
            ∑ p : Pairs, ∑ a : Fin (rU p.1.1), ∑ b : Fin (rV p.1.2),
              (((bU p.1.1).repr ⟨projDegVec X.down p.1.1.val (u.down X.down),
                  projDegVec_mem_sliceDeg (by change mkEl X.down (u.down X.down) ∈ U; rwa [← hu']) p.1.1.val⟩ a) *
               ((bV p.1.2).repr ⟨projDegVec Y.down p.1.2.val (v.down Y.down),
                  projDegVec_mem_sliceDeg (by change mkEl Y.down (v.down Y.down) ∈ V; rwa [← hv']) p.1.2.val⟩ b)) •
                vec ⟨p, (a, b)⟩ := by
          apply Subtype.ext
          change projDegVec (X.down * Y.down) m ((mulEl u v).down (X.down * Y.down)) = _
          rw [heq_vec]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hu_exp : projDegVec X.down p.1.1.val (u.down X.down) =
              ∑ a : Fin (rU p.1.1),
                ((bU p.1.1).repr ⟨projDegVec X.down p.1.1.val (u.down X.down),
                  projDegVec_mem_sliceDeg (by change mkEl X.down (u.down X.down) ∈ U; rwa [← hu']) p.1.1.val⟩ a) •
                  ((bU p.1.1 a : sliceDeg U X.down p.1.1.val) : Fin X.down.dim → KB) := by
            have hsr := congrArg Subtype.val ((bU p.1.1).sum_repr ⟨projDegVec X.down p.1.1.val (u.down X.down),
              projDegVec_mem_sliceDeg (by change mkEl X.down (u.down X.down) ∈ U; rwa [← hu']) p.1.1.val⟩)
            rw [Submodule.coe_sum] at hsr
            exact hsr.symm
          have hv_exp : projDegVec Y.down p.1.2.val (v.down Y.down) =
              ∑ b : Fin (rV p.1.2),
                ((bV p.1.2).repr ⟨projDegVec Y.down p.1.2.val (v.down Y.down),
                  projDegVec_mem_sliceDeg (by change mkEl Y.down (v.down Y.down) ∈ V; rwa [← hv']) p.1.2.val⟩ b) •
                  ((bV p.1.2 b : sliceDeg V Y.down p.1.2.val) : Fin Y.down.dim → KB) := by
            have hsr := congrArg Subtype.val ((bV p.1.2).sum_repr ⟨projDegVec Y.down p.1.2.val (v.down Y.down),
              projDegVec_mem_sliceDeg (by change mkEl Y.down (v.down Y.down) ∈ V; rwa [← hv']) p.1.2.val⟩)
            rw [Submodule.coe_sum] at hsr
            exact hsr.symm
          funext k
          conv_lhs => rw [hu_exp, hv_exp]
          rw [Finset.sum_apply]
          simp only [kronVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vec,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hsub_eq]
        exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, (a, b)⟩, rfl⟩)
      · have h0 : mkSD 0 (AddSubgroup.zero_mem _) = 0 := Subtype.ext (projDegVec_zero _ _)
        rw [h0]; exact Submodule.zero_mem _
      · intro x y hx hy ihx ihy
        have hadd : mkSD (x + y) (AddSubgroup.add_mem _ hx hy) = mkSD x hx + mkSD y hy :=
          Subtype.ext (projDegVec_add _ _ _ _)
        rw [hadd]; exact Submodule.add_mem _ ihx ihy
      · intro x hx ihx
        have hneg : mkSD (-x) (AddSubgroup.neg_mem _ hx) = -mkSD x hx := by
          apply Subtype.ext; funext k
          change (if (X.down * Y.down).deg k = m then -(x.down (X.down * Y.down) k) else 0) =
            -(if (X.down * Y.down).deg k = m then x.down (X.down * Y.down) k else 0)
          split_ifs <;> simp
        rw [hneg]; exact Submodule.neg_mem _ ihx
    have hw_eq : w = mkSD (mkEl (X.down * Y.down) w.1) hmem := by
      apply Subtype.ext
      change w.1 = projDegVec (X.down * Y.down) m ((mkEl (X.down * Y.down) w.1).down (X.down * Y.down))
      have hw2 : w.1 ∈ degSpace (X.down * Y.down) m := w.2.2
      rw [mkEl_apply_same, projDegVec_eq_self_of_mem_degSpace hw2]
    rw [hw_eq]
    exact hspan_gen _ hmem
  let bUV : Module.Basis Idx KB (sliceDeg (U * V) (X * Y).down m) := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bUV, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hsum_sub : ∑ p : Pairs, rU p.1.1 * rV p.1.2 =
      ∑ p : Fin M1 × Fin M2, if p.1.val + p.2.val = m then rU p.1 * rV p.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.1) (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_sub, Fintype.sum_prod_type, Finset.sum_product]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin M2,
      if a + b.val = m then Module.finrank KB (sliceDeg U X.down a) * Module.finrank KB (sliceDeg V Y.down b.val) else 0) M1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun b =>
      if a + b = m then Module.finrank KB (sliceDeg U X.down a) * Module.finrank KB (sliceDeg V Y.down b) else 0) M2]

lemma maxDeg_mul_le (X Y : GObj) : (X * Y).maxDeg ≤ X.maxDeg + Y.maxDeg := by
  unfold GObj.maxDeg
  apply Finset.sup_le
  intro k _
  change X.deg ⟨k.val / Y.dim, _⟩ + Y.deg ⟨k.val % Y.dim, _⟩ ≤ _
  exact add_le_add (X.deg_le_maxDeg _) (Y.deg_le_maxDeg _)

instance instProductLengthD : D.ProductLength where
  len_one := by
    change dyadicEval (1 : D.Ob).full = 1
    rw [dyadicEval_of_le_full le_rfl]
    have hmax : (1 : GObj).maxDeg = 0 := by
      unfold GObj.maxDeg
      apply le_antisymm _ (Nat.zero_le _)
      apply Finset.sup_le; intro _ _; rfl
    change degEval (ULift.up (1 : GObj)) (1 : D.Ob).full = 1
    unfold degEval
    rw [hmax]
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, one_mul]
    have htop : sliceDeg (1 : D.Ob).full (1 : GObj) 0 = ⊤ := by
      rw [eq_top_iff]; intro v _
      exact ⟨mkEl_mem_fiberD (1 : D.Ob) v, fun i hi => absurd rfl hi⟩
    rw [htop, finrank_top]
    have hdim : (1 : GObj).dim = 1 := rfl
    simp [hdim]
  len_mul {X Y U V} hU hV := by
    change dyadicEval (U * V) = dyadicEval U * dyadicEval V
    have hUV : U * V ≤ (X * Y).full := by
      rw [Rectangle.full_mul]
      intro z hz
      refine AddSubgroup.closure_induction (p := fun z _ => z ∈ (X.full * Y.full).sg)
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨u, hu, v, hv, rfl⟩; exact mulEl_mem_cutMulSG (hU hu) (hV hv)
      · exact AddSubgroup.zero_mem _
      · intro a b _ _ ha hb; exact AddSubgroup.add_mem _ ha hb
      · intro a _ ha; exact AddSubgroup.neg_mem _ ha
    rw [dyadicEval_of_le_full hUV, dyadicEval_of_le_full hU, dyadicEval_of_le_full hV]
    let M1 := X.down.maxDeg + 1
    let M2 := Y.down.maxDeg + 1
    have hM : (X * Y).down.maxDeg + 1 ≤ M1 + M2 := by
      have hle := maxDeg_mul_le X.down Y.down
      change (X.down * Y.down).maxDeg + 1 ≤ (X.down.maxDeg + 1) + (Y.down.maxDeg + 1)
      omega
    rw [degEval_eq_sum_of_ge (X * Y) (U * V) hM]
    simp_rw [finrank_sliceDeg_mul hU hV]
    unfold degEval
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    simp_rw [Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hlt : p.1 + p.2 < M1 + M2 := by omega
    rw [Finset.sum_eq_single (p.1 + p.2)]
    · simp only [↓reduceIte, Nat.cast_mul, pow_add]; ring
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_range.mpr hlt)).elim

theorem rk_D (X : D.Ob) : X.rk = ∑ i : Fin X.down.dim, (1 / 2 : ℝ) ^ (X.down.deg i) := by
  change dyadicEval X.full = _
  rw [dyadicEval_of_le_full le_rfl]
  unfold degEval
  have hfin : ∀ d : ℕ, Module.finrank KB (sliceDeg X.full X.down d) =
      (Finset.univ.filter fun i : Fin X.down.dim => X.down.deg i = d).card := by
    intro d
    let S := { i : Fin X.down.dim // X.down.deg i = d }
    let vec : S → sliceDeg X.full X.down d := fun i =>
      ⟨basisVec X.down.dim i.1.val,
       ⟨mkEl_mem_fiberD X _, fun j hj => by
         simp only [basisVec]
         split_ifs with hji
         · exact absurd (by rw [show j = i.1 from Fin.ext hji]; exact i.2) hj
         · rfl⟩⟩
    have hli : LinearIndependent KB vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrFun (congrArg Subtype.val hc) i.1
      rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single i] at h0
      · simpa [vec, basisVec] using h0
      · intro j _ hj
        simp [vec, basisVec, show i.1.val ≠ j.1.val from fun h => hj (Subtype.ext (Fin.ext h.symm))]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hsp : ⊤ ≤ Submodule.span KB (Set.range vec) := by
      intro v _
      have hv_eq : v = ∑ i : S, v.1 i.1 • vec i := by
        apply Subtype.ext; funext j
        rw [Submodule.coe_sum, Finset.sum_apply]
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, vec, basisVec]
        by_cases hj : X.down.deg j = d
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro i _ hi
            simp [show j.val ≠ i.1.val from fun h => hi (Subtype.ext (Fin.ext h.symm))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [v.2.2 j hj]
          symm; apply Finset.sum_eq_zero; intro i _
          have hne : j.val ≠ i.1.val := fun h => hj (by rw [show j = i.1 from Fin.ext h]; exact i.2)
          simp [hne]
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let b : Module.Basis S KB (sliceDeg X.full X.down d) := Module.Basis.mk hli hsp
    rw [Module.finrank_eq_card_basis b, Fintype.card_subtype]
  simp_rw [hfin]
  have hfib : ∑ i : Fin X.down.dim, (1 / 2 : ℝ) ^ (X.down.deg i) =
      ∑ d ∈ Finset.range (X.down.maxDeg + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin X.down.dim => X.down.deg i = d), (1 / 2 : ℝ) ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := X.down.deg) (t := Finset.range (X.down.maxDeg + 1))
      (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (X.down.deg_le_maxDeg i)))]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem rk_ne_one_third (X : D.Ob) : X.rk ≠ (1 / 3 : ℝ) := by
  intro h
  rw [rk_D] at h
  let M := X.down.maxDeg
  have hmul : (3 : ℝ) * (2 : ℝ) ^ M * (∑ i : Fin X.down.dim, (1 / 2 : ℝ) ^ (X.down.deg i)) =
      (3 : ℝ) * (2 : ℝ) ^ M * (1 / 3 : ℝ) := congrArg ((3 : ℝ) * (2 : ℝ) ^ M * ·) h
  have hrhs : (3 : ℝ) * (2 : ℝ) ^ M * (1 / 3 : ℝ) = ((2 ^ M : ℕ) : ℝ) := by
    push_cast; ring
  have hlhs : (3 : ℝ) * (2 : ℝ) ^ M * (∑ i : Fin X.down.dim, (1 / 2 : ℝ) ^ (X.down.deg i)) =
      ((3 * ∑ i : Fin X.down.dim, 2 ^ (M - X.down.deg i) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sum, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : X.down.deg i ≤ M := X.down.deg_le_maxDeg i
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - X.down.deg i) * (2 : ℝ) ^ (X.down.deg i) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_assoc, ← mul_pow]
    norm_num
  rw [hlhs, hrhs] at hmul
  have hnat : 3 * ∑ i : Fin X.down.dim, 2 ^ (M - X.down.deg i) = 2 ^ M :=
    Nat.cast_injective hmul
  have hdvd : 3 ∣ 2 ^ M := ⟨∑ i : Fin X.down.dim, 2 ^ (M - X.down.deg i), hnat.symm⟩
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

def seqObj (i : ℕ) : D.Ob :=
  ULift.up ⟨∑ j ∈ Finset.range i, 4 ^ j, fun _ => 2 * i⟩

lemma geom_four (i : ℕ) : 3 * (∑ j ∈ Finset.range i, 4 ^ j) + 1 = 4 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

theorem rk_seqObj (i : ℕ) : (seqObj i).rk = (1 - (1 / 4 : ℝ) ^ i) / 3 := by
  rw [rk_D]
  change ∑ _ : Fin (∑ j ∈ Finset.range i, 4 ^ j), (1 / 2 : ℝ) ^ (2 * i) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (1 / 2 : ℝ) ^ (2 * i) = (1 / 4 : ℝ) ^ i := by
    rw [pow_mul]; norm_num
  rw [hpow]
  have hg : (3 : ℝ) * ((∑ j ∈ Finset.range i, 4 ^ j : ℕ) : ℝ) + 1 = (4 : ℝ) ^ i := by
    exact_mod_cast geom_four i
  have h4ne : (4 : ℝ) ^ i ≠ 0 := by positivity
  have h14 : (1 / 4 : ℝ) ^ i = ((4 : ℝ) ^ i)⁻¹ := by rw [one_div, inv_pow]
  rw [h14]
  field_simp [h4ne]
  linarith

theorem tendsto_rk_seqObj : Tendsto (fun i => (seqObj i).rk) atTop (nhds (1 / 3 : ℝ)) := by
  simp_rw [rk_seqObj]
  have h0 : Tendsto (fun i : ℕ => (1 / 4 : ℝ) ^ i) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (3 : ℝ)
  simpa using h1

end Conjectures.Cuts.DyadicRefute
