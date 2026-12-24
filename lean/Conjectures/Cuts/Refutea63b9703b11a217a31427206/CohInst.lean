import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.Model
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.SubQuot
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.SheetInst

noncomputable section

namespace Conjectures.Cuts.Refutea63b9703b11a217a31427206

open scoped BigOperators NNReal ENNReal
open Classical
open MeasureTheory Set
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open El GInst

/-!
Construction of W : Coh with W.Strict, W.Metric, W.Dense, and proof that
¬ W.TiltCompat via the 2-dimensional F2[x]/(x^2)-module A.
-/

namespace Counterexample

theorem arr_id_iso (X : G.Ob) : X.id.Iso := by
  constructor
  · apply Cut.sg_injective
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      have h1 : pr X x = 0 := h0
      rw [pr_self X hx] at h1
      exact h1
    · rintro rfl; exact ⟨AddSubgroup.zero_mem _, map_zero _⟩
  · apply Cut.sg_injective
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact pr_mem X y
    · intro hx; exact ⟨x, hx, pr_self X hx⟩

theorem arr_id_comp (f : G.Arr) : Arr.comp f.tgt.id f = f := by
  refine arr_ext rfl rfl ?_
  apply AddMonoidHom.ext; intro x
  change pr f.tgt (f.run x) = f.run x
  exact pr_self f.tgt (f.good.tgt_mem x)

theorem arr_comp_id (f : G.Arr) : Arr.comp f f.src.id = f := by
  refine arr_ext rfl rfl ?_
  apply AddMonoidHom.ext; intro x
  change f.run (pr f.src x) = f.run x
  exact f.good.src_eq x

abbrev idMap : G.Map G where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := id
  arr := id
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

instance : idMap.Total := ⟨fun _ => trivial⟩

instance : idMap.PP where
  cut := id
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ := fun _ _ _ => rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl

instance : idMap.Sym where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := (1 : G.Ob).id
  split X Y := (X * Y).id
  unit_on := ⟨rfl, rfl⟩
  split_on X Y := ⟨rfl, rfl⟩
  unit_iso := arr_id_iso 1
  split_iso X Y _ _ := arr_id_iso (X * Y)
  split_one_mul X _ := by
    change Arr.comp ((1 : G.Ob).id * X.id) ((1 * X).id) = X.id
    rw [Tensor.id_one, one_mul, one_mul]
    exact arr_id_comp X.id
  split_mul_one X _ := by
    change Arr.comp (X.id * (1 : G.Ob).id) ((X * 1).id) = X.id
    rw [Tensor.id_one, mul_one, mul_one]
    exact arr_id_comp X.id
  split_assoc X Y Z _ _ _ := by
    change Arr.comp ((X * Y).id * Z.id) (((X * Y) * Z).id) =
      Arr.comp (X.id * (Y * Z).id) ((X * (Y * Z)).id)
    rw [← Tensor.id_mul (X * Y) Z, ← Tensor.id_mul X (Y * Z), mul_assoc X Y Z]
  natural f g _ _ _ _ := by
    change Arr.comp (f * g) (f.src * g.src).id = Arr.comp (f.tgt * g.tgt).id (f * g)
    exact (arr_comp_id (f * g)).trans (arr_id_comp (f * g)).symm
  swap X Y _ _ := by
    change Arr.comp (X.swap Y) (X * Y).id = Arr.comp (Y * X).id (X.swap Y)
    have hs : (X.swap Y).src = X * Y := (Tensor.braid_on X Y).src
    have ht : (X.swap Y).tgt = Y * X := (Tensor.braid_on X Y).tgt
    rw [← hs, arr_comp_id, ← ht, arr_id_comp]

instance : idMap.StrictAdd where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl

instance : idMap.StrictSub where
  incl _ _ _ _ _ := rfl

instance : idMap.StrictQuot where
  proj _ _ _ _ _ := rfl

instance : idMap.StrictMul where
  unit_one := rfl
  split_id _ _ _ _ := rfl

instance : idMap.StrictTag where
  enter _ _ _ := rfl

instance : idMap.Strict where

abbrev ov : Coh.Over G where
  C := G
  η := idMap
  charge := degCharge
  Bundle _ := True
  bundle_iff _ := ⟨fun _ _ _ h => h, fun _ => trivial⟩
  pos A hrk hne := by
    exfalso
    apply hne
    have hcard : (A.basis.card : ℝ) = 0 := by
      simpa [rk_eq_card] using hrk
    have h0 : A.basis.card = 0 := Nat.cast_eq_zero.mp hcard
    have hempty : A.basis = ∅ := Finset.card_eq_zero.mp h0
    have hA0 : A = 0 := (Obj.basis_eq_empty_iff A).mp hempty
    subst hA0
    exact Cut.sg_injective fiber_zero
  torsion A := ⟨⊥, bot_le, rfl, trivial⟩
  cover A := ⟨A.id, rfl, trivial, (arr_id_iso A).2⟩
  one := trivial
  mul _ _ := trivial
  flat {A} _ := Biexact.flat A
  d_mul {A} _ B := degCharge_mul A B

abbrev W : Coh := ov.coh

theorem W_sat_eq {A : W.C.Ob} {X : W.G.Cut} (hX : X ≤ A.full) : W.sat A X = X := by
  have hex : ∃ U : W.C.Cut, W.Saturated A U ∧ W.η.cut U = X :=
    ⟨X, ⟨hX, trivial⟩, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact hspec.2

theorem W_deg_eq {A : W.C.Ob} {X : W.G.Cut} (hX : X ≤ A.full) : W.deg A X = degCharge X := by
  change degCharge (W.sat A X) = degCharge X
  rw [W_sat_eq hX]

theorem W_reg_iff {A : W.C.Ob} {X : W.G.Cut} : W.Reg A X ↔ X ≤ A.full :=
  ⟨fun h => h.le, fun h => ⟨⟨trivial, h⟩, ⟨X, h, rfl⟩⟩⟩

instance : W.Strict where
  tag := show G.Tag from inferInstance
  zero := show G.StrictZero from inferInstance
  strict := show idMap.Strict from inferInstance
  roof A := A.id
  roof_tgt _ := rfl
  roof_src _ := trivial
  roof_epi A := (arr_id_iso A).2
  roof_id _ := rfl
  rename {p i} _ _ hi hisrc := ⟨i, hisrc, hi, rfl, fun h => False.elim (h trivial)⟩
  compare _ heq _ := heq
  roof_mul h := False.elim (h trivial)
  roof_plus A B := by
    let A' : Obj := A
    let B' : Obj := B
    refine arr_ext rfl rfl ?_
    apply AddMonoidHom.ext; intro z
    change pr (A'.plus B') z =
      inl A' B' (pr A' (fst A' B' z)) +
        pr (A'.plus B') (inr A' B' (pr B' (snd A' B' (pr (A'.plus B') z))))
    rw [(snd_isHom A' B').src_eq z,
        pr_self A' ((fst_isHom A' B').tgt_mem z),
        pr_self B' ((snd_isHom A' B').tgt_mem z),
        pr_self (A'.plus B') ((inr_isHom A' B').tgt_mem _)]
    exact (pair_fst_snd A' B' z).symm
  roof_tag A r := by
    refine ⟨rfl, ?_⟩
    let A' : G.Ob := A
    change Arr.comp (A'.tag r).id (A'.enter r) = Arr.comp (A'.enter r) A'.id
    have hs : (A'.enter r).src = A' := (Tag.enter_on A' r).src
    have ht : (A'.enter r).tgt = A'.tag r := (Tag.enter_on A' r).tgt
    have h1 := arr_id_comp (A'.enter r)
    have h2 := arr_comp_id (A'.enter r)
    rw [ht] at h1
    rw [hs] at h2
    exact h1.trans h2.symm
  roof_quot _ h := False.elim (h trivial)
  roof_sub _ h := False.elim (h trivial)

instance : W.Dense where
  visible {_A X} h := ⟨h, subset_closure ⟨h, ⟨X, h.le, rfl⟩⟩⟩

instance : W.Metric where
  complete := show G.Complete from inferInstance
  closed {A} _ := by
    let A' : G.Ob := A
    have hset : { p : G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1 } =
        ⋃ Y ∈ Set.Iic A'.full, ({Y} ×ˢ Set.Iic (W.deg A Y)) := by
      ext ⟨Y, y⟩
      simp only [Set.mem_ofPred_eq, W_reg_iff, Set.mem_iUnion, Set.mem_Iic, Set.mem_prod,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hY, hy⟩; exact ⟨Y, hY, rfl, hy⟩
      · rintro ⟨Z, hZ, rfl, hy⟩; exact ⟨hZ, hy⟩
    change IsClosed { p : G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1 }
    rw [hset]
    have : Finite (Set.Iic A'.full) := finite_Iic A'.full
    exact (Set.toFinite (Set.Iic A'.full)).isClosed_biUnion fun Y _ =>
      isClosed_singleton.prod isClosed_Iic
  bdd {A} _ := by
    let A' : G.Ob := A
    have : Finite (Set.Iic A'.full) := finite_Iic A'.full
    have hfin : (W.deg A '' Set.Iic A'.full).Finite := (Set.toFinite (Set.Iic A'.full)).image _
    obtain ⟨c, hc⟩ := hfin.bddAbove
    refine ⟨c, fun X hX => hc ⟨X, W_reg_iff.mp hX, rfl⟩⟩

/-! ### The 2-dimensional witness A and contradiction with TiltCompat -/

def witnessDg : Fin 2 → ℤ := ![0, -1]
def witnessMat : Fin 2 → Fin 2 → ZMod 2 := fun j i => if j = 1 ∧ i = 0 then 1 else 0

def witnessNZ : NZ :=
  NZ.ofFin 0 2 (by omega) witnessDg witnessMat
    (fun j i h => by
      fin_cases j <;> fin_cases i <;> simp [witnessMat, witnessDg] at h ⊢)
    (fun k i => by
      fin_cases k <;> fin_cases i <;> simp [witnessMat, Fin.sum_univ_two])

def A : G.Ob := Obj.ofNZ witnessNZ

def k0 : Key := Key.single 0 0
def k1 : Key := Key.single 0 1

theorem k0_ne_k1 : k0 ≠ k1 := by
  intro h
  have := Key.single_injective 0 h
  omega

theorem A_basis : A.basis = {k0, k1} := by
  ext k
  change k ∈ Finset.univ.image (fun i : Fin 2 => Key.single 0 i.val) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Fin.exists_fin_two]
  simp [k0, k1, eq_comm]

theorem k0_mem_A : k0 ∈ A.basis := by rw [A_basis]; simp
theorem k1_mem_A : k1 ∈ A.basis := by rw [A_basis]; simp

theorem A_deg_k0 : A.deg k0 = 0 := NZ.ofFin_deg 0 2 (by omega) witnessDg witnessMat _ _ 0
theorem A_deg_k1 : A.deg k1 = -1 := NZ.ofFin_deg 0 2 (by omega) witnessDg witnessMat _ _ 1

theorem A_degs : A.basis.image A.deg = {0, -1} := by
  rw [A_basis, Finset.image_insert, Finset.image_singleton, A_deg_k0, A_deg_k1]

theorem A_act_k1_k0 : A.act k1 k0 = 1 := NZ.ofFin_act 0 2 (by omega) witnessDg witnessMat _ _ 1 0
theorem A_act_k0_k0 : A.act k0 k0 = 0 := NZ.ofFin_act 0 2 (by omega) witnessDg witnessMat _ _ 0 0
theorem A_act_k0_k1 : A.act k0 k1 = 0 := NZ.ofFin_act 0 2 (by omega) witnessDg witnessMat _ _ 0 1
theorem A_act_k1_k1 : A.act k1 k1 = 0 := NZ.ofFin_act 0 2 (by omega) witnessDg witnessMat _ _ 1 1

def e0 : El := basisVec A k0
def e1 : El := basisVec A k1

theorem opT_e0 : opT A e0 = e1 := by
  rw [e0, opT_basisVec A k0_mem_A, A_basis, Finset.sum_pair k0_ne_k1,
      A_act_k0_k0, A_act_k1_k0, zero_smul, one_smul, zero_add]
  rfl

theorem opT_e1 : opT A e1 = 0 := by
  rw [e1, opT_basisVec A k1_mem_A, A_basis, Finset.sum_pair k0_ne_k1,
      A_act_k0_k1, A_act_k1_k1, zero_smul, zero_smul, add_zero]

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : El => x.coeff (A, k0)) h
  rw [e0, basisVec_apply, if_pos rfl] at h1
  exact one_ne_zero h1

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : El => x.coeff (A, k1)) h
  rw [e1, basisVec_apply, if_pos rfl] at h1
  exact one_ne_zero h1

theorem degSub_A_0_fiber_card :
    Module.finrank (ZMod 2) (degSub A 0 (fiber A)) = 1 := by
  rw [degSub_fiber_finrank, A_basis]
  have hfilt : ({k0, k1} : Finset Key).filter (fun k => A.deg k = 0) = {k0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · rfl
      · rw [A_deg_k1] at hd; omega
    · rintro rfl; exact ⟨Or.inl rfl, A_deg_k0⟩
  rw [hfilt, Finset.card_singleton]

theorem degSub_A_neg1_fiber_card :
    Module.finrank (ZMod 2) (degSub A (-1) (fiber A)) = 1 := by
  rw [degSub_fiber_finrank, A_basis]
  have hfilt : ({k0, k1} : Finset Key).filter (fun k => A.deg k = -1) = {k1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · rw [A_deg_k0] at hd; omega
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, A_deg_k1⟩
  rw [hfilt, Finset.card_singleton]

theorem e0_mem_degSub_0 : e0 ∈ degSub A 0 (fiber A) :=
  ⟨basisVec_mem_fiber k0_mem_A, by rw [e0, projDeg_basisVec A 0 k0_mem_A, if_pos A_deg_k0]⟩

theorem e1_mem_degSub_neg1 : e1 ∈ degSub A (-1) (fiber A) :=
  ⟨basisVec_mem_fiber k1_mem_A, by rw [e1, projDeg_basisVec A (-1) k1_mem_A, if_pos A_deg_k1]⟩

theorem degSub_eq_of_finrank_eq {V W : Submodule (ZMod 2) El} (hVW : V ≤ W)
    [Module.Finite (ZMod 2) W]
    (hfr : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W) : V = W := by
  let V' : Submodule (ZMod 2) W := Submodule.comap W.subtype V
  have he : V ≃ₗ[ZMod 2] V' :=
    { toFun := fun x => ⟨⟨x.val, hVW x.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨y.val.val, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfr' : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) W := by
    rw [← he.finrank_eq, hfr]
  have htop : V' = ⊤ := Submodule.eq_top_of_finrank_eq hfr'
  apply le_antisymm hVW
  intro x hx
  have hm : (⟨x, hx⟩ : W) ∈ V' := by rw [htop]; trivial
  exact hm

theorem score_A_le (t : ℝ) {X : G.Cut} (hX : X ≤ A.full) :
    (W.D A).score t X ≤ 2 * max (-1 / 2 - t) 0 := by
  have hdegX : W.deg (A : W.C.Ob) X = degCharge X := W_deg_eq (A := (A : W.C.Ob)) hX
  change W.deg (A : W.C.Ob) X - t * len X ≤ _
  rw [hdegX]
  change weightedEval (fun n => (n : ℝ)) X - t * weightedEval (fun _ => 1) X ≤ _
  rw [weightedEval_of_le_full (fun n => (n : ℝ)) hX, weightedEval_of_le_full (fun _ => 1) hX]
  unfold fiberWeight
  have hinfX : X.sg ⊓ fiber A = X.sg := inf_eq_left.mpr hX
  rw [hinfX, A_degs]
  have h01 : (0 : ℤ) ≠ -1 := by omega
  rw [Finset.sum_pair h01, Finset.sum_pair h01]
  set d0 := Module.finrank (ZMod 2) (degSub A 0 X.sg)
  set d1 := Module.finrank (ZMod 2) (degSub A (-1) X.sg)
  haveI : Module.Finite (ZMod 2) (degSub A 0 (fiber A)) := moduleFinite_degSub 0 le_rfl
  haveI : Module.Finite (ZMod 2) (degSub A (-1) (fiber A)) := moduleFinite_degSub (-1) le_rfl
  have hd0_le : d0 ≤ 1 := by
    rw [← degSub_A_0_fiber_card]
    exact Submodule.finrank_mono (fun x hx => ⟨hX hx.1, hx.2⟩)
  have hd1_le : d1 ≤ 1 := by
    rw [← degSub_A_neg1_fiber_card]
    exact Submodule.finrank_mono (fun x hx => ⟨hX hx.1, hx.2⟩)
  have hd0_le_d1 : d0 ≤ d1 := by
    by_cases h0 : d0 = 0
    · omega
    · have hd0_eq : d0 = 1 := by omega
      have heq0 : degSub A 0 X.sg = degSub A 0 (fiber A) :=
        degSub_eq_of_finrank_eq (fun x hx => ⟨hX hx.1, hx.2⟩) (by rw [degSub_A_0_fiber_card]; exact hd0_eq)
      have he0 : e0 ∈ X.sg := (heq0 ▸ e0_mem_degSub_0).1
      have he1 : e1 ∈ degSub A (-1) X.sg := by
        refine ⟨?_, e1_mem_degSub_neg1.2⟩
        rw [← opT_e0]
        exact (isGood_of_le_full hX).t_inv e0 he0
      have hne_bot : degSub A (-1) X.sg ≠ ⊥ := by
        intro hbot
        rw [hbot, Submodule.mem_bot] at he1
        exact e1_ne_zero he1
      have : Module.Finite (ZMod 2) (degSub A (-1) X.sg) := moduleFinite_degSub (-1) hX
      have hpos : 0 < d1 := Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨e1, he1⟩, fun h => e1_ne_zero (congrArg Subtype.val h)⟩
      omega
  have hsimp : ((0 : ℤ) : ℝ) * (d0 : ℝ) + ((-1 : ℤ) : ℝ) * (d1 : ℝ) -
      t * (1 * (d0 : ℝ) + 1 * (d1 : ℝ)) = -(d1 : ℝ) - t * ((d0 : ℝ) + (d1 : ℝ)) := by
    push_cast; ring
  rw [hsimp]
  have hcases : (d0 = 0 ∧ d1 = 0) ∨ (d0 = 0 ∧ d1 = 1) ∨ (d0 = 1 ∧ d1 = 1) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; simp
  · rw [h0, h1]; push_cast
    by_cases ht : -1 / 2 - t ≤ 0
    · linarith [le_max_right (-1 / 2 - t) 0]
    · linarith [le_max_left (-1 / 2 - t) 0]
  · rw [h0, h1]; push_cast
    linarith [le_max_left (-1 / 2 - t) 0]

theorem H_A_eq (t : ℝ) : (W.D A).H t = 2 * max (-1 / 2 - t) 0 := by
  unfold Deg.H
  have hne : ((W.D A).score t '' {X | (W.D A).Reg X}).Nonempty :=
    ⟨(W.D A).score t ⊥, ⊥, W_reg_iff.mpr bot_le, rfl⟩
  have hbdd : BddAbove ((W.D A).score t '' {X | (W.D A).Reg X}) := by
    refine ⟨2 * max (-1 / 2 - t) 0, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    exact score_A_le t (W_reg_iff.mp hX)
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨X, hX, rfl⟩
    exact score_A_le t (W_reg_iff.mp hX)
  · by_cases ht : -1 / 2 - t ≤ 0
    · rw [max_eq_right ht, mul_zero]
      have h0 : (W.D A).score t ⊥ = 0 := by
        let Ac : W.C.Ob := A
        change W.deg Ac ⊥ - t * len (⊥ : G.Cut) = 0
        rw [W_deg_eq (A := Ac) bot_le, degCharge.zero, Cut.len_bot]
        ring
      rw [← h0]
      exact le_csSup hbdd ⟨⊥, W_reg_iff.mpr bot_le, rfl⟩
    · rw [max_eq_left (le_of_not_ge ht)]
      have hfull : (W.D A).score t A.full = 2 * (-1 / 2 - t) := by
        let Ac : W.C.Ob := A
        change W.deg Ac A.full - t * len A.full = _
        rw [W_deg_eq (A := Ac) (X := A.full) le_rfl]
        change degCharge.obj A - t * A.rk = _
        rw [degCharge_full A, rk_eq_card A, A_basis, Finset.sum_pair k0_ne_k1,
            Finset.card_pair k0_ne_k1, A_deg_k0, A_deg_k1]
        norm_num
        ring
      rw [← hfull]
      exact le_csSup hbdd ⟨A.full, W_reg_iff.mpr le_rfl, rfl⟩

/-! ### Computing H (A * A) -/

def k00 : Key := k0 * k0
def k01 : Key := k0 * k1
def k10 : Key := k1 * k0
def k11 : Key := k1 * k1

theorem k_prod_inj {a1 a2 b1 b2 : Key} (ha1 : a1 ∈ A.basis) (ha2 : a2 ∈ A.basis)
    (h : a1 * b1 = a2 * b2) : a1 = a2 ∧ b1 = b2 := by
  have hl := congrArg (Key.leftSplit A.shape) h
  have hr := congrArg (Key.rightSplit A.shape) h
  rw [Key.leftSplit_mul A.shape a1 b1 (A.basis_shape ha1),
      Key.leftSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hl
  rw [Key.rightSplit_mul A.shape a1 b1 (A.basis_shape ha1),
      Key.rightSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hr
  exact ⟨hl, hr⟩

theorem AA_basis : (A * A).basis = {k00, k01, k10, k11} := by
  rw [Obj.mul_basis, A_basis]
  ext k
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a, b, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨k0, k0, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
    · exact ⟨k0, k1, ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩
    · exact ⟨k1, k0, ⟨Or.inr rfl, Or.inl rfl⟩, rfl⟩
    · exact ⟨k1, k1, ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩

theorem k00_mem_AA : k00 ∈ (A * A).basis := Obj.mul_mem_basis k0_mem_A k0_mem_A
theorem k01_mem_AA : k01 ∈ (A * A).basis := Obj.mul_mem_basis k0_mem_A k1_mem_A
theorem k10_mem_AA : k10 ∈ (A * A).basis := Obj.mul_mem_basis k1_mem_A k0_mem_A
theorem k11_mem_AA : k11 ∈ (A * A).basis := Obj.mul_mem_basis k1_mem_A k1_mem_A

theorem AA_deg_k00 : (A * A).deg k00 = 0 := by rw [k00, Obj.mul_deg_apply k0_mem_A k0_mem_A, A_deg_k0]; omega
theorem AA_deg_k01 : (A * A).deg k01 = -1 := by rw [k01, Obj.mul_deg_apply k0_mem_A k1_mem_A, A_deg_k0, A_deg_k1]; omega
theorem AA_deg_k10 : (A * A).deg k10 = -1 := by rw [k10, Obj.mul_deg_apply k1_mem_A k0_mem_A, A_deg_k1, A_deg_k0]; omega
theorem AA_deg_k11 : (A * A).deg k11 = -2 := by rw [k11, Obj.mul_deg_apply k1_mem_A k1_mem_A, A_deg_k1]; omega

theorem AA_degs : (A * A).basis.image (A * A).deg = {0, -1, -2} := by
  rw [AA_basis, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, AA_deg_k00, AA_deg_k01, AA_deg_k10, AA_deg_k11]
  ext n
  simp

def e00 : El := e0 * e0
def e01 : El := e0 * e1
def e10 : El := e1 * e0
def e11 : El := e1 * e1

theorem e00_eq : e00 = basisVec (A * A) k00 := by simp [e00, e0, k00]
theorem e01_eq : e01 = basisVec (A * A) k01 := by simp [e01, e0, e1, k01]
theorem e10_eq : e10 = basisVec (A * A) k10 := by simp [e10, e0, e1, k10]
theorem e11_eq : e11 = basisVec (A * A) k11 := by simp [e11, e1, k11]

theorem e0_mem_fiber : e0 ∈ fiber A := basisVec_mem_fiber k0_mem_A
theorem e1_mem_fiber : e1 ∈ fiber A := basisVec_mem_fiber k1_mem_A

theorem opT_e00 : opT (A * A) e00 = e10 + e01 := by
  rw [e00, opT_mul A A e0_mem_fiber e0_mem_fiber, opT_e0]
  rfl

theorem opT_e10 : opT (A * A) e10 = e11 := by
  rw [e10, opT_mul A A e1_mem_fiber e0_mem_fiber,
      opT_e1, opT_e0, zero_mul, zero_add]
  rfl

theorem opT_e01 : opT (A * A) e01 = e11 := by
  rw [e01, opT_mul A A e0_mem_fiber e1_mem_fiber,
      opT_e0, opT_e1, mul_zero, add_zero]
  rfl

theorem opT_e10_add_e01 : opT (A * A) (e10 + e01) = 0 := by
  rw [map_add, opT_e10, opT_e01]
  apply MonoidAlgebra.coeff_injective
  ext p
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact CharTwo.add_self_eq_zero (e11.coeff p)

theorem k01_ne_k10 : k01 ≠ k10 := by
  intro h
  exact k0_ne_k1 (k_prod_inj k0_mem_A k1_mem_A h).1

theorem e10_add_e01_ne_zero : e10 + e01 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : El => x.coeff (A * A, k10)) h
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, e10_eq, e01_eq, basisVec_apply, basisVec_apply,
      if_pos rfl, if_neg (fun heq => k01_ne_k10 (Prod.mk.inj heq).2), add_zero] at h1
  exact one_ne_zero h1

theorem e11_ne_zero : e11 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : El => x.coeff (A * A, k11)) h
  rw [e11_eq, basisVec_apply, if_pos rfl] at h1
  exact one_ne_zero h1

theorem degSub_AA_0_fiber_card :
    Module.finrank (ZMod 2) (degSub (A * A) 0 (fiber (A * A))) = 1 := by
  rw [degSub_fiber_finrank, AA_basis]
  have hfilt : ({k00, k01, k10, k11} : Finset Key).filter (fun k => (A * A).deg k = 0) = {k00} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · rfl
      · rw [AA_deg_k01] at hd; omega
      · rw [AA_deg_k10] at hd; omega
      · rw [AA_deg_k11] at hd; omega
    · rintro rfl; exact ⟨Or.inl rfl, AA_deg_k00⟩
  rw [hfilt, Finset.card_singleton]

theorem degSub_AA_neg1_fiber_card :
    Module.finrank (ZMod 2) (degSub (A * A) (-1) (fiber (A * A))) = 2 := by
  rw [degSub_fiber_finrank, AA_basis]
  have hfilt : ({k00, k01, k10, k11} : Finset Key).filter (fun k => (A * A).deg k = -1) = {k01, k10} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · rw [AA_deg_k00] at hd; omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [AA_deg_k11] at hd; omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), AA_deg_k01⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), AA_deg_k10⟩
  rw [hfilt, Finset.card_pair k01_ne_k10]

theorem degSub_AA_neg2_fiber_card :
    Module.finrank (ZMod 2) (degSub (A * A) (-2) (fiber (A * A))) = 1 := by
  rw [degSub_fiber_finrank, AA_basis]
  have hfilt : ({k00, k01, k10, k11} : Finset Key).filter (fun k => (A * A).deg k = -2) = {k11} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · rw [AA_deg_k00] at hd; omega
      · rw [AA_deg_k01] at hd; omega
      · rw [AA_deg_k10] at hd; omega
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), AA_deg_k11⟩
  rw [hfilt, Finset.card_singleton]

theorem e00_mem_degSub_0 : e00 ∈ degSub (A * A) 0 (fiber (A * A)) :=
  ⟨by rw [e00_eq]; exact basisVec_mem_fiber k00_mem_AA,
   by rw [e00_eq, projDeg_basisVec (A * A) 0 k00_mem_AA, if_pos AA_deg_k00]⟩

theorem e10_mem_degSub_neg1 : e10 ∈ degSub (A * A) (-1) (fiber (A * A)) :=
  ⟨by rw [e10_eq]; exact basisVec_mem_fiber k10_mem_AA,
   by rw [e10_eq, projDeg_basisVec (A * A) (-1) k10_mem_AA, if_pos AA_deg_k10]⟩

theorem e01_mem_degSub_neg1 : e01 ∈ degSub (A * A) (-1) (fiber (A * A)) :=
  ⟨by rw [e01_eq]; exact basisVec_mem_fiber k01_mem_AA,
   by rw [e01_eq, projDeg_basisVec (A * A) (-1) k01_mem_AA, if_pos AA_deg_k01]⟩

theorem e11_mem_degSub_neg2 : e11 ∈ degSub (A * A) (-2) (fiber (A * A)) :=
  ⟨by rw [e11_eq]; exact basisVec_mem_fiber k11_mem_AA,
   by rw [e11_eq, projDeg_basisVec (A * A) (-2) k11_mem_AA, if_pos AA_deg_k11]⟩

/-- The destabilizing 2-dimensional submodule U0 = span(e00, e10 + e01) inside A * A. -/
def U0sg : AddSubgroup El :=
  (Submodule.span (ZMod 2) ({e00, e10 + e01} : Set El)).toAddSubgroup

theorem U0sg_le_fiber : U0sg ≤ fiber (A * A) := by
  intro x hx
  have hsub : Submodule.span (ZMod 2) ({e00, e10 + e01} : Set El) ≤ toSubmodule (fiber (A * A)) := by
    rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact e00_mem_degSub_0.1
    · exact (fiber (A * A)).add_mem e10_mem_degSub_neg1.1 e01_mem_degSub_neg1.1
  exact hsub hx

theorem U0sg_isGood : IsGood (A * A) U0sg where
  le_fiber := U0sg_le_fiber
  graded n x hx := by
    change x ∈ Submodule.span (ZMod 2) ({e00, e10 + e01} : Set El) at hx
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact U0sg.add_mem ha hb)
      (fun c a _ ha => by
        have hs : projDeg (A * A) n (c • a) = c • projDeg (A * A) n a :=
          (toLinearMap (projDeg (A * A) n)).map_smul c a
        rw [hs]; exact (toSubmodule U0sg).smul_mem c ha) hx
    rintro v (rfl | rfl)
    · by_cases hn : n = 0
      · subst hn; rw [e00_mem_degSub_0.2]; exact Submodule.subset_span (Or.inl rfl)
      · rw [← e00_mem_degSub_0.2, projDeg_projDeg_ne (A * A) hn]; exact AddSubgroup.zero_mem _
    · by_cases hn : n = -1
      · subst hn
        rw [map_add, e10_mem_degSub_neg1.2, e01_mem_degSub_neg1.2]
        exact Submodule.subset_span (Or.inr rfl)
      · rw [map_add, ← e10_mem_degSub_neg1.2, ← e01_mem_degSub_neg1.2,
            projDeg_projDeg_ne (A * A) hn, projDeg_projDeg_ne (A * A) hn, add_zero]
        exact AddSubgroup.zero_mem _
  t_inv x hx := by
    change x ∈ Submodule.span (ZMod 2) ({e00, e10 + e01} : Set El) at hx
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact U0sg.add_mem ha hb)
      (fun c a _ ha => by
        have hs : opT (A * A) (c • a) = c • opT (A * A) a :=
          (toLinearMap (opT (A * A))).map_smul c a
        rw [hs]; exact (toSubmodule U0sg).smul_mem c ha) hx
    rintro v (rfl | rfl)
    · rw [opT_e00]; exact Submodule.subset_span (Or.inr rfl)
    · rw [opT_e10_add_e01]; exact AddSubgroup.zero_mem _

theorem U0sg_isAdm : IsAdm U0sg where
  closed C x hx := by
    by_cases h : C = A * A
    · subst h; rwa [pr_self (A * A) (U0sg_le_fiber hx)]
    · rw [pr_ne h (U0sg_le_fiber hx)]; exact AddSubgroup.zero_mem _
  good_piece C := by
    by_cases h : C = A * A
    · subst h; rw [inf_eq_left.mpr U0sg_le_fiber]; exact U0sg_isGood
    · have heq : U0sg ⊓ fiber C = ⊥ := by
        ext x
        simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
        constructor
        · rintro ⟨hx1, hx2⟩
          have h1 := pr_self C hx2
          rw [pr_ne h (U0sg_le_fiber hx1)] at h1
          exact h1.symm
        · rintro rfl; exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
      rw [heq]; exact isGood_bot C
  finite := ⟨{A * A}, fun x hx => by simp [pr_self (A * A) (U0sg_le_fiber hx)]⟩

def U0 : G.Cut := ⟨U0sg, U0sg_isAdm⟩

theorem U0_le_AA : U0 ≤ (A * A).full := U0sg_le_fiber

theorem U0_degSub_0_finrank : Module.finrank (ZMod 2) (degSub (A * A) 0 U0sg) = 1 := by
  have hle : degSub (A * A) 0 U0sg ≤ degSub (A * A) 0 (fiber (A * A)) :=
    fun x hx => ⟨U0sg_le_fiber hx.1, hx.2⟩
  haveI : Module.Finite (ZMod 2) (degSub (A * A) 0 (fiber (A * A))) := moduleFinite_degSub 0 le_rfl
  have h1 : Module.finrank (ZMod 2) (degSub (A * A) 0 U0sg) ≤ 1 := by
    rw [← degSub_AA_0_fiber_card]; exact Submodule.finrank_mono hle
  have hmem : e00 ∈ degSub (A * A) 0 U0sg :=
    ⟨Submodule.subset_span (Or.inl rfl), e00_mem_degSub_0.2⟩
  have hne : e00 ≠ 0 := by
    intro h
    have hv := congrArg (fun x : El => x.coeff (A * A, k00)) h
    rw [e00_eq, basisVec_apply, if_pos rfl] at hv
    exact one_ne_zero hv
  have : Module.Finite (ZMod 2) (degSub (A * A) 0 U0sg) := moduleFinite_degSub 0 U0sg_le_fiber
  have h2 : 0 < Module.finrank (ZMod 2) (degSub (A * A) 0 U0sg) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨e00, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩
  omega

theorem U0_degSub_neg1_finrank : Module.finrank (ZMod 2) (degSub (A * A) (-1) U0sg) = 1 := by
  have heq : degSub (A * A) (-1) U0sg = Submodule.span (ZMod 2) {e10 + e01} := by
    apply le_antisymm
    · intro x ⟨hxU, hpx⟩
      have hmem : x ∈ Submodule.span (ZMod 2) ({e00, e10 + e01} : Set El) := hxU
      rw [Submodule.mem_span_pair] at hmem
      rcases hmem with ⟨a, b, rfl⟩
      have hp : projDeg (A * A) (-1) (a • e00 + b • (e10 + e01)) = b • (e10 + e01) := by
        rw [map_add]
        have hs1 : projDeg (A * A) (-1) (a • e00) = a • projDeg (A * A) (-1) e00 :=
          (toLinearMap (projDeg (A * A) (-1))).map_smul _ _
        have hs2 : projDeg (A * A) (-1) (b • (e10 + e01)) = b • projDeg (A * A) (-1) (e10 + e01) :=
          (toLinearMap (projDeg (A * A) (-1))).map_smul _ _
        rw [hs1, hs2, ← e00_mem_degSub_0.2, projDeg_projDeg_ne (A * A) (by omega : (-1 : ℤ) ≠ 0),
            smul_zero, zero_add, map_add, e10_mem_degSub_neg1.2, e01_mem_degSub_neg1.2]
      rw [← hpx, hp]
      exact Submodule.smul_mem _ b (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨Submodule.subset_span (Or.inr rfl),
        by rw [map_add, e10_mem_degSub_neg1.2, e01_mem_degSub_neg1.2]⟩
  rw [heq, finrank_span_singleton e10_add_e01_ne_zero]

theorem U0_degSub_neg2_finrank : Module.finrank (ZMod 2) (degSub (A * A) (-2) U0sg) = 0 := by
  have heq : degSub (A * A) (-2) U0sg = ⊥ := by
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · rintro ⟨hxU, hpx⟩
      have hmem : x ∈ Submodule.span (ZMod 2) ({e00, e10 + e01} : Set El) := hxU
      rw [Submodule.mem_span_pair] at hmem
      rcases hmem with ⟨a, b, rfl⟩
      rw [← hpx, map_add]
      have hs1 : projDeg (A * A) (-2) (a • e00) = a • projDeg (A * A) (-2) e00 :=
        (toLinearMap (projDeg (A * A) (-2))).map_smul _ _
      have hs2 : projDeg (A * A) (-2) (b • (e10 + e01)) = b • projDeg (A * A) (-2) (e10 + e01) :=
        (toLinearMap (projDeg (A * A) (-2))).map_smul _ _
      rw [hs1, hs2, ← e00_mem_degSub_0.2, projDeg_projDeg_ne (A * A) (by omega : (-2 : ℤ) ≠ 0),
          map_add, ← e10_mem_degSub_neg1.2, ← e01_mem_degSub_neg1.2,
          projDeg_projDeg_ne (A * A) (by omega : (-2 : ℤ) ≠ -1),
          projDeg_projDeg_ne (A * A) (by omega : (-2 : ℤ) ≠ -1)]
      simp
    · rintro rfl; exact Submodule.zero_mem _
  rw [heq, finrank_bot]

theorem score_AA_le (t : ℝ) {X : G.Cut} (hX : X ≤ (A * A).full) :
    (W.D (A * A)).score t X ≤ 2 * max (-1 / 2 - t) 0 + 2 * max (-3 / 2 - t) 0 := by
  have hdegX : W.deg ((A * A) : W.C.Ob) X = degCharge X := W_deg_eq (A := ((A * A) : W.C.Ob)) hX
  change W.deg ((A * A) : W.C.Ob) X - t * len X ≤ _
  rw [hdegX]
  change weightedEval (fun n => (n : ℝ)) X - t * weightedEval (fun _ => 1) X ≤ _
  rw [weightedEval_of_le_full (fun n => (n : ℝ)) hX, weightedEval_of_le_full (fun _ => 1) hX]
  unfold fiberWeight
  have hinfX : X.sg ⊓ fiber (A * A) = X.sg := inf_eq_left.mpr hX
  rw [hinfX, AA_degs]
  have hsum3 : ∀ f : ℤ → ℝ, ∑ n ∈ ({0, -1, -2} : Finset ℤ), f n = f 0 + f (-1) + f (-2) := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  rw [hsum3, hsum3]
  set d0 := Module.finrank (ZMod 2) (degSub (A * A) 0 X.sg)
  set d1 := Module.finrank (ZMod 2) (degSub (A * A) (-1) X.sg)
  set d2 := Module.finrank (ZMod 2) (degSub (A * A) (-2) X.sg)
  haveI : Module.Finite (ZMod 2) (degSub (A * A) 0 (fiber (A * A))) := moduleFinite_degSub 0 le_rfl
  haveI : Module.Finite (ZMod 2) (degSub (A * A) (-1) (fiber (A * A))) := moduleFinite_degSub (-1) le_rfl
  haveI : Module.Finite (ZMod 2) (degSub (A * A) (-2) (fiber (A * A))) := moduleFinite_degSub (-2) le_rfl
  have hd0_le : d0 ≤ 1 := by
    rw [← degSub_AA_0_fiber_card]
    exact Submodule.finrank_mono (fun x hx => ⟨hX hx.1, hx.2⟩)
  have hd1_le : d1 ≤ 2 := by
    rw [← degSub_AA_neg1_fiber_card]
    exact Submodule.finrank_mono (fun x hx => ⟨hX hx.1, hx.2⟩)
  have hd2_le : d2 ≤ 1 := by
    rw [← degSub_AA_neg2_fiber_card]
    exact Submodule.finrank_mono (fun x hx => ⟨hX hx.1, hx.2⟩)
  have himp1 : d0 = 1 → 1 ≤ d1 := by
    intro hd0
    have heq0 : degSub (A * A) 0 X.sg = degSub (A * A) 0 (fiber (A * A)) :=
      degSub_eq_of_finrank_eq (fun x hx => ⟨hX hx.1, hx.2⟩) (by rw [degSub_AA_0_fiber_card]; exact hd0)
    have he00 : e00 ∈ X.sg := (heq0 ▸ e00_mem_degSub_0).1
    have hv : e10 + e01 ∈ degSub (A * A) (-1) X.sg := by
      refine ⟨?_, by rw [map_add, e10_mem_degSub_neg1.2, e01_mem_degSub_neg1.2]⟩
      rw [← opT_e00]
      exact (isGood_of_le_full hX).t_inv e00 he00
    have : Module.Finite (ZMod 2) (degSub (A * A) (-1) X.sg) := moduleFinite_degSub (-1) hX
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨e10 + e01, hv⟩, fun h => e10_add_e01_ne_zero (congrArg Subtype.val h)⟩
  have himp2 : d1 = 2 → 1 ≤ d2 := by
    intro hd1
    have heq1 : degSub (A * A) (-1) X.sg = degSub (A * A) (-1) (fiber (A * A)) :=
      degSub_eq_of_finrank_eq (fun x hx => ⟨hX hx.1, hx.2⟩) (by rw [degSub_AA_neg1_fiber_card]; exact hd1)
    have he10 : e10 ∈ X.sg := (heq1 ▸ e10_mem_degSub_neg1).1
    have hv : e11 ∈ degSub (A * A) (-2) X.sg := by
      refine ⟨?_, e11_mem_degSub_neg2.2⟩
      rw [← opT_e10]
      exact (isGood_of_le_full hX).t_inv e10 he10
    have : Module.Finite (ZMod 2) (degSub (A * A) (-2) X.sg) := moduleFinite_degSub (-2) hX
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨e11, hv⟩, fun h => e11_ne_zero (congrArg Subtype.val h)⟩
  have hsimp : ((0 : ℤ) : ℝ) * (d0 : ℝ) + ((-1 : ℤ) : ℝ) * (d1 : ℝ) + ((-2 : ℤ) : ℝ) * (d2 : ℝ) -
      t * (1 * (d0 : ℝ) + 1 * (d1 : ℝ) + 1 * (d2 : ℝ)) =
      -(d1 : ℝ) - 2 * (d2 : ℝ) - t * ((d0 : ℝ) + (d1 : ℝ) + (d2 : ℝ)) := by
    push_cast; ring
  rw [hsimp]
  have h1 := le_max_left (-1 / 2 - t) 0
  have h2 := le_max_right (-1 / 2 - t) 0
  have h3 := le_max_left (-3 / 2 - t) 0
  have h4 := le_max_right (-3 / 2 - t) 0
  have hcases : (d0 = 0 ∧ d1 = 0 ∧ d2 = 0) ∨ (d0 = 0 ∧ d1 = 0 ∧ d2 = 1) ∨
      (d0 = 0 ∧ d1 = 1 ∧ d2 = 0) ∨ (d0 = 0 ∧ d1 = 1 ∧ d2 = 1) ∨
      (d0 = 0 ∧ d1 = 2 ∧ d2 = 1) ∨ (d0 = 1 ∧ d1 = 1 ∧ d2 = 0) ∨
      (d0 = 1 ∧ d1 = 1 ∧ d2 = 1) ∨ (d0 = 1 ∧ d1 = 2 ∧ d2 = 1) := by omega
  rcases hcases with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ |
      ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
  · rw [h0, h1', h2']; push_cast; linarith
  · rw [h0, h1', h2']; push_cast
    by_cases ht1 : -1 / 2 ≤ t
    · linarith
    · by_cases ht2 : -3 / 2 ≤ t <;> linarith
  · rw [h0, h1', h2']; push_cast
    by_cases ht1 : -1 / 2 ≤ t <;> linarith
  · rw [h0, h1', h2']; push_cast
    by_cases ht1 : -1 / 2 ≤ t
    · linarith
    · by_cases ht2 : -3 / 2 ≤ t <;> linarith
  · rw [h0, h1', h2']; push_cast
    by_cases ht1 : -1 / 2 ≤ t
    · linarith
    · by_cases ht2 : -3 / 2 ≤ t <;> linarith
  · rw [h0, h1', h2']; push_cast; linarith
  · rw [h0, h1', h2']; push_cast
    by_cases ht1 : -1 / 2 ≤ t
    · linarith
    · by_cases ht2 : -3 / 2 ≤ t <;> linarith
  · rw [h0, h1', h2']; push_cast; linarith

theorem H_AA_eq (t : ℝ) :
    (W.D (A * A)).H t = 2 * max (-1 / 2 - t) 0 + 2 * max (-3 / 2 - t) 0 := by
  unfold Deg.H
  have hne : ((W.D (A * A)).score t '' {X | (W.D (A * A)).Reg X}).Nonempty :=
    ⟨(W.D (A * A)).score t ⊥, ⊥, W_reg_iff.mpr bot_le, rfl⟩
  have hbdd : BddAbove ((W.D (A * A)).score t '' {X | (W.D (A * A)).Reg X}) := by
    refine ⟨2 * max (-1 / 2 - t) 0 + 2 * max (-3 / 2 - t) 0, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    exact score_AA_le t (W_reg_iff.mp hX)
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨X, hX, rfl⟩
    exact score_AA_le t (W_reg_iff.mp hX)
  · by_cases ht1 : -1 / 2 ≤ t
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero, add_zero]
      have h0 : (W.D (A * A)).score t ⊥ = 0 := by
        change W.deg ((A * A) : W.C.Ob) ⊥ - t * len (⊥ : G.Cut) = 0
        rw [W_deg_eq (A := ((A * A) : W.C.Ob)) bot_le, degCharge.zero, Cut.len_bot]; ring
      rw [← h0]
      exact le_csSup hbdd ⟨⊥, W_reg_iff.mpr bot_le, rfl⟩
    · by_cases ht2 : -3 / 2 ≤ t
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), mul_zero, add_zero]
        have hU0 : (W.D (A * A)).score t U0 = 2 * (-1 / 2 - t) := by
          change W.deg ((A * A) : W.C.Ob) U0 - t * len U0 = _
          rw [W_deg_eq (A := ((A * A) : W.C.Ob)) U0_le_AA]
          change weightedEval (fun n => (n : ℝ)) U0 - t * weightedEval (fun _ => 1) U0 = _
          rw [weightedEval_of_le_full (fun n => (n : ℝ)) U0_le_AA,
              weightedEval_of_le_full (fun _ => 1) U0_le_AA]
          unfold fiberWeight
          have hinfU0 : U0.sg ⊓ fiber (A * A) = U0.sg := inf_eq_left.mpr U0_le_AA
          rw [hinfU0, AA_degs]
          have hsum3 : ∀ f : ℤ → ℝ, ∑ n ∈ ({0, -1, -2} : Finset ℤ), f n = f 0 + f (-1) + f (-2) := by
            intro f
            rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
          rw [hsum3, hsum3]
          change ((0 : ℤ) : ℝ) * (Module.finrank (ZMod 2) (degSub (A * A) 0 U0sg) : ℝ) +
            ((-1 : ℤ) : ℝ) * (Module.finrank (ZMod 2) (degSub (A * A) (-1) U0sg) : ℝ) +
            ((-2 : ℤ) : ℝ) * (Module.finrank (ZMod 2) (degSub (A * A) (-2) U0sg) : ℝ) -
            t * (1 * (Module.finrank (ZMod 2) (degSub (A * A) 0 U0sg) : ℝ) +
              1 * (Module.finrank (ZMod 2) (degSub (A * A) (-1) U0sg) : ℝ) +
              1 * (Module.finrank (ZMod 2) (degSub (A * A) (-2) U0sg) : ℝ)) = _
          rw [U0_degSub_0_finrank, U0_degSub_neg1_finrank, U0_degSub_neg2_finrank]
          norm_num; ring
        rw [← hU0]
        exact le_csSup hbdd ⟨U0, W_reg_iff.mpr U0_le_AA, rfl⟩
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        have hfull : (W.D (A * A)).score t (A * A).full = 2 * (-1 / 2 - t) + 2 * (-3 / 2 - t) := by
          let AAc : W.C.Ob := A * A
          change W.deg AAc (A * A).full - t * len (A * A).full = _
          rw [W_deg_eq (A := AAc) (X := (A * A).full) le_rfl]
          change degCharge.obj (A * A) - t * (A * A).rk = _
          rw [degCharge_mul A A]
          have hrkAA : (A * A).rk = A.rk * A.rk := by
            change len (A * A).full = len A.full * len A.full
            rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
          have hrkA : A.rk = 2 := by rw [rk_eq_card A, A_basis, Finset.card_pair k0_ne_k1]; norm_num
          have hdegA : degCharge.obj A = -1 := by
            rw [degCharge_full A, A_basis, Finset.sum_pair k0_ne_k1, A_deg_k0, A_deg_k1]; norm_num
          rw [hrkAA, hrkA, hdegA]
          ring
        rw [← hfull]
        exact le_csSup hbdd ⟨(A * A).full, W_reg_iff.mpr le_rfl, rfl⟩

/-! ### Explicit SLaw computations and final contradiction -/

theorem slaw_dirac_call (a t : ℝ) : (SLaw.dirac a).call t = max (a - t) 0 := by
  change ∫ x, max (x - t) 0 ∂(Measure.dirac a) = _
  rw [integral_dirac]

theorem slaw_smul_call (c : ℝ≥0) (a : SLaw) (t : ℝ) :
    (c • a).call t = (c : ℝ) * a.call t := by
  change ∫ x, max (x - t) 0 ∂((c : ℝ≥0∞) • a.μ) = _
  rw [integral_smul_measure]
  exact smul_eq_mul (c : ℝ) (a.call t)

theorem slaw_add_call (a b : SLaw) (t : ℝ) :
    (a + b).call t = a.call t + b.call t := by
  change ∫ x, max (x - t) 0 ∂(a.μ + b.μ) = _
  rw [integral_add_measure (Strike.payoff a.integrable t) (Strike.payoff b.integrable t)]
  rfl

theorem slaw_dirac_mul (a b : ℝ) : SLaw.dirac a * SLaw.dirac b = SLaw.dirac (a + b) := by
  apply SLaw.ext
  change (Measure.dirac a).conv (Measure.dirac b) = Measure.dirac (a + b)
  unfold Measure.conv
  rw [Measure.dirac_prod_dirac, Measure.map_dirac' measurable_add]

def sigA : SLaw := (2 : ℝ≥0) • SLaw.dirac (-1 / 2 : ℝ)
def sigAA : SLaw := (2 : ℝ≥0) • SLaw.dirac (-1 / 2 : ℝ) + (2 : ℝ≥0) • SLaw.dirac (-3 / 2 : ℝ)

theorem sigA_call (t : ℝ) : sigA.call t = (W.D A).H t := by
  rw [H_A_eq, sigA, slaw_smul_call, slaw_dirac_call]
  norm_num

theorem sigAA_call (t : ℝ) : sigAA.call t = (W.D (A * A)).H t := by
  rw [H_AA_eq, sigAA, slaw_add_call, slaw_smul_call, slaw_smul_call,
      slaw_dirac_call, slaw_dirac_call]
  norm_num

theorem slope_A_eq : W.slope A = sigA := by
  have hex : ∃ σ : SLaw, σ.call = (W.D A).H := ⟨sigA, funext sigA_call⟩
  have hspec : (W.slope A).call = (W.D A).H := Classical.epsilon_spec hex
  apply SLaw.ext
  exact Strike.ext (W.slope A).integrable sigA.integrable fun s => by
    change (W.slope A).call s = sigA.call s
    rw [hspec, sigA_call]

theorem slope_AA_eq : W.slope (A * A) = sigAA := by
  have hex : ∃ σ : SLaw, σ.call = (W.D (A * A)).H := ⟨sigAA, funext sigAA_call⟩
  have hspec : (W.slope (A * A)).call = (W.D (A * A)).H := Classical.epsilon_spec hex
  apply SLaw.ext
  exact Strike.ext (W.slope (A * A)).integrable sigAA.integrable fun s => by
    change (W.slope (A * A)).call s = sigAA.call s
    rw [hspec, sigAA_call]

theorem not_tiltCompat : ¬ W.TiltCompat := by
  intro hTilt
  have hmul : W.slope (A * A) = W.slope A * W.slope A :=
    Coh.slope_mul (W := W) (A := A) (B := A) trivial trivial
  rw [slope_AA_eq, slope_A_eq] at hmul
  have hcall := congrArg (fun σ : SLaw => σ.call (-1)) hmul
  have hL : sigAA.call (-1) = 1 := by
    rw [sigAA_call, H_AA_eq]
    norm_num
  have hR : (sigA * sigA).call (-1) = 0 := by
    have hprod : sigA * sigA = (4 : ℝ≥0) • SLaw.dirac (-1 : ℝ) := by
      unfold sigA
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, slaw_dirac_mul]
      norm_num
    rw [hprod, slaw_smul_call, slaw_dirac_call]
    norm_num
  linarith

theorem refute_main :
    ¬ (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [W.Metric] [W.Dense], W.TiltCompat) := by
  intro hall
  exact not_tiltCompat (hall (W := W))

end Counterexample
end Conjectures.Cuts.Refutea63b9703b11a217a31427206
