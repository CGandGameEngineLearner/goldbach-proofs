import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFree

open scoped BigOperators Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectKey

abbrev ObT : Type 1 := Lab
abbrev VecT (X : Lab) : Type 0 := Key.Basis X.key → ℝ
abbrev FiberT (X : Lab) : Type 1 := ULift.{1} (VecT X)
abbrev ElT : Type 1 := Π₀ (X : Lab), FiberT X

instance (X : Lab) : AddCommGroup (FiberT X) := ULift.addCommGroup

instance (X : Lab) : SMul ℝ (FiberT X) where
  smul c x := ULift.up (c • x.down)

instance (X : Lab) : Module ℝ (FiberT X) :=
  { smul_add := fun c x y => by apply ULift.ext; exact smul_add c x.down y.down
  , add_smul := fun c d x => by apply ULift.ext; exact add_smul c d x.down
  , mul_smul := fun c d x => by apply ULift.ext; exact mul_smul c d x.down
  , one_smul := fun x => by apply ULift.ext; exact one_smul ℝ x.down
  , zero_smul := fun x => by apply ULift.ext; exact zero_smul ℝ x.down
  , smul_zero := fun c => by apply ULift.ext; exact smul_zero c }

instance : Module ℝ ElT := DFinsupp.module

lemma el_smul_add (c : ℝ) (a b : ElT) : c • (a + b) = c • a + c • b := by
  ext X i; change c * ((a X).down i + (b X).down i) = c * (a X).down i + c * (b X).down i; ring

lemma el_smul_zero (c : ℝ) : c • (0 : ElT) = 0 := by
  ext X i; change c * (0 : ℝ) = 0; ring

lemma el_smul_neg (c : ℝ) (a : ElT) : c • (-a) = -(c • a) := by
  ext X i; change c * -(a X).down i = -(c * (a X).down i); ring

def singleEl (X : Lab) (v : VecT X) : ElT :=
  DFinsupp.single (β := FiberT) X (ULift.up v)

lemma singleEl_apply_same (X : Lab) (v : VecT X) :
    singleEl X v X = ULift.up v := by
  simp [singleEl]

lemma singleEl_apply_ne {X Y : Lab} (h : Y ≠ X) (v : VecT X) :
    singleEl X v Y = 0 :=
  DFinsupp.single_eq_of_ne h

lemma singleEl_zero (X : Lab) : singleEl X 0 = 0 := by
  change DFinsupp.single (β := FiberT) X (0 : FiberT X) = 0
  exact DFinsupp.single_zero (i := X)

lemma singleEl_add (X : Lab) (u v : VecT X) :
    singleEl X (u + v) = singleEl X u + singleEl X v := by
  refine DFinsupp.ext fun Y => ?_
  by_cases h : Y = X
  · subst h; simp only [singleEl, DFinsupp.add_apply, DFinsupp.single_eq_same]; rfl
  · simp [singleEl, DFinsupp.single_eq_of_ne h]

lemma singleEl_neg (X : Lab) (v : VecT X) :
    singleEl X (-v) = -singleEl X v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← singleEl_add, neg_add_cancel, singleEl_zero]

lemma singleEl_smul (X : Lab) (c : ℝ) (v : VecT X) :
    singleEl X (c • v) = c • singleEl X v := by
  ext Y i
  by_cases h : Y = X
  · subst h; simp [singleEl]
  · change (singleEl X (c • v) Y).down i = c * (singleEl X v Y).down i
    rw [singleEl_apply_ne h, singleEl_apply_ne h]
    change (0 : ℝ) = c * 0
    ring

lemma singleEl_injective (X : Lab) : Function.Injective (singleEl X) := by
  intro u v h
  have := congrArg (fun x : ElT => (x X).down) h
  simpa [singleEl_apply_same] using this

lemma el_val_cast (x : ElT) {X Y : Lab} (h : X = Y) (i : Key.Basis X.key) :
    (x X).down i = (x Y).down (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) h) i) := by
  subst h; rfl

lemma singleEl_cast {X Y : Lab} (h : X = Y) (v : VecT X) (w : VecT Y)
    (hvw : ∀ i : Key.Basis X.key,
      v i = w (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) h) i)) :
    singleEl X v = singleEl Y w := by
  subst h
  congr 1
  funext i
  exact hvw i

def prHom (X : Lab) : ElT →+ ElT :=
  (DFinsupp.singleAddHom (fun Z : Lab => FiberT Z) X).comp
    (DFinsupp.evalAddMonoidHom X)

def fiberSub (X : Lab) : AddSubgroup ElT :=
  { carrier := {x : ElT | ∀ Y : Lab, Y ≠ X → x Y = 0}
  , add_mem' := fun {a b} ha hb Y hY => by simp [ha Y hY, hb Y hY]
  , zero_mem' := fun Y _ => by simp
  , neg_mem' := fun {a} ha Y hY => by simp [ha Y hY] }

lemma prHom_eq_singleEl (X : Lab) (x : ElT) :
    prHom X x = singleEl X (x X).down := rfl

lemma singleEl_mem_fiberSub (X : Lab) (v : VecT X) :
    singleEl X v ∈ fiberSub X := fun _ hY => singleEl_apply_ne hY v

lemma eq_singleEl_of_mem_fiberSub {X : Lab} {x : ElT} (hx : x ∈ fiberSub X) :
    x = singleEl X (x X).down := by
  ext Y i
  by_cases h : Y = X
  · subst h; simp [singleEl]
  · rw [singleEl_apply_ne h, hx Y h]

lemma prHom_mem (X : Lab) (x : ElT) : prHom X x ∈ fiberSub X :=
  singleEl_mem_fiberSub X (x X).down

lemma prHom_self (X : Lab) {x : ElT} (hx : x ∈ fiberSub X) : prHom X x = x :=
  (eq_singleEl_of_mem_fiberSub hx).symm

lemma prHom_ne {X Y : Lab} {x : ElT} (hne : X ≠ Y) (hx : x ∈ fiberSub Y) :
    prHom X x = 0 := by
  rw [prHom_eq_singleEl]
  have h0 : x X = 0 := hx X hne
  rw [h0]
  exact singleEl_zero X

lemma prHom_smul (X : Lab) (c : ℝ) (x : ElT) :
    prHom X (c • x) = c • prHom X x := by
  rw [prHom_eq_singleEl, prHom_eq_singleEl]
  exact singleEl_smul X c (x X).down

def admPred (U : AddSubgroup ElT) : Prop :=
  (∃ s : Finset Lab, ∀ x ∈ U, ∀ Y : Lab, Y ∉ s → x Y = 0) ∧
  (∀ (c : ℝ) (x : ElT), x ∈ U → c • x ∈ U) ∧
  (∀ (X : Lab) (x : ElT), x ∈ U → prHom X x ∈ U)

def mkArr (X Y : Lab) (f : VecT X →ₗ[ℝ] VecT Y) : ElT →+ ElT where
  toFun x := singleEl Y (f (x X).down)
  map_zero' := by simp [singleEl_zero]
  map_add' a b := by
    change singleEl Y (f ((a X).down + (b X).down)) =
      singleEl Y (f (a X).down) + singleEl Y (f (b X).down)
    rw [map_add, singleEl_add]

lemma mkArr_apply (X Y : Lab) (f : VecT X →ₗ[ℝ] VecT Y) (x : ElT) :
    mkArr X Y f x = singleEl Y (f (x X).down) := rfl

lemma mkArr_singleEl (X Y : Lab) (f : VecT X →ₗ[ℝ] VecT Y) (v : VecT X) :
    mkArr X Y f (singleEl X v) = singleEl Y (f v) := by
  rw [mkArr_apply, singleEl_apply_same]

lemma mkArr_smul (X Y : Lab) (f : VecT X →ₗ[ℝ] VecT Y) (c : ℝ) (x : ElT) :
    mkArr X Y f (c • x) = c • mkArr X Y f x := by
  rw [mkArr_apply, mkArr_apply]
  change singleEl Y (f (c • (x X).down)) = c • singleEl Y (f (x X).down)
  rw [map_smul, singleEl_smul]

def arrowsSub (X Y : Lab) : AddSubgroup (ElT →+ ElT) :=
  { carrier := {f : ElT →+ ElT |
      (∀ x, f (prHom X x) = f x) ∧
      (∀ x, f x ∈ fiberSub Y) ∧
      (∀ (c : ℝ) (x : ElT), f (c • x) = c • f x)}
  , add_mem' := fun {f g} hf hg =>
      ⟨fun x => by simp [hf.1 x, hg.1 x],
       fun x => (fiberSub Y).add_mem (hf.2.1 x) (hg.2.1 x),
       fun c x => by
         change f (c • x) + g (c • x) = c • (f x + g x)
         rw [hf.2.2 c x, hg.2.2 c x, el_smul_add]⟩
  , zero_mem' :=
      ⟨fun _ => rfl, fun _ => (fiberSub Y).zero_mem, fun _ _ => (el_smul_zero _).symm⟩
  , neg_mem' := fun {f} hf =>
      ⟨fun x => by simp [hf.1 x],
       fun x => (fiberSub Y).neg_mem (hf.2.1 x),
       fun c x => by
         change -(f (c • x)) = c • (-f x)
         rw [hf.2.2 c x, el_smul_neg]⟩ }

lemma mkArr_mem (X Y : Lab) (f : VecT X →ₗ[ℝ] VecT Y) :
    mkArr X Y f ∈ arrowsSub X Y :=
  ⟨fun x => by rw [prHom_eq_singleEl, mkArr_singleEl, mkArr_apply],
   fun x => singleEl_mem_fiberSub Y (f (x X).down),
   mkArr_smul X Y f⟩

def plusEquivLab (X Y : Lab) :
    Key.Basis X.key ⊕ Key.Basis Y.key ≃ Key.Basis (Lab.plus X Y).key :=
  (Key.plusEquiv X.key Y.key).trans (Equiv.cast (congrArg Key.Basis (Lab.key_plus X Y).symm))

def fstLin (X Y : Lab) : VecT (Lab.plus X Y) →ₗ[ℝ] VecT X where
  toFun v i := v (plusEquivLab X Y (Sum.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndLin (X Y : Lab) : VecT (Lab.plus X Y) →ₗ[ℝ] VecT Y where
  toFun v j := v (plusEquivLab X Y (Sum.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inlLin (X Y : Lab) : VecT X →ₗ[ℝ] VecT (Lab.plus X Y) where
  toFun v k := match (plusEquivLab X Y).symm k with
    | Sum.inl i => v i
    | Sum.inr _ => 0
  map_add' a b := by
    funext k
    change (match (plusEquivLab X Y).symm k with | Sum.inl i => a i + b i | Sum.inr _ => 0) =
      (match (plusEquivLab X Y).symm k with | Sum.inl i => a i | Sum.inr _ => 0) +
      (match (plusEquivLab X Y).symm k with | Sum.inl i => b i | Sum.inr _ => 0)
    cases (plusEquivLab X Y).symm k <;> simp
  map_smul' c a := by
    funext k
    change (match (plusEquivLab X Y).symm k with | Sum.inl i => c * a i | Sum.inr _ => 0) =
      c * (match (plusEquivLab X Y).symm k with | Sum.inl i => a i | Sum.inr _ => 0)
    cases (plusEquivLab X Y).symm k <;> simp

def inrLin (X Y : Lab) : VecT Y →ₗ[ℝ] VecT (Lab.plus X Y) where
  toFun v k := match (plusEquivLab X Y).symm k with
    | Sum.inl _ => 0
    | Sum.inr j => v j
  map_add' a b := by
    funext k
    change (match (plusEquivLab X Y).symm k with | Sum.inl _ => 0 | Sum.inr j => a j + b j) =
      (match (plusEquivLab X Y).symm k with | Sum.inl _ => 0 | Sum.inr j => a j) +
      (match (plusEquivLab X Y).symm k with | Sum.inl _ => 0 | Sum.inr j => b j)
    cases (plusEquivLab X Y).symm k <;> simp
  map_smul' c a := by
    funext k
    change (match (plusEquivLab X Y).symm k with | Sum.inl _ => 0 | Sum.inr j => c * a j) =
      c * (match (plusEquivLab X Y).symm k with | Sum.inl _ => 0 | Sum.inr j => a j)
    cases (plusEquivLab X Y).symm k <;> simp

def fstHom (X Y : Lab) : ElT →+ ElT := mkArr (Lab.plus X Y) X (fstLin X Y)
def sndHom (X Y : Lab) : ElT →+ ElT := mkArr (Lab.plus X Y) Y (sndLin X Y)
def inlHom (X Y : Lab) : ElT →+ ElT := mkArr X (Lab.plus X Y) (inlLin X Y)
def inrHom (X Y : Lab) : ElT →+ ElT := mkArr Y (Lab.plus X Y) (inrLin X Y)

private lemma fst_inl_inr (X Y : Lab) (x y : ElT) :
    fstHom X Y (inlHom X Y x + inrHom X Y y) = prHom X x := by
  rw [map_add]
  simp only [fstHom, inlHom, inrHom, mkArr_apply, singleEl_apply_same]
  have h1 : fstLin X Y (inlLin X Y (x X).down) = (x X).down := by
    funext i; simp [fstLin, inlLin]
  have h2 : fstLin X Y (inrLin X Y (y Y).down) = 0 := by
    funext i; simp [fstLin, inrLin]
  rw [h1, h2, singleEl_zero, add_zero, prHom_eq_singleEl]

private lemma snd_inl_inr (X Y : Lab) (x y : ElT) :
    sndHom X Y (inlHom X Y x + inrHom X Y y) = prHom Y y := by
  rw [map_add]
  simp only [sndHom, inlHom, inrHom, mkArr_apply, singleEl_apply_same]
  have h1 : sndLin X Y (inlLin X Y (x X).down) = 0 := by
    funext j; simp [sndLin, inlLin]
  have h2 : sndLin X Y (inrLin X Y (y Y).down) = (y Y).down := by
    funext j; simp [sndLin, inrLin]
  rw [h1, h2, singleEl_zero, zero_add, prHom_eq_singleEl]

abbrev vectFree : Sheet where
  Ob := Lab
  El := ElT
  adm := admPred
  fiber := fiberSub
  pr := prHom
  arrows := arrowsSub
  zero := Lab.zero
  plus := Lab.plus
  fst := fstHom
  snd := sndHom
  inl := inlHom
  inr := inrHom
  adm_bot :=
    ⟨⟨∅, fun x hx Y _ => by rw [AddSubgroup.mem_bot.mp hx]; simp⟩,
     fun c x hx => by rw [AddSubgroup.mem_bot.mp hx, el_smul_zero]; exact AddSubgroup.zero_mem _,
     fun X x hx => by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact AddSubgroup.zero_mem _⟩
  adm_inf {U V} hU hV := by
    obtain ⟨s, hs⟩ := hU.1
    refine ⟨⟨s, fun x hx => hs x hx.1⟩,
      fun c x hx => ⟨hU.2.1 c x hx.1, hV.2.1 c x hx.2⟩,
      fun X x hx => ⟨hU.2.2 X x hx.1, hV.2.2 X x hx.2⟩⟩
  adm_sup {U V} hU hV := by
    obtain ⟨sU, hsU⟩ := hU.1
    obtain ⟨sV, hsV⟩ := hV.1
    refine ⟨⟨sU ∪ sV, fun x hx Y hY => ?_⟩, ?_, ?_⟩
    · rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      have h1 : Y ∉ sU := fun h => hY (Finset.mem_union_left _ h)
      have h2 : Y ∉ sV := fun h => hY (Finset.mem_union_right _ h)
      simp [hsU u hu Y h1, hsV v hv Y h2]
    · intro c x hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [el_smul_add]
      exact AddSubgroup.add_mem_sup (hU.2.1 c u hu) (hV.2.1 c v hv)
    · intro X x hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact AddSubgroup.add_mem_sup (hU.2.2 X u hu) (hV.2.2 X v hv)
  adm_fiber X :=
    ⟨⟨{X}, fun x hx Y hY => hx Y (by simpa using hY)⟩,
     fun c x hx Y hY => by rw [DFinsupp.smul_apply, hx Y hY, smul_zero],
     fun Z x hx Y hY => by
       by_cases hZX : Z = X
       · subst hZX; exact prHom_mem Z x Y hY
       · rw [prHom_ne hZX hx]; simp⟩
  pr_mem := prHom_mem
  pr_self := prHom_self
  pr_ne := prHom_ne
  adm_closed hU := hU.2.2
  adm_finite hU := by
    obtain ⟨s, hs⟩ := hU.1
    refine ⟨s, fun x hx => ?_⟩
    ext Y i
    have hsum := map_sum (DFinsupp.evalAddMonoidHom Y) (fun Z => prHom Z x) s
    change ((∑ Z ∈ s, prHom Z x) Y).down i = (x Y).down i
    rw [show (∑ Z ∈ s, prHom Z x) Y = ∑ Z ∈ s, (prHom Z x) Y from hsum]
    by_cases hY : Y ∈ s
    · rw [Finset.sum_eq_single Y]
      · simp [prHom_eq_singleEl, singleEl_apply_same]
      · intro Z _ hZY
        rw [prHom_eq_singleEl, singleEl_apply_ne (Ne.symm hZY)]
      · intro h; exact (h hY).elim
    · rw [hs x hx Y hY]
      rw [Finset.sum_eq_zero]
      intro Z hZ
      rw [prHom_eq_singleEl, singleEl_apply_ne (by rintro rfl; exact hY hZ)]
  src_rule hf := hf.1
  tgt_rule hf := hf.2.1
  adm_map {X Y f U} hf hU := by
    refine ⟨⟨{Y}, fun y hy Z hZ => ?_⟩, ?_, ?_⟩
    · rcases hy with ⟨x, _, rfl⟩
      exact hf.2.1 x Z (by simpa using hZ)
    · rintro c _ ⟨x, hx, rfl⟩
      exact ⟨c • x, hU.2.1 c x hx, hf.2.2 c x⟩
    · rintro Z _ ⟨x, hx, rfl⟩
      by_cases hZY : Z = Y
      · subst hZY
        rw [prHom_self Z (hf.2.1 x)]
        exact ⟨x, hx, rfl⟩
      · rw [prHom_ne hZY (hf.2.1 x)]
        exact AddSubgroup.zero_mem _
  adm_comap {X Y f V} hf hV := by
    refine ⟨⟨{X}, fun x hx Z hZ => hx.1 Z (by simpa using hZ)⟩, ?_, ?_⟩
    · intro c x hx
      refine ⟨fun Z hZ => by rw [DFinsupp.smul_apply, hx.1 Z hZ, smul_zero], ?_⟩
      change f (c • x) ∈ V
      rw [hf.2.2 c x]
      exact hV.2.1 c (f x) hx.2
    · intro Z x hx
      by_cases hZX : Z = X
      · subst hZX; rwa [prHom_self Z hx.1]
      · rw [prHom_ne hZX hx.1]; exact AddSubgroup.zero_mem _
  id_rule X :=
    ⟨fun x => by rw [prHom_eq_singleEl, prHom_eq_singleEl, singleEl_apply_same],
     prHom_mem X, prHom_smul X⟩
  comp_rule {X Y Z f g} hf hg :=
    ⟨fun x => by change g (f (prHom X x)) = g (f x); rw [hf.1 x],
     fun x => hg.2.1 (f x),
     fun c x => by change g (f (c • x)) = c • g (f x); rw [hf.2.2 c x, hg.2.2 c (f x)]⟩
  fiber_zero := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [AddSubgroup.mem_bot]
    ext Y i
    by_cases h : Y = Lab.zero
    · subst h; exact i.elim
    · rw [hx Y h]; rfl
  fst_rule X Y := mkArr_mem (Lab.plus X Y) X (fstLin X Y)
  snd_rule X Y := mkArr_mem (Lab.plus X Y) Y (sndLin X Y)
  inl_rule X Y := mkArr_mem X (Lab.plus X Y) (inlLin X Y)
  inr_rule X Y := mkArr_mem Y (Lab.plus X Y) (inrLin X Y)
  fst_pair := fst_inl_inr
  snd_pair := snd_inl_inr
  pair_fst_snd X Y z := by
    simp only [inlHom, inrHom, fstHom, sndHom, mkArr_apply, singleEl_apply_same, ← singleEl_add, prHom_eq_singleEl]
    congr 1
    funext k
    change (inlLin X Y (fstLin X Y (z (Lab.plus X Y)).down) k +
      inrLin X Y (sndLin X Y (z (Lab.plus X Y)).down) k) = (z (Lab.plus X Y)).down k
    obtain ⟨s, rfl⟩ := (plusEquivLab X Y).surjective k
    cases s <;> simp [inlLin, inrLin, fstLin, sndLin]
  graph_rule X Y f hsrc htgt hadm := by
    refine ⟨hsrc, htgt, fun c x => ?_⟩
    let x0 : ElT := prHom X x
    have hx0 : x0 ∈ fiberSub X := prHom_mem X x
    have hmem : inlHom X Y x0 + inrHom X Y (f x0) ∈
        (fiberSub X).map (inlHom X Y + (inrHom X Y).comp f) :=
      ⟨x0, hx0, rfl⟩
    rcases hadm.2.1 c _ hmem with ⟨x', hx', heq⟩
    have hsm : c • (inlHom X Y x0 + inrHom X Y (f x0)) =
        inlHom X Y (c • x0) + inrHom X Y (c • f x0) := by
      unfold inlHom inrHom; rw [el_smul_add, mkArr_smul, mkArr_smul]
    rw [hsm, AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at heq
    have hfst := congrArg (fstHom X Y) heq
    have hsnd := congrArg (sndHom X Y) heq
    rw [fst_inl_inr, fst_inl_inr, prHom_self X hx', prHom_smul, prHom_self X hx0] at hfst
    rw [snd_inl_inr, snd_inl_inr, prHom_self Y (htgt x'), prHom_smul, prHom_self Y (htgt x0)] at hsnd
    rw [hfst] at hsnd
    have hcx : f (c • x) = f (c • x0) := by rw [← hsrc (c • x), prHom_smul]
    rw [hcx, hsnd, hsrc x]

/-! ### Subspace and LinearMap bridge -/

def toSubspace (X : vectFree.Ob) (U : vectFree.Cut) : Submodule ℝ (VecT X) :=
  { carrier := {v | singleEl X v ∈ U.sg}
  , add_mem' := fun {a b} ha hb => by
      change singleEl X (a + b) ∈ U.sg
      rw [singleEl_add]
      exact U.sg.add_mem ha hb
  , zero_mem' := by
      change singleEl X 0 ∈ U.sg
      rw [singleEl_zero]
      exact U.sg.zero_mem
  , smul_mem' := fun c {v} hv => by
      change singleEl X (c • v) ∈ U.sg
      rw [singleEl_smul]
      exact U.adm.2.1 c _ hv }

def ofSubspace (X : vectFree.Ob) (W : Submodule ℝ (VecT X)) : vectFree.Cut where
  sg :=
    { carrier := {x : ElT | x ∈ fiberSub X ∧ (x X).down ∈ W}
    , add_mem' := fun {a b} ha hb => ⟨(fiberSub X).add_mem ha.1 hb.1, W.add_mem ha.2 hb.2⟩
    , zero_mem' := ⟨(fiberSub X).zero_mem, W.zero_mem⟩
    , neg_mem' := fun {a} ha => ⟨(fiberSub X).neg_mem ha.1, W.neg_mem ha.2⟩ }
  adm :=
    ⟨⟨{X}, fun x hx Y hY => hx.1 Y (by simpa using hY)⟩,
     fun c x hx =>
       ⟨fun Y hY => by rw [DFinsupp.smul_apply, hx.1 Y hY, smul_zero], W.smul_mem c hx.2⟩,
     fun Z x hx => by
       by_cases hZX : Z = X
       · subst hZX; rwa [prHom_self Z hx.1]
       · rw [prHom_ne hZX hx.1]; exact ⟨(fiberSub X).zero_mem, W.zero_mem⟩⟩

lemma ofSubspace_le_full (X : vectFree.Ob) (W : Submodule ℝ (VecT X)) :
    ofSubspace X W ≤ X.full := fun _ hx => hx.1

lemma toSubspace_ofSubspace (X : vectFree.Ob) (W : Submodule ℝ (VecT X)) :
    toSubspace X (ofSubspace X W) = W := by
  ext v
  change (singleEl X v ∈ fiberSub X ∧ ((singleEl X v) X).down ∈ W) ↔ v ∈ W
  rw [singleEl_apply_same]
  exact ⟨fun h => h.2, fun h => ⟨singleEl_mem_fiberSub X v, h⟩⟩

lemma ofSubspace_toSubspace_inf (X : vectFree.Ob) (U : vectFree.Cut) :
    ofSubspace X (toSubspace X U) = U ⊓ X.full := by
  apply Cut.sg_injective
  ext x
  change (x ∈ fiberSub X ∧ singleEl X (x X).down ∈ U.sg) ↔ x ∈ U.sg ∧ x ∈ fiberSub X
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨?_, hx1⟩
    rwa [← eq_singleEl_of_mem_fiberSub hx1] at hx2
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx2, ?_⟩
    rwa [← eq_singleEl_of_mem_fiberSub hx2]

lemma ofSubspace_toSubspace {X : vectFree.Ob} {U : vectFree.Cut} (hU : U ≤ X.full) :
    ofSubspace X (toSubspace X U) = U := by
  rw [ofSubspace_toSubspace_inf, inf_eq_left.mpr hU]

lemma ofSubspace_top (X : vectFree.Ob) : ofSubspace X ⊤ = X.full := by
  apply Cut.sg_injective; ext x; change (x ∈ fiberSub X ∧ True) ↔ x ∈ fiberSub X; simp

lemma ofSubspace_bot (X : vectFree.Ob) : ofSubspace X ⊥ = ⊥ := by
  apply Cut.sg_injective; ext x
  change (x ∈ fiberSub X ∧ (x X).down = 0) ↔ x = 0
  constructor
  · rintro ⟨h1, h2⟩; rw [eq_singleEl_of_mem_fiberSub h1, h2, singleEl_zero]
  · rintro rfl; exact ⟨(fiberSub X).zero_mem, rfl⟩

lemma cut_le_iff_toSubspace {U V : vectFree.Cut} :
    U ≤ V ↔ ∀ X : vectFree.Ob, toSubspace X U ≤ toSubspace X V := by
  constructor
  · intro h X v hv; exact h hv
  · intro h x hx
    obtain ⟨s, hs⟩ := vectFree.adm_finite U.adm
    rw [← hs x hx]
    refine AddSubgroup.sum_mem V.sg fun X _ => ?_
    have hX : prHom X x ∈ U.sg := U.adm.2.2 X x hx
    rw [prHom_eq_singleEl] at hX ⊢
    exact h X hX

lemma cut_eq_iff_toSubspace {U V : vectFree.Cut} :
    U = V ↔ ∀ X : vectFree.Ob, toSubspace X U = toSubspace X V := by
  constructor
  · rintro rfl _; rfl
  · intro h
    exact le_antisymm (cut_le_iff_toSubspace.mpr fun X => (h X).le)
      (cut_le_iff_toSubspace.mpr fun X => (h X).ge)

lemma toSubspace_bot (X : vectFree.Ob) : toSubspace X ⊥ = ⊥ := by
  ext v
  change singleEl X v = 0 ↔ v = 0
  constructor
  · intro h; exact singleEl_injective X (h.trans (singleEl_zero X).symm)
  · rintro rfl; exact singleEl_zero X

lemma toSubspace_full_self (X : vectFree.Ob) : toSubspace X X.full = ⊤ := by
  ext v; exact ⟨fun _ => trivial, fun _ => singleEl_mem_fiberSub X v⟩

lemma toSubspace_full_ne {X Y : vectFree.Ob} (h : X ≠ Y) : toSubspace X Y.full = ⊥ := by
  ext v
  change singleEl X v ∈ fiberSub Y ↔ v = 0
  constructor
  · intro hv
    have h0 := hv X h
    rw [singleEl_apply_same] at h0
    exact congrArg ULift.down h0
  · rintro rfl; rw [singleEl_zero]; exact (fiberSub Y).zero_mem

lemma toSubspace_inf (X : vectFree.Ob) (U V : vectFree.Cut) :
    toSubspace X (U ⊓ V) = toSubspace X U ⊓ toSubspace X V := rfl

lemma toSubspace_sup (X : vectFree.Ob) (U V : vectFree.Cut) :
    toSubspace X (U ⊔ V) = toSubspace X U ⊔ toSubspace X V := by
  apply le_antisymm
  · intro v hv
    rcases AddSubgroup.mem_sup.mp hv with ⟨u, hu, w, hw, heq⟩
    have hpr := congrArg (prHom X) heq
    rw [map_add, prHom_eq_singleEl, prHom_eq_singleEl, prHom_eq_singleEl,
        singleEl_apply_same, ← singleEl_add] at hpr
    have hv_eq : v = (u X).down + (w X).down := singleEl_injective X hpr.symm
    rw [hv_eq]
    refine Submodule.add_mem_sup ?_ ?_
    · change singleEl X (u X).down ∈ U.sg
      rw [← prHom_eq_singleEl]; exact U.adm.2.2 X u hu
    · change singleEl X (w X).down ∈ V.sg
      rw [← prHom_eq_singleEl]; exact V.adm.2.2 X w hw
  · exact sup_le (fun _ hv => AddSubgroup.mem_sup_left hv) (fun _ hv => AddSubgroup.mem_sup_right hv)

def toLin (f : vectFree.Arr) : VecT f.src →ₗ[ℝ] VecT f.tgt where
  toFun v := (f.run (singleEl f.src v) f.tgt).down
  map_add' u v := by
    change (f.run (singleEl f.src (u + v)) f.tgt).down = _
    rw [singleEl_add, map_add]; rfl
  map_smul' c v := by
    change (f.run (singleEl f.src (c • v)) f.tgt).down = _
    rw [singleEl_smul, f.good.2.2 c]; rfl

def ofLin (X Y : vectFree.Ob) (L : VecT X →ₗ[ℝ] VecT Y) : vectFree.Arr :=
  ⟨X, Y, mkArr X Y L, mkArr_mem X Y L⟩

lemma ofLin_run_apply (X Y : Lab) (L : VecT X →ₗ[ℝ] VecT Y) (x : ElT) (k : Key.Basis Y.key) :
    ((ofLin X Y L).run x Y).down k = L (x X).down k := by
  change ((singleEl Y (L (x X).down)) Y).down k = L (x X).down k
  rw [singleEl_apply_same]

lemma arr_run_eq_mkArr (f : vectFree.Arr) : f.run = mkArr f.src f.tgt (toLin f) := by
  refine AddMonoidHom.ext fun x => ?_
  change f.run x = singleEl f.tgt (f.run (singleEl f.src (x f.src).down) f.tgt).down
  rw [← prHom_eq_singleEl f.src x, f.good.1 x]
  exact eq_singleEl_of_mem_fiberSub (f.good.2.1 x)

lemma toLin_ofLin (X Y : vectFree.Ob) (L : VecT X →ₗ[ℝ] VecT Y) :
    toLin (ofLin X Y L) = L := by
  refine LinearMap.ext fun v => funext fun i => ?_
  let v' : VecT X := v
  let i' : Key.Basis Y.key := i
  change ((ofLin X Y L).run (singleEl X v') Y).down i' = L v' i'
  rw [ofLin_run_apply, singleEl_apply_same]

lemma arr_run_singleEl (f : vectFree.Arr) (v : VecT f.src) :
    f.run (singleEl f.src v) = singleEl f.tgt (toLin f v) := by
  rw [arr_run_eq_mkArr, mkArr_singleEl]

lemma toLin_id (X : vectFree.Ob) : toLin X.id = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => ?_
  let v' : VecT X := v
  let i' : Key.Basis X.key := i
  change ((prHom X (singleEl X v')) X).down i' = v' i'
  rw [prHom_eq_singleEl, singleEl_apply_same, singleEl_apply_same]

lemma toSubspace_map (f : vectFree.Arr) {U : vectFree.Cut} (hU : U ≤ f.src.full) :
    toSubspace f.tgt (f.map U) = (toSubspace f.src U).map (toLin f) := by
  ext w
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxf : x ∈ fiberSub f.src := hU hx
    have hx_eq := eq_singleEl_of_mem_fiberSub hxf
    rw [hx_eq, arr_run_singleEl] at heq
    refine ⟨(x f.src).down, ?_, singleEl_injective f.tgt heq⟩
    change singleEl f.src (x f.src).down ∈ U.sg
    rwa [← hx_eq]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨singleEl f.src v, hv, arr_run_singleEl f v⟩

lemma toSubspace_comap (f : vectFree.Arr) (V : vectFree.Cut) :
    toSubspace f.src (f.comap V) = (toSubspace f.tgt V).comap (toLin f) := by
  ext v
  change (singleEl f.src v ∈ fiberSub f.src ∧ f.run (singleEl f.src v) ∈ V.sg) ↔
    singleEl f.tgt (toLin f v) ∈ V.sg
  rw [arr_run_singleEl]
  exact ⟨fun h => h.2, fun h => ⟨singleEl_mem_fiberSub _ _, h⟩⟩

lemma toSubspace_ker (f : vectFree.Arr) :
    toSubspace f.src f.ker = LinearMap.ker (toLin f) := by
  unfold Arr.ker
  rw [toSubspace_comap, toSubspace_bot]
  rfl

lemma toSubspace_im (f : vectFree.Arr) :
    toSubspace f.tgt f.im = LinearMap.range (toLin f) := by
  unfold Arr.im
  rw [toSubspace_map f le_rfl, toSubspace_full_self, Submodule.map_top]

lemma mono_iff_injective (f : vectFree.Arr) : f.Mono ↔ Function.Injective (toLin f) := by
  unfold Arr.Mono
  rw [← LinearMap.ker_eq_bot, ← toSubspace_ker]
  constructor
  · intro h; rw [h, toSubspace_bot]
  · intro h
    apply le_antisymm _ bot_le
    rw [cut_le_iff_toSubspace]
    intro X
    by_cases hX : X = f.src
    · subst hX; rw [h, toSubspace_bot]
    · have hle : f.ker ≤ f.src.full := fun _ hx => hx.1
      calc toSubspace X f.ker ≤ toSubspace X f.src.full := fun _ hv => hle hv
        _ = ⊥ := toSubspace_full_ne hX
        _ = toSubspace X ⊥ := (toSubspace_bot X).symm

lemma epi_iff_surjective (f : vectFree.Arr) : f.Epi ↔ Function.Surjective (toLin f) := by
  unfold Arr.Epi
  rw [← LinearMap.range_eq_top, ← toSubspace_im]
  constructor
  · intro h; rw [h, toSubspace_full_self]
  · intro h
    apply le_antisymm (fun _ hy => by rcases hy with ⟨x, _, rfl⟩; exact f.good.2.1 x)
    rw [cut_le_iff_toSubspace]
    intro X
    by_cases hX : X = f.tgt
    · subst hX; rw [h, toSubspace_full_self]
    · rw [toSubspace_full_ne hX]; exact bot_le

private lemma arr_ext_val {f g : vectFree.Arr} (hsrc : f.src = g.src) (htgt : f.tgt = g.tgt)
    (hval : ∀ (x : ElT) (k : Key.Basis f.tgt.key),
      (f.run x f.tgt).down k =
        (g.run x g.tgt).down (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) htgt) k)) :
    f = g := by
  cases f with | mk fs ft fr fg =>
  cases g with | mk gs gt gr gg =>
  dsimp at hsrc htgt hval
  subst hsrc; subst htgt
  congr 1
  refine AddMonoidHom.ext fun x => ?_
  ext Y k
  by_cases hY : Y = ft
  · subst hY; exact hval x k
  · rw [fg.2.1 x Y hY, gg.2.1 x Y hY]

/-! ### Ab & StrictZero instances -/

private def inclEquiv (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊤) :
    VecT (Lab.sub X W) ≃ₗ[ℝ] W :=
  let eqK : Key.ofNat (Module.finrank ℝ W) = (Lab.sub X W).key := by
    rw [Lab.key_sub, Key.sub, if_neg hW]
  (LinearEquiv.funCongrLeft ℝ ℝ ((Key.ofNatEquiv (Module.finrank ℝ W)).symm.trans
    (Equiv.cast (congrArg Key.Basis eqK)))).trans (Module.finBasis ℝ W).equivFun.symm

private def inclLin (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊤) :
    VecT (Lab.sub X W) →ₗ[ℝ] VecT X :=
  W.subtype.comp (inclEquiv X W hW).toLinearMap

private lemma inclLin_injective (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊤) :
    Function.Injective (inclLin X W hW) :=
  Subtype.val_injective.comp (inclEquiv X W hW).injective

private lemma inclLin_range (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊤) :
    LinearMap.range (inclLin X W hW) = W := by
  ext v
  simp only [inclLin, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, rfl⟩; exact (inclEquiv X W hW w).2
  · intro hv; exact ⟨(inclEquiv X W hW).symm ⟨v, hv⟩, by simp⟩

private def regIncl (X : vectFree.Ob) (U : vectFree.Cut) : vectFree.Arr :=
  if hW : toSubspace X U = ⊤ then X.id
  else ofLin (Lab.sub X (toSubspace X U)) X (inclLin X (toSubspace X U) hW)

instance instRegVectFree : vectFree.Reg where
  incl X U _ := regIncl X U
  incl_tgt X U _ := by unfold regIncl; split_ifs <;> rfl
  incl_mono X U _ := by
    unfold regIncl
    split_ifs with hW
    · rw [mono_iff_injective, toLin_id]; exact Function.injective_id
    · rw [mono_iff_injective, toLin_ofLin]; exact inclLin_injective X _ hW
  incl_im X U h := by
    unfold regIncl
    split_ifs with hW
    · rw [← ofSubspace_toSubspace h, hW, ofSubspace_top]
      apply le_antisymm (fun _ hy => by rcases hy with ⟨x, _, rfl⟩; exact prHom_mem X x)
      intro x hx
      exact ⟨x, hx, prHom_self X hx⟩
    · have hle_im : (ofLin (Lab.sub X (toSubspace X U)) X (inclLin X (toSubspace X U) hW)).im ≤ X.full :=
        fun _ hy => by rcases hy with ⟨x, _, rfl⟩; exact singleEl_mem_fiberSub X _
      refine (ofSubspace_toSubspace hle_im).symm.trans ((congrArg (ofSubspace X) ?_).trans (ofSubspace_toSubspace h))
      exact (toSubspace_im (ofLin (Lab.sub X (toSubspace X U)) X (inclLin X (toSubspace X U) hW))).trans
        (by rw [toLin_ofLin]; exact inclLin_range X (toSubspace X U) hW)

lemma ob_sub_eq (X : vectFree.Ob) (U : vectFree.Cut) :
    Ob.sub X U = Lab.sub X (toSubspace X U) := by
  change (regIncl X (U ⊓ X.full)).src = Lab.sub X (toSubspace X U)
  have hsub : toSubspace X (U ⊓ X.full) = toSubspace X U := by
    rw [toSubspace_inf, toSubspace_full_self, inf_top_eq]
  unfold regIncl
  split_ifs with hW
  · rw [hsub] at hW
    rw [hW, Lab.sub_top]; rfl
  · exact congrArg (Lab.sub X) hsub

private def projEquiv (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊥) :
    (VecT X ⧸ W) ≃ₗ[ℝ] VecT (Lab.quot X W) :=
  let eqK : Key.ofNat (Module.finrank ℝ (VecT X ⧸ W)) = (Lab.quot X W).key := by
    rw [Lab.key_quot, Key.quot, if_neg hW]
  (Module.finBasis ℝ (VecT X ⧸ W)).equivFun.trans
    (LinearEquiv.funCongrLeft ℝ ℝ ((Equiv.cast (congrArg Key.Basis eqK.symm)).trans
      (Key.ofNatEquiv (Module.finrank ℝ (VecT X ⧸ W)))))

private def projLin (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊥) :
    VecT X →ₗ[ℝ] VecT (Lab.quot X W) :=
  (projEquiv X W hW).toLinearMap.comp W.mkQ

private lemma projLin_surjective (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊥) :
    Function.Surjective (projLin X W hW) :=
  (projEquiv X W hW).surjective.comp (Submodule.mkQ_surjective W)

private lemma projLin_ker (X : Lab) (W : Submodule ℝ (VecT X)) (hW : W ≠ ⊥) :
    LinearMap.ker (projLin X W hW) = W := by
  ext v
  simp only [projLin, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_eq_zero_iff _ (projEquiv X W hW).injective, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

private def cokerProj (X : vectFree.Ob) (U : vectFree.Cut) : vectFree.Arr :=
  if hW : toSubspace X U = ⊥ then X.id
  else ofLin X (Lab.quot X (toSubspace X U)) (projLin X (toSubspace X U) hW)

instance instCokerVectFree : vectFree.Coker where
  proj X U _ := cokerProj X U
  proj_src X U _ := by unfold cokerProj; split_ifs <;> rfl
  proj_epi X U _ := by
    unfold cokerProj
    split_ifs with hW
    · rw [epi_iff_surjective, toLin_id]; exact Function.surjective_id
    · rw [epi_iff_surjective, toLin_ofLin]; exact projLin_surjective X _ hW
  proj_ker X U h := by
    unfold cokerProj
    split_ifs with hW
    · rw [← ofSubspace_toSubspace h, hW, ofSubspace_bot]
      apply le_antisymm _ bot_le
      intro x hx
      change x ∈ (⊥ : AddSubgroup ElT)
      rw [AddSubgroup.mem_bot]
      have hx1 : x ∈ fiberSub X := hx.1
      have hx2 : prHom X x = 0 := AddSubgroup.mem_bot.mp hx.2
      rwa [prHom_self X hx1] at hx2
    · have hle_ker : (ofLin X (Lab.quot X (toSubspace X U)) (projLin X (toSubspace X U) hW)).ker ≤ X.full :=
        fun _ hx => hx.1
      refine (ofSubspace_toSubspace hle_ker).symm.trans ((congrArg (ofSubspace X) ?_).trans (ofSubspace_toSubspace h))
      exact (toSubspace_ker (ofLin X (Lab.quot X (toSubspace X U)) (projLin X (toSubspace X U) hW))).trans
        (by rw [toLin_ofLin]; exact projLin_ker X (toSubspace X U) hW)

lemma ob_quot_eq (X : vectFree.Ob) (U : vectFree.Cut) :
    Ob.quot X U = Lab.quot X (toSubspace X U) := by
  change (cokerProj X (U ⊓ X.full)).tgt = Lab.quot X (toSubspace X U)
  have hsub : toSubspace X (U ⊓ X.full) = toSubspace X U := by
    rw [toSubspace_inf, toSubspace_full_self, inf_top_eq]
  unfold cokerProj
  split_ifs with hW
  · rw [hsub] at hW
    rw [hW, Lab.quot_bot]; rfl
  · exact congrArg (Lab.quot X) hsub

instance : vectFree.Ab := {}

instance : vectFree.StrictZero where
  eq_zero X h := by
    have hbot : (⊤ : Submodule ℝ (VecT X)) = ⊥ := by
      rw [← toSubspace_full_self X, h, toSubspace_bot]
    have hdim : Key.dim X.key = 0 := by
      unfold Key.dim
      have hfin : Module.finrank ℝ (VecT X) = 0 := by
        rw [← finrank_top, hbot, finrank_bot]
      simpa [Module.finrank_pi] using hfin
    exact Lab.eq_zero_of_key_none ((Key.dim_eq_zero_iff X.key).mp hdim)
  incl_full X := by
    unfold Ob.incl Reg.incl
    have htop : toSubspace X (X.full ⊓ X.full) = ⊤ := by
      rw [inf_idem, toSubspace_full_self]
    exact dif_pos htop
  proj_bot X := by
    unfold Ob.proj Coker.proj
    have hbot : toSubspace X (⊥ ⊓ X.full) = ⊥ := by
      rw [bot_inf_eq, toSubspace_bot]
    exact dif_pos hbot

/-! ### Tensor & Tag instances -/

def kronEquivLab (X Y : Lab) :
    Key.Basis X.key × Key.Basis Y.key ≃ Key.Basis (X * Y).key :=
  (Key.kronEquiv X.key Y.key).trans (Equiv.cast (congrArg Key.Basis (Lab.key_mul X Y).symm))

def kronVec {X Y : Lab} (u : VecT X) (v : VecT Y) : VecT (X * Y) :=
  fun k => u ((kronEquivLab X Y).symm k).1 * v ((kronEquivLab X Y).symm k).2

lemma kronVec_add_left {X Y : Lab} (u1 u2 : VecT X) (v : VecT Y) :
    kronVec (u1 + u2) v = kronVec u1 v + kronVec u2 v := by
  funext k; simp [kronVec, add_mul]

lemma kronVec_add_right {X Y : Lab} (u : VecT X) (v1 v2 : VecT Y) :
    kronVec u (v1 + v2) = kronVec u v1 + kronVec u v2 := by
  funext k; simp [kronVec, mul_add]

lemma kronVec_neg_left {X Y : Lab} (u : VecT X) (v : VecT Y) :
    kronVec (-u) v = -kronVec u v := by
  funext k; simp [kronVec]

lemma kronVec_neg_right {X Y : Lab} (u : VecT X) (v : VecT Y) :
    kronVec u (-v) = -kronVec u v := by
  funext k; simp [kronVec]

lemma kronVec_zero_left {X Y : Lab} (v : VecT Y) : kronVec (0 : VecT X) v = 0 := by
  funext k; simp [kronVec]

lemma kronVec_zero_right {X Y : Lab} (u : VecT X) : kronVec u (0 : VecT Y) = 0 := by
  funext k; simp [kronVec]

lemma kronVec_smul_left {X Y : Lab} (c : ℝ) (u : VecT X) (v : VecT Y) :
    kronVec (c • u) v = c • kronVec u v := by
  funext k; simp [kronVec, mul_assoc]

lemma lin_eq_sum_single {α β : Type 0} [Fintype α] [DecidableEq α]
    (f : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (v : α → ℝ) (a : β) :
    f v a = ∑ b : α, f (Pi.single b 1) a * v b := by
  have hv : v = ∑ b : α, v b • Pi.single b (1 : ℝ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

def kronLin {X1 Y1 X2 Y2 : Lab}
    (f : VecT X1 →ₗ[ℝ] VecT Y1) (g : VecT X2 →ₗ[ℝ] VecT Y2) :
    VecT (X1 * X2) →ₗ[ℝ] VecT (Y1 * Y2) where
  toFun v k :=
    let p := (kronEquivLab Y1 Y2).symm k
    ∑ b : Key.Basis X1.key, ∑ d : Key.Basis X2.key,
      f (Pi.single b 1) p.1 * g (Pi.single d 1) p.2 * v (kronEquivLab X1 X2 (b, d))
  map_add' u v := by funext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

lemma kronLin_single {X1 Y1 X2 Y2 : Lab}
    (f : VecT X1 →ₗ[ℝ] VecT Y1) (g : VecT X2 →ₗ[ℝ] VecT Y2)
    (b : Key.Basis X1.key) (d : Key.Basis X2.key)
    (a : Key.Basis Y1.key) (c : Key.Basis Y2.key) :
    kronLin f g (Pi.single (kronEquivLab X1 X2 (b, d)) 1) (kronEquivLab Y1 Y2 (a, c)) =
      f (Pi.single b 1) a * g (Pi.single d 1) c := by
  simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'
      have hne : kronEquivLab X1 X2 (b, d') ≠ kronEquivLab X1 X2 (b, d) :=
        fun h => hd' (congrArg Prod.snd ((kronEquivLab X1 X2).injective h))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ d)).elim
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun d' _ => ?_
    have hne : kronEquivLab X1 X2 (b', d') ≠ kronEquivLab X1 X2 (b, d) :=
      fun h => hb' (congrArg Prod.fst ((kronEquivLab X1 X2).injective h))
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ b)).elim

lemma kronLin_kronVec {X1 Y1 X2 Y2 : Lab}
    (f : VecT X1 →ₗ[ℝ] VecT Y1) (g : VecT X2 →ₗ[ℝ] VecT Y2)
    (u : VecT X1) (v : VecT X2) :
    kronLin f g (kronVec u v) = kronVec (f u) (g v) := by
  funext k
  obtain ⟨⟨a, c⟩, rfl⟩ := (kronEquivLab Y1 Y2).surjective k
  simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, kronVec, Equiv.symm_apply_apply]
  rw [lin_eq_sum_single f u a, lin_eq_sum_single g v c, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

def kronArr (f g : vectFree.Arr) : vectFree.Arr :=
  ofLin (f.src * g.src) (f.tgt * g.tgt) (kronLin (toLin f) (toLin g))

lemma kronEquivLab_one_mul (X : Lab) (i : Key.Basis X.key) :
    kronEquivLab 1 X (Key.onePt, i) =
      Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (one_mul X).symm) i := by
  unfold kronEquivLab
  simp only [Equiv.trans_apply]
  have h1 := Key.kronEquiv_one_mul X.key i
  change Equiv.cast (congrArg Key.Basis (Lab.key_mul 1 X).symm) (Key.kronEquiv 1 X.key (Key.onePt, i)) = _
  rw [h1]
  have hcc : ∀ {α β γ : Type 0} (h1 : α = β) (h2 : β = γ) (x : α),
      Equiv.cast h2 (Equiv.cast h1 x) = Equiv.cast (h1.trans h2) x := by
    rintro _ _ _ rfl rfl _; rfl
  exact hcc _ _ i

lemma kronEquivLab_mul_one (X : Lab) (i : Key.Basis X.key) :
    kronEquivLab X 1 (i, Key.onePt) =
      Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (mul_one X).symm) i := by
  unfold kronEquivLab
  simp only [Equiv.trans_apply]
  have h1 := Key.kronEquiv_mul_one X.key i
  change Equiv.cast (congrArg Key.Basis (Lab.key_mul X 1).symm) (Key.kronEquiv X.key 1 (i, Key.onePt)) = _
  rw [h1]
  have hcc : ∀ {α β γ : Type 0} (h1 : α = β) (h2 : β = γ) (x : α),
      Equiv.cast h2 (Equiv.cast h1 x) = Equiv.cast (h1.trans h2) x := by
    rintro _ _ _ rfl rfl _; rfl
  exact hcc _ _ i

lemma kronEquivLab_assoc (X Y Z : Lab)
    (a : Key.Basis X.key) (b : Key.Basis Y.key) (c : Key.Basis Z.key) :
    Equiv.cast (congrArg (fun W : Lab => Key.Basis W.key) (mul_assoc X Y Z))
      (kronEquivLab (X * Y) Z (kronEquivLab X Y (a, b), c)) =
    kronEquivLab X (Y * Z) (a, kronEquivLab Y Z (b, c)) := by
  have hkey : ∀ (k1 k2 : Key) (hk : k1 = k2) (k3 : Key) (u : Key.Basis k1) (w : Key.Basis k3),
      Equiv.cast (congrArg Key.Basis (congrArg (· * k3) hk)) (Key.kronEquiv k1 k3 (u, w)) =
      Key.kronEquiv k2 k3 (Equiv.cast (congrArg Key.Basis hk) u, w) := by
    rintro _ _ rfl _ _ _; rfl
  have hkeyR : ∀ (k1 k2 k3 : Key) (hk : k2 = k3) (u : Key.Basis k1) (w : Key.Basis k2),
      Equiv.cast (congrArg Key.Basis (congrArg (k1 * ·) hk)) (Key.kronEquiv k1 k2 (u, w)) =
      Key.kronEquiv k1 k3 (u, Equiv.cast (congrArg Key.Basis hk) w) := by
    rintro _ _ _ rfl _ _; rfl
  have hcc : ∀ {α β γ : Type 0} (h1 : α = β) (h2 : β = γ) (x : α),
      Equiv.cast h2 (Equiv.cast h1 x) = Equiv.cast (h1.trans h2) x := by
    rintro _ _ _ rfl rfl _; rfl
  unfold kronEquivLab
  simp only [Equiv.trans_apply]
  rw [← hkey (X.key * Y.key) (X * Y).key (Lab.key_mul X Y).symm Z.key (Key.kronEquiv X.key Y.key (a, b)) c]
  rw [← hkeyR X.key (Y.key * Z.key) (Y * Z).key (Lab.key_mul Y Z).symm a (Key.kronEquiv Y.key Z.key (b, c))]
  rw [hcc, hcc, hcc]
  have ha := Key.kronEquiv_assoc X.key Y.key Z.key a b c
  rw [← ha, hcc]

lemma kronArr_one_mul (f : vectFree.Arr) : kronArr (Ob.id (1 : vectFree.Ob)) f = f := by
  have h1 : kronArr (Ob.id (1 : vectFree.Ob)) f =
      ofLin (1 * f.src) (1 * f.tgt) (kronLin (LinearMap.id : VecT 1 →ₗ[ℝ] VecT 1) (toLin f)) := by
    unfold kronArr
    rw [toLin_id]
    rfl
  rw [h1]
  refine arr_ext_val (one_mul f.src) (one_mul f.tgt) fun x k => ?_
  let k' : Key.Basis (1 * f.tgt).key := k
  change ((ofLin (1 * f.src) (1 * f.tgt) (kronLin LinearMap.id (toLin f))).run x (1 * f.tgt)).down k' =
    (f.run x f.tgt).down (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (one_mul f.tgt)) k')
  rw [ofLin_run_apply, arr_run_eq_mkArr f, mkArr_apply, singleEl_apply_same]
  obtain ⟨⟨u, a⟩, hk'⟩ := (kronEquivLab (1 : Lab) f.tgt).surjective k'
  rw [← hk']
  have hu : u = Key.onePt := Key.basis_one_eq u
  subst hu
  simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq]
  erw [Equiv.symm_apply_apply]
  dsimp only
  have huniq : ∀ u' : Key.Basis (1 : Lab).key, u' = Key.onePt := Key.basis_one_eq
  letI : Unique (Key.Basis (1 : Lab).key) := ⟨⟨Key.onePt⟩, huniq⟩
  rw [Fintype.sum_unique]
  change ∑ x_2 : Key.Basis f.src.key,
      Pi.single (M := fun _ => ℝ) Key.onePt 1 Key.onePt * (toLin f) (Pi.single x_2 1) a *
        (x ((1 : Lab) * f.src)).down ((kronEquivLab (1 : Lab) f.src) (Key.onePt, x_2)) = _
  simp only [Pi.single_eq_same, one_mul]
  rw [kronEquivLab_one_mul f.tgt a]
  have hcc : Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (one_mul f.tgt))
      (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (one_mul f.tgt).symm) a) = a := by
    simp
  rw [hcc, lin_eq_sum_single (toLin f)]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [kronEquivLab_one_mul f.src d]
  exact (el_val_cast x (one_mul f.src).symm d).symm

lemma kronArr_mul_one (f : vectFree.Arr) : kronArr f (Ob.id (1 : vectFree.Ob)) = f := by
  have h1 : kronArr f (Ob.id (1 : vectFree.Ob)) =
      ofLin (f.src * 1) (f.tgt * 1) (kronLin (toLin f) (LinearMap.id : VecT 1 →ₗ[ℝ] VecT 1)) := by
    unfold kronArr
    rw [toLin_id]
    rfl
  rw [h1]
  refine arr_ext_val (mul_one f.src) (mul_one f.tgt) fun x k => ?_
  let k' : Key.Basis (f.tgt * 1).key := k
  change ((ofLin (f.src * 1) (f.tgt * 1) (kronLin (toLin f) LinearMap.id)).run x (f.tgt * 1)).down k' =
    (f.run x f.tgt).down (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (mul_one f.tgt)) k')
  rw [ofLin_run_apply, arr_run_eq_mkArr f, mkArr_apply, singleEl_apply_same]
  obtain ⟨⟨a, u⟩, hk'⟩ := (kronEquivLab f.tgt (1 : Lab)).surjective k'
  rw [← hk']
  have hu : u = Key.onePt := Key.basis_one_eq u
  subst hu
  simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq]
  erw [Equiv.symm_apply_apply]
  dsimp only
  rw [kronEquivLab_mul_one f.tgt a]
  have hcc : Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (mul_one f.tgt))
      (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (mul_one f.tgt).symm) a) = a := by
    simp
  rw [hcc, lin_eq_sum_single (toLin f)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have huniq : ∀ u' : Key.Basis (1 : Lab).key, u' = Key.onePt := Key.basis_one_eq
  letI : Unique (Key.Basis (1 : Lab).key) := ⟨⟨Key.onePt⟩, huniq⟩
  rw [Fintype.sum_unique]
  change (toLin f) (Pi.single b 1) a * Pi.single (M := fun _ => ℝ) Key.onePt 1 Key.onePt *
      (x (f.src * (1 : Lab))).down ((kronEquivLab f.src (1 : Lab)) (b, Key.onePt)) = _
  simp only [Pi.single_eq_same, mul_one]
  congr 1
  rw [kronEquivLab_mul_one f.src b]
  exact (el_val_cast x (mul_one f.src).symm b).symm

lemma kronArr_assoc (f g h : vectFree.Arr) :
    kronArr (kronArr f g) h = kronArr f (kronArr g h) := by
  have hl : kronArr (kronArr f g) h =
      ofLin ((f.src * g.src) * h.src) ((f.tgt * g.tgt) * h.tgt)
        (kronLin (kronLin (toLin f) (toLin g)) (toLin h)) := by
    unfold kronArr
    rw [toLin_ofLin]
    rfl
  have hr : kronArr f (kronArr g h) =
      ofLin (f.src * (g.src * h.src)) (f.tgt * (g.tgt * h.tgt))
        (kronLin (toLin f) (kronLin (toLin g) (toLin h))) := by
    unfold kronArr
    rw [toLin_ofLin]
    rfl
  rw [hl, hr]
  refine arr_ext_val (mul_assoc f.src g.src h.src) (mul_assoc f.tgt g.tgt h.tgt) fun x k => ?_
  let k' : Key.Basis ((f.tgt * g.tgt) * h.tgt).key := k
  change ((ofLin ((f.src * g.src) * h.src) ((f.tgt * g.tgt) * h.tgt)
      (kronLin (kronLin (toLin f) (toLin g)) (toLin h))).run x ((f.tgt * g.tgt) * h.tgt)).down k' =
    ((ofLin (f.src * (g.src * h.src)) (f.tgt * (g.tgt * h.tgt))
      (kronLin (toLin f) (kronLin (toLin g) (toLin h)))).run x (f.tgt * (g.tgt * h.tgt))).down
      (Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (mul_assoc f.tgt g.tgt h.tgt)) k')
  rw [ofLin_run_apply, ofLin_run_apply]
  obtain ⟨⟨ab, e⟩, hk'⟩ := (kronEquivLab (f.tgt * g.tgt) h.tgt).surjective k'
  obtain ⟨⟨a, c⟩, rfl⟩ := (kronEquivLab f.tgt g.tgt).surjective ab
  rw [← hk']
  rw [kronEquivLab_assoc f.tgt g.tgt h.tgt a c e]
  have hstepL : (kronLin (kronLin (toLin f) (toLin g)) (toLin h))
      (x ((f.src * g.src) * h.src)).down
      (kronEquivLab (f.tgt * g.tgt) h.tgt (kronEquivLab f.tgt g.tgt (a, c), e)) =
      ∑ bd : Key.Basis (f.src * g.src).key, ∑ r : Key.Basis h.src.key,
        kronLin (toLin f) (toLin g) (Pi.single bd 1) (kronEquivLab f.tgt g.tgt (a, c)) *
          toLin h (Pi.single r 1) e *
          (x ((f.src * g.src) * h.src)).down (kronEquivLab (f.src * g.src) h.src (bd, r)) := by
    change ∑ bd : Key.Basis (f.src * g.src).key, ∑ r : Key.Basis h.src.key,
        kronLin (toLin f) (toLin g) (Pi.single bd 1)
            ((kronEquivLab (f.tgt * g.tgt) h.tgt).symm
              (kronEquivLab (f.tgt * g.tgt) h.tgt (kronEquivLab f.tgt g.tgt (a, c), e))).1 *
          toLin h (Pi.single r 1)
            ((kronEquivLab (f.tgt * g.tgt) h.tgt).symm
              (kronEquivLab (f.tgt * g.tgt) h.tgt (kronEquivLab f.tgt g.tgt (a, c), e))).2 *
          (x ((f.src * g.src) * h.src)).down (kronEquivLab (f.src * g.src) h.src (bd, r)) = _
    rw [Equiv.symm_apply_apply]
  have hstepR : (kronLin (toLin f) (kronLin (toLin g) (toLin h)))
      (x (f.src * (g.src * h.src))).down
      (kronEquivLab f.tgt (g.tgt * h.tgt) (a, kronEquivLab g.tgt h.tgt (c, e))) =
      ∑ b : Key.Basis f.src.key, ∑ dr : Key.Basis (g.src * h.src).key,
        toLin f (Pi.single b 1) a *
          kronLin (toLin g) (toLin h) (Pi.single dr 1) (kronEquivLab g.tgt h.tgt (c, e)) *
          (x (f.src * (g.src * h.src))).down (kronEquivLab f.src (g.src * h.src) (b, dr)) := by
    change ∑ b : Key.Basis f.src.key, ∑ dr : Key.Basis (g.src * h.src).key,
        toLin f (Pi.single b 1)
            ((kronEquivLab f.tgt (g.tgt * h.tgt)).symm
              (kronEquivLab f.tgt (g.tgt * h.tgt) (a, kronEquivLab g.tgt h.tgt (c, e)))).1 *
          kronLin (toLin g) (toLin h) (Pi.single dr 1)
            ((kronEquivLab f.tgt (g.tgt * h.tgt)).symm
              (kronEquivLab f.tgt (g.tgt * h.tgt) (a, kronEquivLab g.tgt h.tgt (c, e)))).2 *
          (x (f.src * (g.src * h.src))).down (kronEquivLab f.src (g.src * h.src) (b, dr)) = _
    rw [Equiv.symm_apply_apply]
  rw [hstepL, hstepR]
  have hL : (∑ bd : Key.Basis (f.src * g.src).key, ∑ r : Key.Basis h.src.key,
      kronLin (toLin f) (toLin g) (Pi.single bd 1) (kronEquivLab f.tgt g.tgt (a, c)) *
        toLin h (Pi.single r 1) e *
        (x ((f.src * g.src) * h.src)).down (kronEquivLab (f.src * g.src) h.src (bd, r))) =
      ∑ b : Key.Basis f.src.key, ∑ d : Key.Basis g.src.key, ∑ r : Key.Basis h.src.key,
        (toLin f (Pi.single b 1) a * toLin g (Pi.single d 1) c) * toLin h (Pi.single r 1) e *
          (x ((f.src * g.src) * h.src)).down
            (kronEquivLab (f.src * g.src) h.src (kronEquivLab f.src g.src (b, d), r)) := by
    rw [← Equiv.sum_comp (kronEquivLab f.src g.src), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun r _ => ?_
    rw [kronLin_single]
  have hR : (∑ b : Key.Basis f.src.key, ∑ dr : Key.Basis (g.src * h.src).key,
      toLin f (Pi.single b 1) a *
        kronLin (toLin g) (toLin h) (Pi.single dr 1) (kronEquivLab g.tgt h.tgt (c, e)) *
        (x (f.src * (g.src * h.src))).down (kronEquivLab f.src (g.src * h.src) (b, dr))) =
      ∑ b : Key.Basis f.src.key, ∑ d : Key.Basis g.src.key, ∑ r : Key.Basis h.src.key,
        toLin f (Pi.single b 1) a * (toLin g (Pi.single d 1) c * toLin h (Pi.single r 1) e) *
          (x (f.src * (g.src * h.src))).down
            (kronEquivLab f.src (g.src * h.src) (b, kronEquivLab g.src h.src (d, r))) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (kronEquivLab g.src h.src), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => ?_
    rw [kronLin_single]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [← kronEquivLab_assoc f.src g.src h.src b d r,
      ← el_val_cast x (mul_assoc f.src g.src h.src)]
  ring

instance instMonoidArr : Monoid vectFree.Arr where
  one := Ob.id (1 : vectFree.Ob)
  mul := kronArr
  one_mul := kronArr_one_mul
  mul_one := kronArr_mul_one
  mul_assoc := kronArr_assoc

def braidEquivLab (X Y : Lab) : Key.Basis (X * Y).key ≃ Key.Basis (Y * X).key :=
  (kronEquivLab X Y).symm.trans ((Equiv.prodComm _ _).trans (kronEquivLab Y X))

@[simp] lemma braidEquivLab_kron (X Y : Lab) (a : Key.Basis X.key) (b : Key.Basis Y.key) :
    braidEquivLab X Y (kronEquivLab X Y (a, b)) = kronEquivLab Y X (b, a) := by
  simp [braidEquivLab]

def braidLin (X Y : Lab) : VecT (X * Y) →ₗ[ℝ] VecT (Y * X) where
  toFun v k := v (braidEquivLab Y X k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma braidLin_kronVec {X Y : Lab} (u : VecT X) (v : VecT Y) :
    braidLin X Y (kronVec u v) = kronVec v u := by
  funext k
  obtain ⟨⟨b, a⟩, rfl⟩ := (kronEquivLab Y X).surjective k
  simp [braidLin, kronVec, mul_comm]

def braidArr (X Y : Lab) : vectFree.Arr :=
  ofLin (X * Y) (Y * X) (braidLin X Y)

instance : vectFree.Tensor where
  obMonoid := inferInstanceAs (Monoid Lab)
  arrMonoid := instMonoidArr
  braid := braidArr
  src_mul _ _ := rfl
  tgt_mul _ _ := rfl
  id_one := rfl
  id_mul X Y := by
    have hr : (X.id : vectFree.Arr) * Y.id =
        ofLin (X * Y) (X * Y) (kronLin (LinearMap.id : VecT X →ₗ[ℝ] VecT X) (LinearMap.id : VecT Y →ₗ[ℝ] VecT Y)) := by
      change kronArr X.id Y.id = _
      unfold kronArr
      rw [toLin_id, toLin_id]
      rfl
    rw [hr]
    refine arr_ext_val rfl rfl fun x k => ?_
    let k' : Key.Basis (X * Y).key := k
    change (prHom (X * Y) x (X * Y)).down k' =
      ((ofLin (X * Y) (X * Y) (kronLin LinearMap.id LinearMap.id)).run x (X * Y)).down k'
    rw [prHom_eq_singleEl, singleEl_apply_same, ofLin_run_apply]
    obtain ⟨⟨a, c⟩, hk'⟩ := (kronEquivLab X Y).surjective k'
    rw [← hk']
    simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, LinearMap.id_coe, id_eq]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hd; simp [Pi.single_eq_of_ne (Ne.symm hd)]
      · intro h; exact (h (Finset.mem_univ c)).elim
    · intro b _ hb
      refine Finset.sum_eq_zero fun d _ => by simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · intro h; exact (h (Finset.mem_univ a)).elim
  comp_mul_comp {f g h k} hfg hhk := by
    cases f with | mk fs ft fr fg =>
    cases g with | mk gs gt gr gg =>
    cases h with | mk hs ht hr hg =>
    cases k with | mk ks kt kr kg =>
    dsimp at hfg hhk
    subst hfg; subst hhk
    let F : VecT gt →ₗ[ℝ] VecT ft := toLin ⟨gt, ft, fr, fg⟩
    let G : VecT gs →ₗ[ℝ] VecT gt := toLin ⟨gs, gt, gr, gg⟩
    let H : VecT kt →ₗ[ℝ] VecT ht := toLin ⟨kt, ht, hr, hg⟩
    let K : VecT ks →ₗ[ℝ] VecT kt := toLin ⟨ks, kt, kr, kg⟩
    have h1 : toLin (Arr.comp ⟨gt, ft, fr, fg⟩ ⟨gs, gt, gr, gg⟩) = F.comp G := by
      refine LinearMap.ext fun v => funext fun i => ?_
      let v' : VecT gs := v
      let i' : Key.Basis ft.key := i
      change (fr (gr (singleEl gs v')) ft).down i' = F (G v') i'
      rw [arr_run_singleEl ⟨gs, gt, gr, gg⟩ v', arr_run_singleEl ⟨gt, ft, fr, fg⟩ (G v'), singleEl_apply_same]
    have h2 : toLin (Arr.comp ⟨kt, ht, hr, hg⟩ ⟨ks, kt, kr, kg⟩) = H.comp K := by
      refine LinearMap.ext fun v => funext fun i => ?_
      let v' : VecT ks := v
      let i' : Key.Basis ht.key := i
      change (hr (kr (singleEl ks v')) ht).down i' = H (K v') i'
      rw [arr_run_singleEl ⟨ks, kt, kr, kg⟩ v', arr_run_singleEl ⟨kt, ht, hr, hg⟩ (K v'), singleEl_apply_same]
    have hlhs : (Arr.comp ⟨gt, ft, fr, fg⟩ ⟨gs, gt, gr, gg⟩) * (Arr.comp ⟨kt, ht, hr, hg⟩ ⟨ks, kt, kr, kg⟩) =
        ofLin (gs * ks) (ft * ht) (kronLin (F.comp G) (H.comp K)) := by
      change kronArr _ _ = _
      unfold kronArr
      rw [h1, h2]
      rfl
    rw [hlhs]
    refine arr_ext_val rfl rfl fun x q => ?_
    let q' : Key.Basis (ft * ht).key := q
    change ((ofLin (gs * ks) (ft * ht) (kronLin (F.comp G) (H.comp K))).run x (ft * ht)).down q' =
      ((ofLin (gt * kt) (ft * ht) (kronLin F H)).run
        ((ofLin (gs * ks) (gt * kt) (kronLin G K)).run x) (ft * ht)).down q'
    rw [ofLin_run_apply, ofLin_run_apply]
    have hmid_val : ((ofLin (gs * ks) (gt * kt) (kronLin G K)).run x (gt * kt)).down =
        kronLin G K (x (gs * ks)).down := by
      funext p; exact ofLin_run_apply _ _ _ _ p
    rw [hmid_val]
    obtain ⟨⟨a, c⟩, hq'⟩ := (kronEquivLab ft ht).surjective q'
    rw [← hq']
    simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, LinearMap.comp_apply]
    have hL : (∑ b : Key.Basis gs.key, ∑ d : Key.Basis ks.key,
        F (G (Pi.single b 1)) a * H (K (Pi.single d 1)) c *
          (x (gs * ks)).down (kronEquivLab gs ks (b, d))) =
        ∑ bd : Key.Basis gs.key × Key.Basis ks.key, ∑ pr : Key.Basis gt.key × Key.Basis kt.key,
          F (Pi.single pr.1 1) a * H (Pi.single pr.2 1) c *
            G (Pi.single bd.1 1) pr.1 * K (Pi.single bd.2 1) pr.2 *
            (x (gs * ks)).down (kronEquivLab gs ks bd) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      rw [lin_eq_sum_single F (G (Pi.single b 1)) a, lin_eq_sum_single H (K (Pi.single d 1)) c,
          Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hR : (∑ p : Key.Basis gt.key, ∑ r : Key.Basis kt.key,
        F (Pi.single p 1) a * H (Pi.single r 1) c *
          ∑ b : Key.Basis gs.key, ∑ d : Key.Basis ks.key,
            G (Pi.single b 1) p * K (Pi.single d 1) r *
              (x (gs * ks)).down (kronEquivLab gs ks (b, d))) =
        ∑ pr : Key.Basis gt.key × Key.Basis kt.key, ∑ bd : Key.Basis gs.key × Key.Basis ks.key,
          F (Pi.single pr.1 1) a * H (Pi.single pr.2 1) c *
            G (Pi.single bd.1 1) pr.1 * K (Pi.single bd.2 1) pr.2 *
            (x (gs * ks)).down (kronEquivLab gs ks bd) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hL, hR, Finset.sum_comm]
  addMul {f g} hpar h := by
    cases f with | mk fs ft fr fg =>
    cases g with | mk gs gt gr gg =>
    obtain ⟨hsrc, htgt⟩ := hpar
    dsimp at hsrc htgt
    subst hsrc; subst htgt
    let F : VecT fs →ₗ[ℝ] VecT ft := toLin ⟨fs, ft, fr, fg⟩
    let G : VecT fs →ₗ[ℝ] VecT ft := toLin ⟨fs, ft, gr, gg⟩
    have hadd_lin : toLin ((⟨fs, ft, fr, fg⟩ : vectFree.Arr) + ⟨fs, ft, gr, gg⟩) = F + G := by
      refine LinearMap.ext fun v => funext fun i => ?_
      let v' : VecT fs := v
      let i' : Key.Basis ft.key := i
      change ((fr (singleEl fs v') + prHom ft (gr (prHom fs (singleEl fs v')))) ft).down i' = (F + G) v' i'
      rw [prHom_eq_singleEl fs (singleEl fs v'), singleEl_apply_same, prHom_self ft (gg.2.1 _)]
      rfl
    have hlhs : ((⟨fs, ft, fr, fg⟩ : vectFree.Arr) + ⟨fs, ft, gr, gg⟩) * h =
        ofLin (fs * h.src) (ft * h.tgt) (kronLin (F + G) (toLin h)) := by
      change kronArr _ _ = _
      unfold kronArr
      rw [hadd_lin]
      rfl
    rw [hlhs]
    refine arr_ext_val rfl rfl fun x q => ?_
    let q' : Key.Basis (ft * h.tgt).key := q
    change ((ofLin (fs * h.src) (ft * h.tgt) (kronLin (F + G) (toLin h))).run x (ft * h.tgt)).down q' =
      (((singleEl (ft * h.tgt) (kronLin F (toLin h) (x (fs * h.src)).down)) +
        prHom (ft * h.tgt) (singleEl (ft * h.tgt) (kronLin G (toLin h)
          ((prHom (fs * h.src) x) (fs * h.src)).down))) (ft * h.tgt)).down q'
    rw [ofLin_run_apply, prHom_self _ (singleEl_mem_fiberSub _ _), prHom_eq_singleEl,
        singleEl_apply_same, ← singleEl_add, singleEl_apply_same]
    simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  braid_on _ _ := ⟨rfl, rfl⟩
  braid_braid X Y := by
    refine arr_ext_val rfl rfl fun x k => ?_
    change (singleEl (Y * X) (braidLin X Y
      ((singleEl (X * Y) (braidLin Y X (x (Y * X)).down)) (X * Y)).down) (Y * X)).down k =
      ((prHom (Y * X) x) (Y * X)).down k
    rw [singleEl_apply_same, singleEl_apply_same, prHom_eq_singleEl, singleEl_apply_same]
    obtain ⟨⟨b, a⟩, rfl⟩ := (kronEquivLab Y X).surjective k
    simp [braidLin]
  braid_nat f g := by
    refine arr_ext_val rfl rfl fun x k => ?_
    change (singleEl (g.tgt * f.tgt) (braidLin f.tgt g.tgt
      ((singleEl (f.tgt * g.tgt) (kronLin (toLin f) (toLin g) (x (f.src * g.src)).down))
        (f.tgt * g.tgt)).down) (g.tgt * f.tgt)).down k =
      (singleEl (g.tgt * f.tgt) (kronLin (toLin g) (toLin f)
      ((singleEl (g.src * f.src) (braidLin f.src g.src (x (f.src * g.src)).down))
        (g.src * f.src)).down) (g.tgt * f.tgt)).down k
    rw [singleEl_apply_same, singleEl_apply_same, singleEl_apply_same, singleEl_apply_same]
    obtain ⟨⟨c, a⟩, rfl⟩ := (kronEquivLab g.tgt f.tgt).surjective k
    simp only [braidLin, kronLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
      braidEquivLab_kron]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
  braid_mul X Y Z := by
    have h1 : (braidArr X Z : vectFree.Arr) * Y.id =
        ofLin ((X * Z) * Y) ((Z * X) * Y) (kronLin (braidLin X Z) (LinearMap.id : VecT Y →ₗ[ℝ] VecT Y)) := by
      change kronArr (braidArr X Z) Y.id = _
      unfold kronArr braidArr
      rw [toLin_ofLin, toLin_id]
      rfl
    have h2 : (X.id : vectFree.Arr) * braidArr Y Z =
        ofLin (X * (Y * Z)) (X * (Z * Y)) (kronLin (LinearMap.id : VecT X →ₗ[ℝ] VecT X) (braidLin Y Z)) := by
      change kronArr X.id (braidArr Y Z) = _
      unfold kronArr braidArr
      rw [toLin_id, toLin_ofLin]
      rfl
    rw [h1, h2]
    refine arr_ext_val (mul_assoc X Y Z) (mul_assoc Z X Y).symm fun x k => ?_
    let k' : Key.Basis (Z * (X * Y)).key := k
    change ((ofLin ((X * Y) * Z) (Z * (X * Y)) (braidLin (X * Y) Z)).run x (Z * (X * Y))).down k' =
      ((ofLin ((X * Z) * Y) ((Z * X) * Y) (kronLin (braidLin X Z) LinearMap.id)).run
        ((ofLin (X * (Y * Z)) (X * (Z * Y)) (kronLin LinearMap.id (braidLin Y Z))).run x)
        ((Z * X) * Y)).down (Equiv.cast (congrArg (fun W : Lab => Key.Basis W.key) (mul_assoc Z X Y).symm) k')
    rw [ofLin_run_apply, ofLin_run_apply]
    obtain ⟨⟨c, ab⟩, hk'⟩ := (kronEquivLab Z (X * Y)).surjective k'
    obtain ⟨⟨a, b⟩, rfl⟩ := (kronEquivLab X Y).surjective ab
    rw [← hk']
    have hcast_k : Equiv.cast (congrArg (fun W : Lab => Key.Basis W.key) (mul_assoc Z X Y).symm)
        (kronEquivLab Z (X * Y) (c, kronEquivLab X Y (a, b))) =
        kronEquivLab (Z * X) Y (kronEquivLab Z X (c, a), b) := by
      rw [← kronEquivLab_assoc Z X Y c a b]; simp
    rw [hcast_k]
    simp only [braidLin, kronLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
      braidEquivLab_kron, LinearMap.id_coe, id_eq]
    rw [Finset.sum_eq_single (kronEquivLab X Z (a, c))]
    · rw [Finset.sum_eq_single b]
      · simp only [braidEquivLab_kron, Pi.single_eq_same, mul_one, one_mul]
        have hmid := el_val_cast (singleEl (X * (Z * Y))
            (kronLin LinearMap.id (braidLin Y Z) (x (X * (Y * Z))).down))
          (mul_assoc X Z Y).symm
          (kronEquivLab X (Z * Y) (a, kronEquivLab Z Y (c, b)))
        rw [← kronEquivLab_assoc X Z Y a c b] at hmid
        simp only [Equiv.cast_trans, Equiv.cast_refl, Equiv.refl_apply] at hmid
        -- Wait: simplify using eq_of_cast directly
        have hmid' : (singleEl (X * (Z * Y))
            (kronLin LinearMap.id (braidLin Y Z) (x (X * (Y * Z))).down) ((X * Z) * Y)).down
            (kronEquivLab (X * Z) Y (kronEquivLab X Z (a, c), b)) =
            (singleEl (X * (Z * Y))
            (kronLin LinearMap.id (braidLin Y Z) (x (X * (Y * Z))).down) (X * (Z * Y))).down
            (kronEquivLab X (Z * Y) (a, kronEquivLab Z Y (c, b))) := by
          rw [← kronEquivLab_assoc X Z Y a c b]
          exact el_val_cast _ (mul_assoc X Z Y) _
        change _ = (singleEl (X * (Z * Y))
            (kronLin LinearMap.id (braidLin Y Z) (x (X * (Y * Z))).down) ((X * Z) * Y)).down
            (kronEquivLab (X * Z) Y (kronEquivLab X Z (a, c), b))
        rw [hmid', singleEl_apply_same]
        simp only [kronLin, braidLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
          braidEquivLab_kron, LinearMap.id_coe, id_eq]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single (kronEquivLab Y Z (b, c))]
          · simp only [braidEquivLab_kron, Pi.single_eq_same, one_mul]
            rw [← kronEquivLab_assoc X Y Z a b c]
            exact el_val_cast x (mul_assoc X Y Z) _
          · intro p _ hp
            have hne : kronEquivLab Y Z (b, c) ≠ p := hp.symm
            simp [Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun p _ => by simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro d _ hd; simp [Pi.single_eq_of_ne (Ne.symm hd)]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro p _ hp
      refine Finset.sum_eq_zero fun d _ => ?_
      have hne : kronEquivLab X Z (a, c) ≠ p := hp.symm
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

def enterEquivLab (X : Lab) (r : ℝ) : Key.Basis X.key ≃ Key.Basis (Lab.tag X r).key :=
  (Key.enterEquiv X.key r).trans (Equiv.cast (congrArg Key.Basis (Lab.key_tag X r).symm))

def enterLin (X : Lab) (r : ℝ) : VecT X →ₗ[ℝ] VecT (Lab.tag X r) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (enterEquivLab X r).symm).toLinearMap

instance : vectFree.Tag where
  tagged X r := Lab.tag X r
  enter X r := ofLin X (Lab.tag X r) (enterLin X r)
  enter_on _ _ := ⟨rfl, rfl⟩
  enter_iso X r := by
    constructor
    · rw [mono_iff_injective, toLin_ofLin]
      exact (LinearEquiv.funCongrLeft ℝ ℝ (enterEquivLab X r).symm).injective
    · rw [epi_iff_surjective, toLin_ofLin]
      exact (LinearEquiv.funCongrLeft ℝ ℝ (enterEquivLab X r).symm).surjective
  apart X Y {r s} h := by
    change braidArr (Lab.tag X r) (Lab.tag Y s) = Ob.id (Lab.tag X r * Lab.tag Y s)
    refine arr_ext_val rfl (Lab.commute_tag Y X h.symm) fun x k => ?_
    let k' : Key.Basis (Lab.tag Y s * Lab.tag X r).key := k
    change ((ofLin (Lab.tag X r * Lab.tag Y s) (Lab.tag Y s * Lab.tag X r)
      (braidLin (Lab.tag X r) (Lab.tag Y s))).run x (Lab.tag Y s * Lab.tag X r)).down k' =
      ((prHom (Lab.tag X r * Lab.tag Y s) x) (Lab.tag X r * Lab.tag Y s)).down
        (Equiv.cast (congrArg (fun W : Lab => Key.Basis W.key) (Lab.commute_tag Y X h.symm)) k')
    rw [ofLin_run_apply, prHom_eq_singleEl, singleEl_apply_same]
    change (x (Lab.tag X r * Lab.tag Y s)).down (braidEquivLab (Lab.tag Y s) (Lab.tag X r) k') = _
    congr 1
    have hkey1 : (Lab.tag Y s * Lab.tag X r).key = Key.tag Y.key s * Key.tag X.key r := by simp
    have hkey2 : (Lab.tag X r * Lab.tag Y s).key = Key.tag X.key r * Key.tag Y.key s := by simp
    have hcc : ∀ {α β γ : Type 0} (h1 : α = β) (h2 : β = γ) (z : α),
        Equiv.cast h2 (Equiv.cast h1 z) = Equiv.cast (h1.trans h2) z := by
      rintro _ _ _ rfl rfl _; rfl
    obtain ⟨⟨b, a⟩, hk'⟩ := (kronEquivLab (Lab.tag Y s) (Lab.tag X r)).surjective k'
    rw [← hk', braidEquivLab_kron]
    let a' : Key.Basis (Key.tag X.key r) := Equiv.cast (congrArg Key.Basis (Lab.key_tag X r)) a
    let b' : Key.Basis (Key.tag Y.key s) := Equiv.cast (congrArg Key.Basis (Lab.key_tag Y s)) b
    have hba := Key.braidEquiv_tag_apart Y.key X.key h.symm (Key.kronEquiv (Key.tag Y.key s) (Key.tag X.key r) (b', a'))
    rw [Key.braidEquiv_kron] at hba
    have hL : kronEquivLab (Lab.tag X r) (Lab.tag Y s) (a, b) =
        Equiv.cast (congrArg Key.Basis hkey2.symm) (Key.kronEquiv (Key.tag X.key r) (Key.tag Y.key s) (a', b')) := by
      have aux : ∀ (k1 k2 k1' k2' : Key) (e1 : k1 = k1') (e2 : k2 = k2')
          (u : Key.Basis k1) (v : Key.Basis k2),
          Equiv.cast (congrArg Key.Basis (congrArg₂ (· * ·) e1 e2)) (Key.kronEquiv k1 k2 (u, v)) =
          Key.kronEquiv k1' k2' (Equiv.cast (congrArg Key.Basis e1) u, Equiv.cast (congrArg Key.Basis e2) v) := by
        rintro _ _ _ _ rfl rfl _ _; rfl
      unfold kronEquivLab
      simp only [Equiv.trans_apply]
      rw [← aux _ _ _ _ (Lab.key_tag X r) (Lab.key_tag Y s) a b, hcc]
    have hR : kronEquivLab (Lab.tag Y s) (Lab.tag X r) (b, a) =
        Equiv.cast (congrArg Key.Basis hkey1.symm) (Key.kronEquiv (Key.tag Y.key s) (Key.tag X.key r) (b', a')) := by
      have aux : ∀ (k1 k2 k1' k2' : Key) (e1 : k1 = k1') (e2 : k2 = k2')
          (u : Key.Basis k1) (v : Key.Basis k2),
          Equiv.cast (congrArg Key.Basis (congrArg₂ (· * ·) e1 e2)) (Key.kronEquiv k1 k2 (u, v)) =
          Key.kronEquiv k1' k2' (Equiv.cast (congrArg Key.Basis e1) u, Equiv.cast (congrArg Key.Basis e2) v) := by
        rintro _ _ _ _ rfl rfl _ _; rfl
      unfold kronEquivLab
      simp only [Equiv.trans_apply]
      rw [← aux _ _ _ _ (Lab.key_tag Y s) (Lab.key_tag X r) b a, hcc]
    rw [hL, hR, hba, hcc, hcc]

/-! ### Biexact & RightExact instances -/

lemma kronLin_id_apply {X Y Z : Lab} (f : VecT X →ₗ[ℝ] VecT Y)
    (v : VecT (X * Z)) (a : Key.Basis Y.key) (j : Key.Basis Z.key) :
    kronLin f LinearMap.id v (kronEquivLab Y Z (a, j)) =
      f (fun b => v (kronEquivLab X Z (b, j))) a := by
  simp only [kronLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    LinearMap.id_coe, id_eq]
  rw [lin_eq_sum_single f (fun b => v (kronEquivLab X Z (b, j))) a]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro d _ hd; simp [Pi.single_eq_of_ne (Ne.symm hd)]
  · intro h; exact (h (Finset.mem_univ j)).elim

instance : vectFree.Biexact where
  flat X f g hex := by
    obtain ⟨hmid, heq⟩ := hex
    cases f with | mk fs ft fr fg =>
    cases g with | mk gs gt gr gg =>
    dsimp at hmid heq ⊢
    cases hmid
    refine ⟨rfl, ?_⟩
    have hsub : LinearMap.range (toLin ⟨fs, ft, fr, fg⟩) = LinearMap.ker (toLin ⟨ft, gt, gr, gg⟩) := by
      rw [← toSubspace_im, ← toSubspace_ker, heq]
    have hle1 : ((⟨fs, ft, fr, fg⟩ : vectFree.Arr) * X.id).im ≤ (ft * X).full :=
      fun _ hy => by rcases hy with ⟨x, _, rfl⟩; exact singleEl_mem_fiberSub _ _
    have hle2 : ((⟨ft, gt, gr, gg⟩ : vectFree.Arr) * X.id).ker ≤ (ft * X).full :=
      fun _ hx => hx.1
    rw [← ofSubspace_toSubspace hle1, ← ofSubspace_toSubspace hle2]
    congr 1
    have hm1 : (⟨fs, ft, fr, fg⟩ : vectFree.Arr) * X.id =
        ofLin (fs * X) (ft * X) (kronLin (toLin ⟨fs, ft, fr, fg⟩) (LinearMap.id : VecT X →ₗ[ℝ] VecT X)) := by
      change kronArr _ _ = _; unfold kronArr; rw [toLin_id]; rfl
    have hm2 : (⟨ft, gt, gr, gg⟩ : vectFree.Arr) * X.id =
        ofLin (ft * X) (gt * X) (kronLin (toLin ⟨ft, gt, gr, gg⟩) (LinearMap.id : VecT X →ₗ[ℝ] VecT X)) := by
      change kronArr _ _ = _; unfold kronArr; rw [toLin_id]; rfl
    rw [hm1, hm2]
    let f1 := ofLin (fs * X) (ft * X) (kronLin (toLin ⟨fs, ft, fr, fg⟩) (LinearMap.id : VecT X →ₗ[ℝ] VecT X))
    let f2 := ofLin (ft * X) (gt * X) (kronLin (toLin ⟨ft, gt, gr, gg⟩) (LinearMap.id : VecT X →ₗ[ℝ] VecT X))
    change toSubspace f1.tgt f1.im = toSubspace f2.src f2.ker
    rw [toSubspace_im, toSubspace_ker]
    dsimp only [f1, f2]
    rw [toLin_ofLin, toLin_ofLin]
    ext v
    change (∃ u, kronLin (toLin ⟨fs, ft, fr, fg⟩) LinearMap.id u = v) ↔
      kronLin (toLin ⟨ft, gt, gr, gg⟩) LinearMap.id v = 0
    constructor
    · rintro ⟨u, rfl⟩
      funext q
      obtain ⟨⟨c, j⟩, rfl⟩ := (kronEquivLab gt X).surjective q
      rw [kronLin_id_apply]
      have hslice : (fun b => kronLin (toLin ⟨fs, ft, fr, fg⟩) LinearMap.id u (kronEquivLab ft X (b, j))) =
          toLin ⟨fs, ft, fr, fg⟩ (fun i => u (kronEquivLab fs X (i, j))) := by
        funext b; exact kronLin_id_apply _ u b j
      rw [hslice]
      have hmem : toLin ⟨fs, ft, fr, fg⟩ (fun i => u (kronEquivLab fs X (i, j))) ∈
          LinearMap.ker (toLin ⟨ft, gt, gr, gg⟩) := by
        rw [← hsub]; exact ⟨_, rfl⟩
      exact congrFun hmem c
    · intro hv
      have hex_j : ∀ j : Key.Basis X.key, ∃ u : VecT fs,
          toLin ⟨fs, ft, fr, fg⟩ u = fun b => v (kronEquivLab ft X (b, j)) := by
        intro j
        have hker : (fun b => v (kronEquivLab ft X (b, j))) ∈ LinearMap.ker (toLin ⟨ft, gt, gr, gg⟩) := by
          funext c
          have h0 := congrFun hv (kronEquivLab gt X (c, j))
          exact (kronLin_id_apply (toLin ⟨ft, gt, gr, gg⟩) v c j).symm.trans h0
        rw [← hsub] at hker
        exact hker
      choose U hU using hex_j
      refine ⟨fun p => U ((kronEquivLab fs X).symm p).2 ((kronEquivLab fs X).symm p).1, ?_⟩
      funext q
      obtain ⟨⟨b, j⟩, rfl⟩ := (kronEquivLab ft X).surjective q
      rw [kronLin_id_apply]
      have harg : (fun i => U ((kronEquivLab fs X).symm (kronEquivLab fs X (i, j))).2
          ((kronEquivLab fs X).symm (kronEquivLab fs X (i, j))).1) = U j := by
        funext i; simp
      rw [harg, hU j]

instance : vectFree.RightExact where
  epi X f hf := by
    rw [epi_iff_surjective] at hf ⊢
    have hm : f * X.id = ofLin (f.src * X) (f.tgt * X)
        (kronLin (toLin f) (LinearMap.id : VecT X →ₗ[ℝ] VecT X)) := by
      change kronArr f X.id = _; unfold kronArr; rw [toLin_id]; rfl
    rw [hm, toLin_ofLin]
    intro (v : VecT (f.tgt * X))
    have hex_j : ∀ j : Key.Basis X.key, ∃ u : VecT f.src,
        toLin f u = fun b => v (kronEquivLab f.tgt X (b, j)) :=
      fun j => hf (fun b => v (kronEquivLab f.tgt X (b, j)))
    choose U hU using hex_j
    refine ⟨fun p => U ((kronEquivLab f.src X).symm p).2 ((kronEquivLab f.src X).symm p).1, ?_⟩
    funext q
    obtain ⟨⟨b, j⟩, rfl⟩ := (kronEquivLab f.tgt X).surjective q
    have hkl := kronLin_id_apply (toLin f)
      (fun p => U ((kronEquivLab f.src X).symm p).2 ((kronEquivLab f.src X).symm p).1) b j
    refine hkl.trans ?_
    have harg : (fun i => U ((kronEquivLab f.src X).symm (kronEquivLab f.src X (i, j))).2
        ((kronEquivLab f.src X).symm (kronEquivLab f.src X (i, j))).1) = U j := by
      funext i; simp
    exact (congrArg (toLin f) harg ▸ congrFun (hU j) b)
  exact X _ _ hex _ := Sheet.Biexact.flat X hex

/-! ### Rectangle instance -/

def mulGen (U V : vectFree.Cut) : Set ElT :=
  {x : ElT | ∃ (X Y : Lab) (u : VecT X) (v : VecT Y),
    singleEl X u ∈ U.sg ∧ singleEl Y v ∈ V.sg ∧ x = singleEl (X * Y) (kronVec u v)}

def mulCut (U V : vectFree.Cut) : vectFree.Cut where
  sg := AddSubgroup.closure (mulGen U V)
  adm := by
    obtain ⟨sU, hsU⟩ := U.adm.1
    obtain ⟨sV, hsV⟩ := V.adm.1
    refine ⟨⟨sU.image₂ (· * ·) sV, fun x hx => ?_⟩, ?_, ?_⟩
    · refine AddSubgroup.closure_induction (p := fun x _ => ∀ Z ∉ sU.image₂ (· * ·) sV, x Z = 0)
        ?_ (fun _ _ => by simp) (fun a b _ _ ha hb Z hZ => by simp [ha Z hZ, hb Z hZ])
        (fun a _ ha Z hZ => by simp [ha Z hZ]) hx
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩ Z hZ
      by_cases hX : X ∈ sU
      · by_cases hY : Y ∈ sV
        · have hne : Z ≠ X * Y := fun h => hZ (h ▸ Finset.mem_image₂_of_mem hX hY)
          exact singleEl_apply_ne hne _
        · have hv0 : v = 0 := by
            have := hsV _ hv Y hY; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
          rw [hv0, kronVec_zero_right, singleEl_zero]; rfl
      · have hu0 : u = 0 := by
          have := hsU _ hu X hX; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        rw [hu0, kronVec_zero_left, singleEl_zero]; rfl
    · intro c x hx
      refine AddSubgroup.closure_induction
        (p := fun x _ => c • x ∈ AddSubgroup.closure (mulGen U V))
        ?_ (by rw [el_smul_zero]; exact AddSubgroup.zero_mem _)
        (fun a b _ _ ha hb => by rw [el_smul_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha => by rw [el_smul_neg]; exact AddSubgroup.neg_mem _ ha) hx
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
      rw [← singleEl_smul, ← kronVec_smul_left]
      exact AddSubgroup.subset_closure ⟨X, Y, c • u, v, by rw [singleEl_smul]; exact U.adm.2.1 c _ hu, hv, rfl⟩
    · intro Z x hx
      refine AddSubgroup.closure_induction
        (p := fun x _ => prHom Z x ∈ AddSubgroup.closure (mulGen U V))
        ?_ (by rw [map_zero]; exact AddSubgroup.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) hx
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
      by_cases hZ : Z = X * Y
      · subst hZ
        rw [prHom_self _ (singleEl_mem_fiberSub _ _)]
        exact AddSubgroup.subset_closure ⟨X, Y, u, v, hu, hv, rfl⟩
      · rw [prHom_ne hZ (singleEl_mem_fiberSub _ _)]
        exact AddSubgroup.zero_mem _

private lemma mulCut_mem_of_gen {U V : vectFree.Cut} {X Y : Lab}
    {u : VecT X} {v : VecT Y}
    (hu : singleEl X u ∈ U.sg) (hv : singleEl Y v ∈ V.sg) :
    singleEl (X * Y) (kronVec u v) ∈ (mulCut U V).sg :=
  AddSubgroup.subset_closure ⟨X, Y, u, v, hu, hv, rfl⟩

private lemma mulCut_one_mul (U : vectFree.Cut) : mulCut (1 : vectFree.Ob).full U = U := by
  apply Cut.sg_injective
  apply le_antisymm
  · change (mulCut _ _).sg ≤ _
    unfold mulCut
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
    by_cases hX : X = 1
    · subst hX
      have h1 : singleEl (1 * Y) (kronVec u v) = u Key.onePt • singleEl Y v := by
        rw [← singleEl_smul]
        refine singleEl_cast (one_mul Y) _ _ fun k => ?_
        obtain ⟨⟨p, j⟩, rfl⟩ := (kronEquivLab 1 Y).surjective k
        have hp : p = Key.onePt := Key.basis_one_eq p
        subst hp
        have hcc : Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (one_mul Y))
            (kronEquivLab 1 Y (Key.onePt, j)) = j := by
          rw [kronEquivLab_one_mul Y j]; simp
        rw [hcc]
        simp only [kronVec, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1]
      exact U.adm.2.1 (u Key.onePt) _ hv
    · have hu0 : u = 0 := by
        have := hu X hX; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
      rw [hu0, kronVec_zero_left, singleEl_zero]; exact U.sg.zero_mem
  · intro x hx
    obtain ⟨s, hs⟩ := vectFree.adm_finite U.adm
    rw [← hs x hx]
    refine AddSubgroup.sum_mem _ fun Y _ => ?_
    have hY : singleEl Y (x Y).down ∈ U.sg := by
      rw [← prHom_eq_singleEl]; exact U.adm.2.2 Y x hx
    have hgen := mulCut_mem_of_gen (U := (1 : vectFree.Ob).full) (V := U) (X := 1) (Y := Y)
      (u := fun _ => 1) (v := (x Y).down) (singleEl_mem_fiberSub _ _) hY
    have heq : singleEl (1 * Y) (kronVec (fun _ : Key.Basis (1 : Lab).key => (1 : ℝ)) (x Y).down) = prHom Y x := by
      rw [prHom_eq_singleEl]
      refine singleEl_cast (one_mul Y) _ _ fun k => ?_
      obtain ⟨⟨p, j⟩, rfl⟩ := (kronEquivLab 1 Y).surjective k
      have hp : p = Key.onePt := Key.basis_one_eq p
      subst hp
      have hcc : Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (one_mul Y))
          (kronEquivLab 1 Y (Key.onePt, j)) = j := by
        rw [kronEquivLab_one_mul Y j]; simp
      rw [hcc]
      simp only [kronVec, Equiv.symm_apply_apply, one_mul]
    rwa [heq] at hgen

private lemma mulCut_mul_one (U : vectFree.Cut) : mulCut U (1 : vectFree.Ob).full = U := by
  apply Cut.sg_injective
  apply le_antisymm
  · change (mulCut _ _).sg ≤ _
    unfold mulCut
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
    by_cases hY : Y = 1
    · subst hY
      have h1 : singleEl (X * 1) (kronVec u v) = v Key.onePt • singleEl X u := by
        rw [← singleEl_smul]
        refine singleEl_cast (mul_one X) _ _ fun k => ?_
        obtain ⟨⟨i, p⟩, rfl⟩ := (kronEquivLab X 1).surjective k
        have hp : p = Key.onePt := Key.basis_one_eq p
        subst hp
        have hcc : Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (mul_one X))
            (kronEquivLab X 1 (i, Key.onePt)) = i := by
          rw [kronEquivLab_mul_one X i]; simp
        rw [hcc]
        simp only [kronVec, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [h1]
      exact U.adm.2.1 (v Key.onePt) _ hu
    · have hv0 : v = 0 := by
        have := hv Y hY; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
      rw [hv0, kronVec_zero_right, singleEl_zero]; exact U.sg.zero_mem
  · intro x hx
    obtain ⟨s, hs⟩ := vectFree.adm_finite U.adm
    rw [← hs x hx]
    refine AddSubgroup.sum_mem _ fun X _ => ?_
    have hX : singleEl X (x X).down ∈ U.sg := by
      rw [← prHom_eq_singleEl]; exact U.adm.2.2 X x hx
    have hgen := mulCut_mem_of_gen (U := U) (V := (1 : vectFree.Ob).full) (X := X) (Y := 1)
      (u := (x X).down) (v := fun _ => 1) hX (singleEl_mem_fiberSub _ _)
    have heq : singleEl (X * 1) (kronVec (x X).down (fun _ : Key.Basis (1 : Lab).key => (1 : ℝ))) = prHom X x := by
      rw [prHom_eq_singleEl]
      refine singleEl_cast (mul_one X) _ _ fun k => ?_
      obtain ⟨⟨i, p⟩, rfl⟩ := (kronEquivLab X 1).surjective k
      have hp : p = Key.onePt := Key.basis_one_eq p
      subst hp
      have hcc : Equiv.cast (congrArg (fun Z : Lab => Key.Basis Z.key) (mul_one X))
          (kronEquivLab X 1 (i, Key.onePt)) = i := by
        rw [kronEquivLab_mul_one X i]; simp
      rw [hcc]
      simp only [kronVec, Equiv.symm_apply_apply, mul_one]
    rwa [heq] at hgen

private lemma mulCut_assoc (U V W : vectFree.Cut) :
    mulCut (mulCut U V) W = mulCut U (mulCut V W) := by
  apply Cut.sg_injective
  apply le_antisymm
  · change AddSubgroup.closure (mulGen (mulCut U V) W) ≤ (mulCut U (mulCut V W)).sg
    rw [AddSubgroup.closure_le]
    rintro _ ⟨Z, Z3, z, w, hz, hw, rfl⟩
    have hstep : ∀ x ∈ (mulCut U V).sg,
        singleEl (Z * Z3) (kronVec (x Z).down w) ∈ (mulCut U (mulCut V W)).sg := by
      intro x hx
      refine AddSubgroup.closure_induction
        (p := fun x _ => singleEl (Z * Z3) (kronVec (x Z).down w) ∈ (mulCut U (mulCut V W)).sg)
        ?_ (by simp [kronVec_zero_left, singleEl_zero])
        (fun a b _ _ ha hb => by
          change singleEl (Z * Z3) (kronVec ((a Z).down + (b Z).down) w) ∈ _
          rw [kronVec_add_left, singleEl_add]
          exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha => by
          change singleEl (Z * Z3) (kronVec (-(a Z).down) w) ∈ _
          rw [kronVec_neg_left, singleEl_neg]
          exact AddSubgroup.neg_mem _ ha) hx
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
      by_cases hZ : Z = X * Y
      · subst hZ
        rw [singleEl_apply_same]
        have hmem := mulCut_mem_of_gen hu (mulCut_mem_of_gen hv hw)
        have heq : singleEl ((X * Y) * Z3) (kronVec (kronVec u v) w) =
            singleEl (X * (Y * Z3)) (kronVec u (kronVec v w)) := by
          refine singleEl_cast (mul_assoc X Y Z3) _ _ fun k => ?_
          obtain ⟨⟨ab, c⟩, rfl⟩ := (kronEquivLab (X * Y) Z3).surjective k
          obtain ⟨⟨a, b⟩, rfl⟩ := (kronEquivLab X Y).surjective ab
          rw [kronEquivLab_assoc X Y Z3 a b c]
          simp [kronVec, mul_assoc]
        rwa [heq]
      · rw [singleEl_apply_ne hZ]
        change singleEl (Z * Z3) (kronVec 0 w) ∈ _
        rw [kronVec_zero_left, singleEl_zero]
        exact AddSubgroup.zero_mem _
    simpa [singleEl_apply_same] using hstep (singleEl Z z) hz
  · change AddSubgroup.closure (mulGen U (mulCut V W)) ≤ (mulCut (mulCut U V) W).sg
    rw [AddSubgroup.closure_le]
    rintro _ ⟨Z1, Z, u, z, hu, hz, rfl⟩
    have hstep : ∀ x ∈ (mulCut V W).sg,
        singleEl (Z1 * Z) (kronVec u (x Z).down) ∈ (mulCut (mulCut U V) W).sg := by
      intro x hx
      refine AddSubgroup.closure_induction
        (p := fun x _ => singleEl (Z1 * Z) (kronVec u (x Z).down) ∈ (mulCut (mulCut U V) W).sg)
        ?_ (by simp [kronVec_zero_right, singleEl_zero])
        (fun a b _ _ ha hb => by
          change singleEl (Z1 * Z) (kronVec u ((a Z).down + (b Z).down)) ∈ _
          rw [kronVec_add_right, singleEl_add]
          exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha => by
          change singleEl (Z1 * Z) (kronVec u (-(a Z).down)) ∈ _
          rw [kronVec_neg_right, singleEl_neg]
          exact AddSubgroup.neg_mem _ ha) hx
      rintro _ ⟨Y, Z3, v, w, hv, hw, rfl⟩
      by_cases hZ : Z = Y * Z3
      · subst hZ
        rw [singleEl_apply_same]
        have hmem := mulCut_mem_of_gen (mulCut_mem_of_gen hu hv) hw
        have heq : singleEl (Z1 * (Y * Z3)) (kronVec u (kronVec v w)) =
            singleEl ((Z1 * Y) * Z3) (kronVec (kronVec u v) w) := by
          refine singleEl_cast (mul_assoc Z1 Y Z3).symm _ _ fun k => ?_
          obtain ⟨⟨a, bc⟩, rfl⟩ := (kronEquivLab Z1 (Y * Z3)).surjective k
          obtain ⟨⟨b, c⟩, rfl⟩ := (kronEquivLab Y Z3).surjective bc
          have hca : Equiv.cast (congrArg (fun W : Lab => Key.Basis W.key) (mul_assoc Z1 Y Z3).symm)
              (kronEquivLab Z1 (Y * Z3) (a, kronEquivLab Y Z3 (b, c))) =
              kronEquivLab (Z1 * Y) Z3 (kronEquivLab Z1 Y (a, b), c) := by
            rw [← kronEquivLab_assoc Z1 Y Z3 a b c]; simp
          rw [hca]
          simp only [kronVec, Equiv.symm_apply_apply, mul_assoc]
        rwa [heq]
      · rw [singleEl_apply_ne hZ]
        change singleEl (Z1 * Z) (kronVec u 0) ∈ _
        rw [kronVec_zero_right, singleEl_zero]
        exact AddSubgroup.zero_mem _
    simpa [singleEl_apply_same] using hstep (singleEl Z z) hz

instance instMonoidCut : Monoid vectFree.Cut where
  one := (1 : vectFree.Ob).full
  mul := mulCut
  one_mul := mulCut_one_mul
  mul_one := mulCut_mul_one
  mul_assoc := mulCut_assoc

lemma mulCut_mono {U1 U2 V1 V2 : vectFree.Cut} (hU : U1 ≤ U2) (hV : V1 ≤ V2) :
    mulCut U1 V1 ≤ mulCut U2 V2 := by
  change (mulCut U1 V1).sg ≤ (mulCut U2 V2).sg
  unfold mulCut; rw [AddSubgroup.closure_le]
  rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
  exact mulCut_mem_of_gen (hU hu) (hV hv)

instance : vectFree.Rectangle where
  cutMonoid := instMonoidCut
  full_one := rfl
  full_mul X Y := by
    apply Cut.sg_injective
    apply le_antisymm
    · intro x hx
      rw [eq_singleEl_of_mem_fiberSub hx]
      have hv : (x (X * Y)).down = ∑ i : Key.Basis X.key, ∑ j : Key.Basis Y.key,
          (x (X * Y)).down (kronEquivLab X Y (i, j)) •
            kronVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
        funext k
        obtain ⟨⟨a, b⟩, rfl⟩ := (kronEquivLab X Y).surjective k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kronVec, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · intro h; exact (h (Finset.mem_univ a)).elim
      rw [hv]
      have hsum : ∀ (α : Type 0) (s : Finset α) (f : α → VecT (X * Y)),
          singleEl (X * Y) (∑ a ∈ s, f a) = ∑ a ∈ s, singleEl (X * Y) (f a) := by
        intro α s f
        refine Finset.induction_on s (by simp [singleEl_zero]) fun a t ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, singleEl_add, ih]
      rw [hsum]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      rw [hsum]
      refine AddSubgroup.sum_mem _ fun j _ => ?_
      rw [singleEl_smul]
      exact (mulCut X.full Y.full).adm.2.1 _ _
        (mulCut_mem_of_gen (singleEl_mem_fiberSub X _) (singleEl_mem_fiberSub Y _))
    · change (mulCut X.full Y.full).sg ≤ _
      unfold mulCut; rw [AddSubgroup.closure_le]
      rintro _ ⟨X', Y', u, v, hu, hv, rfl⟩
      by_cases hX : X' = X
      · subst hX
        by_cases hY : Y' = Y
        · subst hY; exact singleEl_mem_fiberSub _ _
        · have hv0 : v = 0 := by
            have := hv Y' hY; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
          rw [hv0, kronVec_zero_right, singleEl_zero]; exact (fiberSub _).zero_mem
      · have hu0 : u = 0 := by
          have := hu X' hX; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        rw [hu0, kronVec_zero_left, singleEl_zero]; exact (fiberSub _).zero_mem
  bot_mul U := by
    apply Cut.sg_injective
    apply le_antisymm _ bot_le
    change (mulCut ⊥ U).sg ≤ _
    unfold mulCut; rw [AddSubgroup.closure_le]
    rintro _ ⟨X, Y, u, v, hu, _, rfl⟩
    have hu0 : u = 0 := singleEl_injective X (hu.trans (singleEl_zero X).symm)
    rw [hu0, kronVec_zero_left, singleEl_zero]; exact AddSubgroup.zero_mem _
  mul_bot U := by
    apply Cut.sg_injective
    apply le_antisymm _ bot_le
    change (mulCut U ⊥).sg ≤ _
    unfold mulCut; rw [AddSubgroup.closure_le]
    rintro _ ⟨X, Y, u, v, _, hv, rfl⟩
    have hv0 : v = 0 := singleEl_injective Y (hv.trans (singleEl_zero Y).symm)
    rw [hv0, kronVec_zero_right, singleEl_zero]; exact AddSubgroup.zero_mem _
  sup_mul U V W := by
    apply le_antisymm
    · change (mulCut (U ⊔ V) W).sg ≤ (mulCut U W ⊔ mulCut V W).sg
      unfold mulCut; rw [AddSubgroup.closure_le]
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
      change u ∈ toSubspace X (U ⊔ V) at hu
      rw [toSubspace_sup] at hu
      rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [kronVec_add_left, singleEl_add]
      exact AddSubgroup.add_mem_sup (mulCut_mem_of_gen hu1 hv) (mulCut_mem_of_gen hu2 hv)
    · exact sup_le (mulCut_mono le_sup_left le_rfl) (mulCut_mono le_sup_right le_rfl)
  mul_sup U V W := by
    apply le_antisymm
    · change (mulCut U (V ⊔ W)).sg ≤ (mulCut U V ⊔ mulCut U W).sg
      unfold mulCut; rw [AddSubgroup.closure_le]
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
      change v ∈ toSubspace Y (V ⊔ W) at hv
      rw [toSubspace_sup] at hv
      rcases Submodule.mem_sup.mp hv with ⟨v1, hv1, v2, hv2, rfl⟩
      rw [kronVec_add_right, singleEl_add]
      exact AddSubgroup.add_mem_sup (mulCut_mem_of_gen hu hv1) (mulCut_mem_of_gen hu hv2)
    · exact sup_le (mulCut_mono le_rfl le_sup_left) (mulCut_mono le_rfl le_sup_right)
  map_mul {f g U V} hU hV := by
    apply Cut.sg_injective
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine AddSubgroup.closure_induction
        (p := fun x _ => (f * g).run x ∈ (mulCut (f.map U) (g.map V)).sg)
        ?_ (by rw [map_zero]; exact AddSubgroup.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) hx
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
      by_cases hX : X = f.src
      · subst hX
        by_cases hY : Y = g.src
        · subst hY
          change singleEl (f.tgt * g.tgt) (kronLin (toLin f) (toLin g) ((singleEl (f.src * g.src) (kronVec u v)) (f.src * g.src)).down) ∈ _
          rw [singleEl_apply_same, kronLin_kronVec]
          exact mulCut_mem_of_gen ⟨singleEl f.src u, hu, arr_run_singleEl f u⟩
            ⟨singleEl g.src v, hv, arr_run_singleEl g v⟩
        · have hv0 : v = 0 := by
            have := hV hv Y hY; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
          rw [hv0, kronVec_zero_right, singleEl_zero, map_zero]; exact AddSubgroup.zero_mem _
      · have hu0 : u = 0 := by
          have := hU hu X hX; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        rw [hu0, kronVec_zero_left, singleEl_zero, map_zero]; exact AddSubgroup.zero_mem _
    · change (mulCut (f.map U) (g.map V)).sg ≤ _
      unfold mulCut; rw [AddSubgroup.closure_le]
      rintro _ ⟨X, Y, u, v, hu, hv, rfl⟩
      rcases hu with ⟨x, hx, hfx⟩
      rcases hv with ⟨y, hy, hgy⟩
      by_cases hX : X = f.tgt
      · subst hX
        by_cases hY : Y = g.tgt
        · subst hY
          have hxe := eq_singleEl_of_mem_fiberSub (hU hx)
          have hye := eq_singleEl_of_mem_fiberSub (hV hy)
          rw [hxe, arr_run_singleEl] at hfx
          rw [hye, arr_run_singleEl] at hgy
          have hu_eq : toLin f (x f.src).down = u := singleEl_injective f.tgt hfx
          have hv_eq : toLin g (y g.src).down = v := singleEl_injective g.tgt hgy
          have hx' : singleEl f.src (x f.src).down ∈ U.sg := by rwa [← hxe]
          have hy' : singleEl g.src (y g.src).down ∈ V.sg := by rwa [← hye]
          refine ⟨singleEl (f.src * g.src) (kronVec (x f.src).down (y g.src).down),
            mulCut_mem_of_gen hx' hy', ?_⟩
          change singleEl (f.tgt * g.tgt) (kronLin (toLin f) (toLin g)
            ((singleEl (f.src * g.src) (kronVec (x f.src).down (y g.src).down)) (f.src * g.src)).down) = _
          rw [singleEl_apply_same, kronLin_kronVec, hu_eq, hv_eq]
        · have hv0 : v = 0 := by
            have h0 := g.good.2.1 y Y hY; rw [hgy, singleEl_apply_same] at h0; exact congrArg ULift.down h0
          rw [hv0, kronVec_zero_right, singleEl_zero]; exact AddSubgroup.zero_mem _
      · have hu0 : u = 0 := by
          have h0 := f.good.2.1 x X hX; rw [hfx, singleEl_apply_same] at h0; exact congrArg ULift.down h0
        rw [hu0, kronVec_zero_left, singleEl_zero]; exact AddSubgroup.zero_mem _
  map_swap {X Y U V} hU hV := by
    apply Cut.sg_injective
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine AddSubgroup.closure_induction
        (p := fun x _ => (braidArr X Y).run x ∈ (mulCut V U).sg)
        ?_ (by rw [map_zero]; exact AddSubgroup.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) hx
      rintro _ ⟨X', Y', u, v, hu, hv, rfl⟩
      by_cases hX : X' = X
      · cases hX
        by_cases hY : Y' = Y
        · cases hY
          change singleEl (Y * X) (braidLin X Y ((singleEl (X * Y) (kronVec u v)) (X * Y)).down) ∈ _
          rw [singleEl_apply_same, braidLin_kronVec]
          exact mulCut_mem_of_gen hv hu
        · have hv0 : v = 0 := by
            have := hV hv Y' hY; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
          rw [hv0, kronVec_zero_right, singleEl_zero, map_zero]; exact AddSubgroup.zero_mem _
      · have hu0 : u = 0 := by
          have := hU hu X' hX; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        rw [hu0, kronVec_zero_left, singleEl_zero, map_zero]; exact AddSubgroup.zero_mem _
    · change (mulCut V U).sg ≤ _
      unfold mulCut; rw [AddSubgroup.closure_le]
      rintro _ ⟨Y', X', v, u, hv, hu, rfl⟩
      by_cases hY : Y' = Y
      · cases hY
        by_cases hX : X' = X
        · cases hX
          refine ⟨singleEl (X * Y) (kronVec u v), mulCut_mem_of_gen hu hv, ?_⟩
          change singleEl (Y * X) (braidLin X Y ((singleEl (X * Y) (kronVec u v)) (X * Y)).down) = _
          rw [singleEl_apply_same, braidLin_kronVec]
        · have hu0 : u = 0 := by
            have := hU hu X' hX; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
          rw [hu0, kronVec_zero_right, singleEl_zero]; exact AddSubgroup.zero_mem _
      · have hv0 : v = 0 := by
          have := hV hv Y' hY; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        rw [hv0, kronVec_zero_left, singleEl_zero]; exact AddSubgroup.zero_mem _

/-! ### Length, Ranked, Complete, ProductLength instances -/

def cutDim (U : vectFree.Cut) : ℕ :=
  ∑' X : Lab, Module.finrank ℝ (toSubspace X U)

lemma cutDim_eq_sum {U : vectFree.Cut} {s : Finset Lab}
    (hs : ∀ x ∈ U.sg, ∀ Y ∉ s, x Y = 0) :
    cutDim U = ∑ X ∈ s, Module.finrank ℝ (toSubspace X U) := by
  unfold cutDim
  refine tsum_eq_sum fun X hX => ?_
  have hbot : toSubspace X U = ⊥ := by
    ext v
    change singleEl X v ∈ U.sg ↔ v = 0
    constructor
    · intro hv
      have h0 := hs _ hv X hX
      rw [singleEl_apply_same] at h0
      exact congrArg ULift.down h0
    · rintro rfl; rw [singleEl_zero]; exact U.sg.zero_mem
  rw [hbot, finrank_bot]

lemma cutDim_of_le_full {X : vectFree.Ob} {U : vectFree.Cut} (hU : U ≤ X.full) :
    cutDim U = Module.finrank ℝ (toSubspace X U) := by
  have hs : ∀ x ∈ U.sg, ∀ Y ∉ ({X} : Finset Lab), x Y = 0 :=
    fun x hx Y hY => hU hx Y (by simpa using hY)
  rw [cutDim_eq_sum hs, Finset.sum_singleton]

lemma cutDim_bot : cutDim ⊥ = 0 := by
  rw [cutDim_eq_sum (s := ∅) (fun x hx _ _ => by rw [AddSubgroup.mem_bot.mp hx]; rfl)]
  simp

lemma cutDim_mono {U V : vectFree.Cut} (h : U ≤ V) : cutDim U ≤ cutDim V := by
  obtain ⟨sU, hsU⟩ := U.adm.1
  obtain ⟨sV, hsV⟩ := V.adm.1
  let s := sU ∪ sV
  rw [cutDim_eq_sum (s := s) (fun x hx Y hY => hsU x hx Y fun h => hY (Finset.mem_union_left _ h)),
      cutDim_eq_sum (s := s) (fun x hx Y hY => hsV x hx Y fun h => hY (Finset.mem_union_right _ h))]
  exact Finset.sum_le_sum fun X _ => Submodule.finrank_mono (cut_le_iff_toSubspace.mp h X)

lemma cutDim_strictMono {U V : vectFree.Cut} (h : U < V) : cutDim U < cutDim V := by
  obtain ⟨sU, hsU⟩ := U.adm.1
  obtain ⟨sV, hsV⟩ := V.adm.1
  let s := sU ∪ sV
  rw [cutDim_eq_sum (s := s) (fun x hx Y hY => hsU x hx Y fun h => hY (Finset.mem_union_left _ h)),
      cutDim_eq_sum (s := s) (fun x hx Y hY => hsV x hx Y fun h => hY (Finset.mem_union_right _ h))]
  have hle : ∀ X ∈ s, Module.finrank ℝ (toSubspace X U) ≤ Module.finrank ℝ (toSubspace X V) :=
    fun X _ => Submodule.finrank_mono (cut_le_iff_toSubspace.mp h.le X)
  have hex : ∃ X ∈ s, Module.finrank ℝ (toSubspace X U) < Module.finrank ℝ (toSubspace X V) := by
    by_contra hall
    push_neg at hall
    apply h.ne
    rw [cut_eq_iff_toSubspace]
    intro X
    by_cases hX : X ∈ s
    · exact Submodule.eq_of_le_of_finrank_le (cut_le_iff_toSubspace.mp h.le X) (hall X hX)
    · have hU0 : toSubspace X U = ⊥ := by
        ext v; constructor
        · intro hv; have := hsU _ hv X (fun h => hX (Finset.mem_union_left _ h)); rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        · rintro rfl; exact (toSubspace X U).zero_mem
      have hV0 : toSubspace X V = ⊥ := by
        ext v; constructor
        · intro hv; have := hsV _ hv X (fun h => hX (Finset.mem_union_right _ h)); rw [singleEl_apply_same] at this; exact congrArg ULift.down this
        · rintro rfl; exact (toSubspace X V).zero_mem
      rw [hU0, hV0]
  exact Finset.sum_lt_sum hle hex

def vectFreeCharge : vectFree.Charge where
  eval U := (cutDim U : ℝ)
  zero := by simp [cutDim_bot]
  val U V := by
    obtain ⟨sU, hsU⟩ := U.adm.1
    obtain ⟨sV, hsV⟩ := V.adm.1
    let s := sU ∪ sV
    have hinf : ∀ x ∈ (U ⊓ V).sg, ∀ Y ∉ s, x Y = 0 :=
      fun x hx Y hY => hsU x hx.1 Y fun h => hY (Finset.mem_union_left _ h)
    have hsup : ∀ x ∈ (U ⊔ V).sg, ∀ Y ∉ s, x Y = 0 := by
      intro x hx Y hY
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      simp [hsU u hu Y fun h => hY (Finset.mem_union_left _ h),
            hsV v hv Y fun h => hY (Finset.mem_union_right _ h)]
    have h1 := cutDim_eq_sum (s := s) hinf
    have h2 := cutDim_eq_sum (s := s) hsup
    have h3 := cutDim_eq_sum (s := s) (fun x hx Y hY => hsU x hx Y fun h => hY (Finset.mem_union_left _ h))
    have h4 := cutDim_eq_sum (s := s) (fun x hx Y hY => hsV x hx Y fun h => hY (Finset.mem_union_right _ h))
    have hnat : cutDim (U ⊓ V) + cutDim (U ⊔ V) = cutDim U + cutDim V := by
      rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [toSubspace_inf, toSubspace_sup, add_comm]
      exact Submodule.finrank_sup_add_finrank_inf_eq (toSubspace X U) (toSubspace X V)
    exact_mod_cast hnat
  map f {U} hU := by
    have hmap_le : f.map U ≤ f.tgt.full :=
      fun _ hy => by rcases hy with ⟨x, _, rfl⟩; exact f.good.2.1 x
    have hinf_le : U ⊓ f.ker ≤ f.src.full := inf_le_left.trans hU
    rw [cutDim_of_le_full hmap_le, cutDim_of_le_full hinf_le, cutDim_of_le_full hU,
        toSubspace_map f hU, toSubspace_inf, toSubspace_ker]
    let W := toSubspace f.src U
    let g : W →ₗ[ℝ] VecT f.tgt := (toLin f).comp W.subtype
    have hrange : LinearMap.range g = W.map (toLin f) := by
      ext y; simp [g, Submodule.mem_map]
    have hker : Module.finrank ℝ (LinearMap.ker g) =
        Module.finrank ℝ (W ⊓ LinearMap.ker (toLin f) : Submodule ℝ _) := by
      let e : LinearMap.ker g ≃ₗ[ℝ] (W ⊓ LinearMap.ker (toLin f) : Submodule ℝ _) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, hker] at hrk
    exact_mod_cast hrk

instance : vectFree.Length where
  toCharge := vectFreeCharge
  mono _ _ h := by change (cutDim _ : ℝ) ≤ (cutDim _ : ℝ); exact_mod_cast cutDim_mono h

instance : vectFree.Ranked where
  strict _ _ h := by change (cutDim _ : ℝ) < (cutDim _ : ℝ); exact_mod_cast cutDim_strictMono h

lemma cut_dist_ge_one {U V : vectFree.Cut} (hne : U ≠ V) : (1 : ℝ) ≤ dist U V := by
  have hlt : U ⊓ V < U ⊔ V :=
    lt_of_le_of_ne (inf_le_left.trans le_sup_left) fun h =>
      hne (le_antisymm (le_sup_left.trans (h ▸ inf_le_right)) (le_sup_right.trans (h ▸ inf_le_left)))
  have hd : dist U V = (cutDim (U ⊔ V) : ℝ) - (cutDim (U ⊓ V) : ℝ) := by
    change d1 U V = _
    rw [d1_eq_sub]
    rfl
  rw [hd]
  have hnat : cutDim (U ⊓ V) + 1 ≤ cutDim (U ⊔ V) := cutDim_strictMono hlt
  have hreal : (cutDim (U ⊓ V) : ℝ) + 1 ≤ (cutDim (U ⊔ V) : ℝ) := by exact_mod_cast hnat
  linarith

instance : DiscreteTopology vectFree.Cut := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro U
  have hball : ({U} : Set vectFree.Cut) = Metric.ball U (1 / 2) := by
    ext V
    simp only [Set.mem_singleton_iff, Metric.mem_ball]
    constructor
    · rintro rfl; simp
    · intro h
      by_contra hne
      have h1 := cut_dist_ge_one hne
      linarith
  rw [hball]
  exact Metric.isOpen_ball

instance : vectFree.Complete where
  complete U := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
    refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_⟩
    by_contra hne
    have h1 : (1 : ℝ) ≤ dist (u n) (u N) := cut_dist_ge_one (fun h => hne (Subtype.ext h))
    have h2 := hN n hn N le_rfl
    linarith

instance : vectFree.ProductLength where
  len_one := by
    change (cutDim (1 : vectFree.Ob).full : ℝ) = 1
    rw [cutDim_of_le_full (le_refl (1 : vectFree.Ob).full), toSubspace_full_self, finrank_top]
    simp only [Module.finrank_pi, Nat.cast_eq_one]
    exact Key.dim_one
  len_mul {X Y U V} hU hV := by
    have hUV : U * V ≤ (X * Y).full := by
      have h1 : U * V ≤ X.full * Y.full := mulCut_mono hU hV
      rwa [← Sheet.Rectangle.full_mul] at h1
    change (cutDim (U * V) : ℝ) = (cutDim U : ℝ) * (cutDim V : ℝ)
    rw [cutDim_of_le_full hUV, cutDim_of_le_full hU, cutDim_of_le_full hV]
    let W1 := toSubspace X U
    let W2 := toSubspace Y V
    let d1 := Module.finrank ℝ W1
    let d2 := Module.finrank ℝ W2
    let b1 := Module.finBasis ℝ W1
    let b2 := Module.finBasis ℝ W2
    let Φ : (Fin d1 × Fin d2 → ℝ) →ₗ[ℝ] VecT (X * Y) :=
      { toFun := fun c => ∑ i : Fin d1, ∑ j : Fin d2, c (i, j) • kronVec (b1 i).1 (b2 j).1
        map_add' := fun c1 c2 => by
          funext k; simp [Finset.sum_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          funext k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hinner : ∀ (d : Key.Basis Y.key) (i : Fin d1), ∑ j : Fin d2, c (i, j) * (b2 j).1 d = 0 := by
        intro d
        have hlin : (∑ i : Fin d1, (∑ j : Fin d2, c (i, j) * (b2 j).1 d) • (b1 i : W1)) = 0 := by
          apply Subtype.ext
          funext a
          have h0 := congrFun hc (kronEquivLab X Y (a, d))
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, kronVec, Equiv.symm_apply_apply, Pi.zero_apply] at h0
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
          rw [← h0]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        intro i
        exact Fintype.linearIndependent_iff.mp b1.linearIndependent
          (fun i => ∑ j : Fin d2, c (i, j) * (b2 j).1 d) hlin i
      funext ⟨i, j⟩
      have hlin2 : (∑ j' : Fin d2, c (i, j') • (b2 j' : W2)) = 0 := by
        apply Subtype.ext
        funext d
        simpa [Submodule.coe_sum, Finset.sum_apply] using hinner d i
      exact Fintype.linearIndependent_iff.mp b2.linearIndependent (fun j' => c (i, j')) hlin2 j
    have hΦ_range : LinearMap.range Φ = toSubspace (X * Y) (U * V) := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        change ∑ i : Fin d1, ∑ j : Fin d2, c (i, j) • kronVec (b1 i).1 (b2 j).1 ∈ toSubspace (X * Y) (U * V)
        refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (show kronVec (b1 i).1 (b2 j).1 ∈ toSubspace (X * Y) (U * V) from mulCut_mem_of_gen (b1 i).2 (b2 j).2)
      · intro w hw
        have hstep : ∀ x ∈ (mulCut U V).sg, (x (X * Y)).down ∈ LinearMap.range Φ := by
          intro x hx
          refine AddSubgroup.closure_induction
            (p := fun x _ => (x (X * Y)).down ∈ LinearMap.range Φ)
            ?_ (by simp)
            (fun a b _ _ ha hb => by
              change (a (X * Y)).down + (b (X * Y)).down ∈ LinearMap.range Φ
              exact Submodule.add_mem _ ha hb)
            (fun a _ ha => by
              change -(a (X * Y)).down ∈ LinearMap.range Φ
              exact Submodule.neg_mem _ ha) hx
          rintro _ ⟨X', Y', u, v, hu, hv, rfl⟩
          by_cases hX : X' = X
          · cases hX
            by_cases hY : Y' = Y
            · cases hY
              rw [singleEl_apply_same]
              let α := b1.repr ⟨u, hu⟩
              let β := b2.repr ⟨v, hv⟩
              refine ⟨fun p => α p.1 * β p.2, ?_⟩
              have hu_eq : u = ∑ i : Fin d1, α i • (b1 i).1 := by
                have h := congrArg Subtype.val (b1.sum_repr ⟨u, hu⟩)
                rw [Submodule.coe_sum] at h
                exact h.symm
              have hv_eq : v = ∑ j : Fin d2, β j • (b2 j).1 := by
                have h := congrArg Subtype.val (b2.sum_repr ⟨v, hv⟩)
                rw [Submodule.coe_sum] at h
                exact h.symm
              funext k
              obtain ⟨⟨a, d⟩, rfl⟩ := (kronEquivLab X Y).surjective k
              simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, kronVec, Equiv.symm_apply_apply,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              conv_rhs => rw [hu_eq, hv_eq]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            · have hv0 : v = 0 := by
                have := hV hv Y' hY; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
              rw [hv0, kronVec_zero_right, singleEl_zero]; exact Submodule.zero_mem _
          · have hu0 : u = 0 := by
              have := hU hu X' hX; rw [singleEl_apply_same] at this; exact congrArg ULift.down this
            rw [hu0, kronVec_zero_left, singleEl_zero]; exact Submodule.zero_mem _
        simpa [singleEl_apply_same] using hstep (singleEl (X * Y) w) hw
    have hfin : Module.finrank ℝ (toSubspace (X * Y) (U * V)) = d1 * d2 := by
      rw [← hΦ_range]
      have heq := (LinearEquiv.ofInjective Φ hΦ_inj).finrank_eq
      rw [← heq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hfin

/-! ### FreeShape instance -/

def evalShape (S : vectFree.Shape) : ∀ {k : Key}, Word k → S.Lab
  | _, .one => 1
  | _, .mul a b => evalShape S a * evalShape S b
  | _, .zero => S.zero
  | _, .plus a b => S.plus (evalShape S a) (evalShape S b)
  | _, .tag a r => S.tag (evalShape S a) r
  | _, .sub a W => S.sub (evalShape S a) (ofSubspace (Lab.mk ⟨_, a⟩) W)
  | _, .quot a W => S.quot (evalShape S a) (ofSubspace (Lab.mk ⟨_, a⟩) W)

lemma obj_evalShape (S : vectFree.Shape) : ∀ {k : Key} (a : Word k),
    S.obj (evalShape S a) = Lab.mk ⟨k, a⟩
  | _, .one => S.obj_one
  | _, .mul a b => by
    simp only [evalShape, S.obj_mul, obj_evalShape S a, obj_evalShape S b]; rfl
  | _, .zero => S.obj_zero
  | _, .plus a b => by
    simp only [evalShape, S.obj_plus, obj_evalShape S a, obj_evalShape S b]; rfl
  | _, .tag a r => by
    simp only [evalShape, S.obj_tag, obj_evalShape S a]; unfold Ob.tag Tag.tagged; rfl
  | _, .sub a W => by
    simp only [evalShape, S.obj_sub, obj_evalShape S a]
    rw [ob_sub_eq]
    let X : Lab := Lab.mk ⟨_, a⟩
    let W' : Submodule ℝ (VecT X) := W
    change Lab.sub X (toSubspace X (ofSubspace X W')) = Lab.sub X W'
    rw [toSubspace_ofSubspace X W']
  | _, .quot a W => by
    simp only [evalShape, S.obj_quot, obj_evalShape S a]
    rw [ob_quot_eq]
    let X : Lab := Lab.mk ⟨_, a⟩
    let W' : Submodule ℝ (VecT X) := W
    change Lab.quot X (toSubspace X (ofSubspace X W')) = Lab.quot X W'
    rw [toSubspace_ofSubspace X W']

lemma evalShape_rel (S : vectFree.Shape) {x y : RawLab} (h : Rel x y) :
    evalShape S x.2 = evalShape S y.2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | one_mul _ => exact MulOneClass.one_mul _
  | mul_one _ => exact MulOneClass.mul_one _
  | mul_assoc _ _ _ => exact Semigroup.mul_assoc _ _ _
  | mul_congr _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
  | plus_congr _ _ ih1 ih2 => exact congrArg₂ S.plus ih1 ih2
  | tag_congr r _ ih => exact congrArg (fun z => S.tag z r) ih
  | @sub_congr k a1 a2 W h ih =>
    change S.sub (evalShape S a1) (ofSubspace (Lab.mk ⟨k, a1⟩) W) =
      S.sub (evalShape S a2) (ofSubspace (Lab.mk ⟨k, a2⟩) W)
    have hlab : Lab.mk ⟨k, a1⟩ = Lab.mk ⟨k, a2⟩ := Quot.sound h
    rw [ih]
    have aux : ∀ {X Y : Lab} (e : X = Y) (V : Submodule ℝ (VecT X)) (W' : Submodule ℝ (VecT Y)),
        V ≍ W' → ofSubspace X V = ofSubspace Y W' := by
      rintro X _ rfl V _ rfl; rfl
    congr 1
    exact aux hlab W W HEq.rfl
  | @quot_congr k a1 a2 W h ih =>
    change S.quot (evalShape S a1) (ofSubspace (Lab.mk ⟨k, a1⟩) W) =
      S.quot (evalShape S a2) (ofSubspace (Lab.mk ⟨k, a2⟩) W)
    have hlab : Lab.mk ⟨k, a1⟩ = Lab.mk ⟨k, a2⟩ := Quot.sound h
    rw [ih]
    have aux : ∀ {X Y : Lab} (e : X = Y) (V : Submodule ℝ (VecT X)) (W' : Submodule ℝ (VecT Y)),
        V ≍ W' → ofSubspace X V = ofSubspace Y W' := by
      rintro X _ rfl V _ rfl; rfl
    congr 1
    exact aux hlab W W HEq.rfl
  | eq_zero a =>
    apply S.eq_zero
    rw [obj_evalShape S a]
    exact Quot.sound (Rel.eq_zero a)
  | commute_tag a b h => exact S.commute_tag (evalShape S a) (evalShape S b) h
  | sub_top a =>
    change S.sub (evalShape S a) (ofSubspace (Lab.mk ⟨_, a⟩) ⊤) = evalShape S a
    rw [ofSubspace_top, ← obj_evalShape S a]
    exact S.sub_full (evalShape S a)
  | quot_bot a =>
    change S.quot (evalShape S a) (ofSubspace (Lab.mk ⟨_, a⟩) ⊥) = evalShape S a
    rw [ofSubspace_bot]
    exact S.quot_bot (evalShape S a)

def liftShape (S : vectFree.Shape) : Lab → S.Lab :=
  Quot.lift (fun x => evalShape S x.2) (fun _ _ h => evalShape_rel S h)

instance : vectFree.FreeShape where
  split S _ := by
    refine ⟨liftShape S, ?_⟩
    refine
      { obj := fun X => Quot.inductionOn X fun ⟨_, a⟩ => obj_evalShape S a
        one := rfl
        mul := fun X Y => Quot.inductionOn X fun _ => Quot.inductionOn Y fun _ => rfl
        zero := rfl
        plus := fun X Y => Quot.inductionOn X fun _ => Quot.inductionOn Y fun _ => rfl
        tag := fun X r => Quot.inductionOn X fun _ => by unfold Ob.tag Tag.tagged; rfl
        sub := fun X U => ?_
        quot := fun X U => ?_ }
    · rw [ob_sub_eq]
      refine Quot.inductionOn X (fun ⟨k, a⟩ U => ?_) U
      change S.sub (evalShape S a) (ofSubspace (Lab.mk ⟨k, a⟩) (toSubspace (Lab.mk ⟨k, a⟩) U)) =
        S.sub (evalShape S a) U
      rw [ofSubspace_toSubspace_inf, ← obj_evalShape S a]
      exact S.sub_inf (evalShape S a) U
    · rw [ob_quot_eq]
      refine Quot.inductionOn X (fun ⟨k, a⟩ U => ?_) U
      change S.quot (evalShape S a) (ofSubspace (Lab.mk ⟨k, a⟩) (toSubspace (Lab.mk ⟨k, a⟩) U)) =
        S.quot (evalShape S a) U
      rw [ofSubspace_toSubspace_inf, ← obj_evalShape S a]
      exact S.quot_inf (evalShape S a) U

/-! ### `vectCoh : Coh`, `Strict`, and `Metric` instances -/

def idMap : vectFree.Map vectFree where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

instance : idMap.Total := ⟨fun _ => trivial⟩

instance : idMap.PP where
  cut U := U
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl

def idSplits : Sheet.Map.Splits idMap.Dom idMap.ob where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := 1
  split X Y := (X * Y).id
  unit_on := ⟨rfl, rfl⟩
  split_on _ _ := ⟨rfl, rfl⟩
  unit_iso := by
    change (Ob.id (1 : vectFree.Ob)).Iso
    exact ⟨(mono_iff_injective _).mpr (by rw [toLin_id]; exact Function.injective_id),
           (epi_iff_surjective _).mpr (by rw [toLin_id]; exact Function.surjective_id)⟩
  split_iso X Y _ _ :=
    ⟨(mono_iff_injective _).mpr (by rw [toLin_id]; exact Function.injective_id),
     (epi_iff_surjective _).mpr (by rw [toLin_id]; exact Function.surjective_id)⟩
  split_one_mul X _ := by
    apply arr_ext_val (one_mul X) (one_mul X)
    intro x k
    change ((1 * X.id).run ((1 * X).id.run x) (1 * X)).down k = (X.id.run x X).down _
    have h1 : (1 : vectFree.Arr) * X.id = (1 * X).id := by
      rw [← Sheet.Tensor.id_one, ← Sheet.Tensor.id_mul]
    rw [h1]
    change (prHom (1 * X) (prHom (1 * X) x) (1 * X)).down k = (prHom X x X).down _
    rw [prHom_eq_singleEl, prHom_eq_singleEl, singleEl_apply_same, singleEl_apply_same,
        prHom_eq_singleEl, singleEl_apply_same]
    exact el_val_cast x (one_mul X) k
  split_mul_one X _ := by
    apply arr_ext_val (mul_one X) (mul_one X)
    intro x k
    have h1 : X.id * (1 : vectFree.Arr) = (X * 1).id := by
      rw [← Sheet.Tensor.id_one, ← Sheet.Tensor.id_mul]
    change ((X.id * 1).run ((X * 1).id.run x) (X * 1)).down k = (X.id.run x X).down _
    rw [h1]
    change (prHom (X * 1) (prHom (X * 1) x) (X * 1)).down k = (prHom X x X).down _
    rw [prHom_eq_singleEl, prHom_eq_singleEl, singleEl_apply_same, singleEl_apply_same,
        prHom_eq_singleEl, singleEl_apply_same]
    exact el_val_cast x (mul_one X) k
  split_assoc X Y Z _ _ _ := by
    apply arr_ext_val (mul_assoc X Y Z) (mul_assoc X Y Z)
    intro x k
    have h1 : (X * Y).id * Z.id = ((X * Y) * Z).id := (Sheet.Tensor.id_mul (X * Y) Z).symm
    have h2 : X.id * (Y * Z).id = (X * (Y * Z)).id := (Sheet.Tensor.id_mul X (Y * Z)).symm
    change (((X * Y).id * Z.id).run (((X * Y) * Z).id.run x) ((X * Y) * Z)).down k =
      ((X.id * (Y * Z).id).run ((X * (Y * Z)).id.run x) (X * (Y * Z))).down _
    rw [h1, h2]
    change (prHom ((X * Y) * Z) (prHom ((X * Y) * Z) x) ((X * Y) * Z)).down k =
      (prHom (X * (Y * Z)) (prHom (X * (Y * Z)) x) (X * (Y * Z))).down _
    rw [prHom_eq_singleEl, prHom_eq_singleEl, singleEl_apply_same, singleEl_apply_same,
        prHom_eq_singleEl, prHom_eq_singleEl, singleEl_apply_same, singleEl_apply_same]
    exact el_val_cast x (mul_assoc X Y Z) k

private lemma arr_comp_id_right (f : vectFree.Arr) : f.comp f.src.id = f := by
  refine arr_ext_val rfl rfl fun x k => ?_
  change (f.run (prHom f.src x) f.tgt).down k = (f.run x f.tgt).down k
  rw [f.good.1 x]

private lemma arr_comp_id_left (f : vectFree.Arr) : f.tgt.id.comp f = f := by
  refine arr_ext_val rfl rfl fun x k => ?_
  change (prHom f.tgt (f.run x) f.tgt).down k = (f.run x f.tgt).down k
  rw [prHom_self f.tgt (f.good.2.1 x)]

instance : idMap.Sym where
  toSplits := idSplits
  natural f g _ _ _ _ := by
    change (f * g).comp (f * g).src.id = (f * g).tgt.id.comp (f * g)
    rw [arr_comp_id_right, arr_comp_id_left]
  swap X Y _ _ := by
    change (X.swap Y).comp (X.swap Y).src.id = (X.swap Y).tgt.id.comp (X.swap Y)
    rw [arr_comp_id_right, arr_comp_id_left]

instance : idMap.Strict where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl
  incl _ _ _ _ _ := rfl
  proj _ _ _ _ _ := rfl
  unit_one := rfl
  split_id _ _ _ _ := rfl
  enter _ _ _ := rfl

def zeroCharge : vectFree.Charge where
  eval _ := 0
  zero := rfl
  val _ _ := by ring
  map _ _ _ := by ring

abbrev vectOver : Coh.Over vectFree where
  C := vectFree
  η := idMap
  charge := zeroCharge
  Bundle _ := True
  bundle_iff _ := ⟨fun _ _ _ h => h, fun _ => trivial⟩
  pos A hrk hne := by
    exfalso
    apply hne
    have h0 : cutDim A.full = 0 := by
      have : (cutDim A.full : ℝ) = 0 := hrk
      exact_mod_cast this
    by_contra hne'
    have hlt : (⊥ : vectFree.Cut) < A.full := lt_of_le_of_ne bot_le (Ne.symm hne')
    have hpos : 0 < cutDim A.full := by
      rw [← cutDim_bot]; exact cutDim_strictMono hlt
    omega
  torsion A := ⟨⊥, bot_le, rfl, trivial⟩
  cover A := ⟨A.id, rfl, trivial,
    (epi_iff_surjective _).mpr (by rw [toLin_id]; exact Function.surjective_id)⟩
  one := trivial
  mul _ _ := trivial
  flat _ := Sheet.Biexact.flat _
  d_mul _ _ := by change (0 : ℝ) = _ * 0 + 0 * _; ring

abbrev vectCoh : Coh where
  G := vectFree
  ov := vectOver

instance : vectCoh.Strict where
  tag := inferInstanceAs vectFree.Tag
  zero := inferInstanceAs vectFree.StrictZero
  strict := inferInstanceAs idMap.Strict
  roof A := A.id
  roof_tgt _ := rfl
  roof_src _ := trivial
  roof_epi A := by
    let A' : vectFree.Ob := A
    change (Ob.id (C := vectFree) A').Epi
    rw [epi_iff_surjective, toLin_id]
    exact Function.surjective_id
  roof_id _ := rfl
  rename {p i} _ _ hi hsrc := ⟨i, hsrc, hi, rfl, fun h => (h trivial).elim⟩
  compare {f} _ h _ := h
  roof_mul h := (h trivial).elim
  roof_plus A B := by
    let A' : vectFree.Ob := A
    let B' : vectFree.Ob := B
    change Ob.id (C := vectFree) (Lab.plus A' B') = Sheet.HasPlus.plus (α := vectFree.Arr) A'.id B'.id
    refine arr_ext_val rfl rfl fun x k => ?_
    change (prHom (Lab.plus A' B') x (Lab.plus A' B')).down k =
      ((inlHom A' B' (prHom A' (fstHom A' B' x)) +
        prHom (Lab.plus A' B') (inrHom A' B' (prHom B' (sndHom A' B' (prHom (Lab.plus A' B') x)))))
        (Lab.plus A' B')).down k
    change (prHom (Lab.plus A' B') x (Lab.plus A' B')).down k =
      ((mkArr A' (Lab.plus A' B') (inlLin A' B') (prHom A' (mkArr (Lab.plus A' B') A' (fstLin A' B') x)) +
        prHom (Lab.plus A' B') (mkArr B' (Lab.plus A' B') (inrLin A' B')
          (prHom B' (mkArr (Lab.plus A' B') B' (sndLin A' B') (prHom (Lab.plus A' B') x)))))
        (Lab.plus A' B')).down k
    rw [prHom_self A' (mkArr_mem _ _ _ |>.2.1 _),
        prHom_self B' (mkArr_mem _ _ _ |>.2.1 _),
        (mkArr_mem (Lab.plus A' B') B' (sndLin A' B')).1 x,
        prHom_self (Lab.plus A' B') (mkArr_mem _ _ _ |>.2.1 _)]
    have hp := vectFree.pair_fst_snd A' B' x
    change mkArr A' (Lab.plus A' B') (inlLin A' B') (mkArr (Lab.plus A' B') A' (fstLin A' B') x) +
      mkArr B' (Lab.plus A' B') (inrLin A' B') (mkArr (Lab.plus A' B') B' (sndLin A' B') x) =
      prHom (Lab.plus A' B') x at hp
    rw [hp]
  roof_tag A r := by
    let A' : vectFree.Ob := A
    refine ⟨rfl, ?_⟩
    change (A'.tag r).id.comp (A'.enter r) = (A'.enter r).comp A'.id
    exact (arr_comp_id_left (A'.enter r)).trans (arr_comp_id_right (A'.enter r)).symm
  roof_quot _ h := (h trivial).elim
  roof_sub _ h := (h trivial).elim

instance : vectCoh.Metric where
  complete := inferInstance
  closed {A} _ := by
    let A' : vectFree.Ob := A
    have hset : {p : vectFree.Cut × ℝ | vectCoh.Reg A p.1 ∧ p.2 ≤ vectCoh.deg A p.1} =
        Set.Iic A'.full ×ˢ Set.Iic (0 : ℝ) := by
      ext ⟨X, r⟩
      change (vectCoh.Reg A X ∧ r ≤ vectCoh.deg A X) ↔ (X ≤ A'.full ∧ r ≤ 0)
      constructor
      · rintro ⟨hreg, hr⟩
        exact ⟨hreg.toHost.le, hr⟩
      · rintro ⟨hX, hr⟩
        exact ⟨⟨⟨trivial, hX⟩, ⟨X, hX, rfl⟩⟩, hr⟩
    change IsClosed {p : vectFree.Cut × ℝ | vectCoh.Reg A p.1 ∧ p.2 ≤ vectCoh.deg A p.1}
    rw [hset]
    exact (isClosed_discrete _).prod isClosed_Iic
  bdd _ := ⟨0, fun _ _ => le_rfl⟩

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFree
