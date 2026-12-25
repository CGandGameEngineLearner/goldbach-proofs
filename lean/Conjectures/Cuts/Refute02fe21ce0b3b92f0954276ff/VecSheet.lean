import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureLowerWaveEV1

/-!
Split and full finite-dimensional KB-vector-space sheets over the same
object and element carrier, with half-integer length, exact forgetful map,
and a nontrivial KB ring endomorphism.
-/

noncomputable section

namespace Conjectures.Cuts.DiagSecondRefute

open scoped BigOperators Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Nontrivial endomorphism of KB = AlgebraicClosure ℚ -/

lemma rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hr : (r : ℝ) ^ 2 = 2 := by exact_mod_cast h
  have habs : |(r : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, hr]
  rcases le_or_gt (0 : ℚ) r with hge | hlt
  · have h1 : (r : ℝ) = Real.sqrt 2 := by
      rwa [abs_of_nonneg (by exact_mod_cast hge)] at habs
    exact irrational_sqrt_two ⟨r, h1⟩
  · have h1 : ((-r : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rwa [abs_of_neg (by exact_mod_cast hlt)] at habs
    exact irrational_sqrt_two ⟨-r, h1⟩

theorem exists_kb_endo : ∃ (σ : KB →+* KB) (α : KB), α ≠ 0 ∧ σ α ≠ α := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hp_deg : p.degree = 2 := by
    dsimp [p]
    compute_degree!
  have hp_natDeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hp_monic : p.Monic := by
    dsimp [p]
    exact Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hp_irred : Irreducible p := by
    refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by omega) (by omega)).mpr ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [Polynomial.mem_roots hp_monic.ne_zero, Polynomial.IsRoot.def] at hr
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    exact rat_sq_ne_two r (sub_eq_zero.mp hr)
  have hdeg_map : (p.map (algebraMap ℚ KB)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℚ KB)), hp_deg]
    decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℚ KB)) hdeg_map
  have hα_aeval : Polynomial.aeval α p = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  have hα_sq : α ^ 2 = 2 := by
    have h := hα_aeval
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at h
    exact sub_eq_zero.mp h
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hα_sq
    norm_num at hα_sq
  have hneg_ne : -α ≠ α := by
    intro h
    have h2 : (2 : KB) * α = 0 := by
      calc (2 : KB) * α = α + α := two_mul α
        _ = α + -α := by rw [h]
        _ = 0 := add_neg_cancel α
    have h2ne : (2 : KB) ≠ 0 := by norm_num
    exact hα_ne ((mul_eq_zero.mp h2).resolve_left h2ne)
  have hneg_aeval : Polynomial.aeval (-α) p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, neg_sq, hα_sq, sub_self]
  have hint : IsIntegral ℚ α := ⟨p, hp_monic, hα_aeval⟩
  have hmin : minpoly ℚ α = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irred hα_aeval hp_monic).symm
  let L : IntermediateField ℚ KB := IntermediateField.adjoin ℚ ({α} : Set KB)
  let pb : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis hint
  have hgen : (pb.gen : KB) = α := by
    rw [IntermediateField.adjoin.powerBasis_gen hint]
    rfl
  have hmin_gen : minpoly ℚ pb.gen = p := by
    have h1 : minpoly ℚ (pb.gen : KB) = minpoly ℚ pb.gen :=
      minpoly.algHom_eq L.val L.val.injective pb.gen
    rw [← h1, hgen, hmin]
  let f : L →ₐ[ℚ] KB := pb.lift (-α) (by rw [hmin_gen]; exact hneg_aeval)
  have hfα : f ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ = -α := by
    have heq : (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : L) = pb.gen :=
      Subtype.ext hgen.symm
    rw [heq]
    exact pb.lift_gen (-α) (by rw [hmin_gen]; exact hneg_aeval)
  let σ : KB →ₐ[ℚ] KB := f.liftNormal KB
  refine ⟨σ.toRingHom, α, hα_ne, ?_⟩
  have hσα : σ α = -α := by
    have hc := f.liftNormal_commutes KB ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    exact hc.trans hfα
  rw [show σ.toRingHom α = σ α from rfl, hσα]
  exact hneg_ne

/-! ## 2. Shared carrier for split and full KB-vector-space sheets -/

abbrev Dim := Bool → ℕ
abbrev Idx (d : Dim) := Fin (d false) ⊕ Fin (d true)
abbrev ObB : Type 1 := ULift.{1} Dim
abbrev ElB : Type 1 := ULift.{1} (DFinsupp (fun d : Dim => Idx d → KB))

def mkEl (d : Dim) (v : Idx d → KB) : ElB :=
  ULift.up (DFinsupp.single d v)

def splitVec (d : Dim) (a : Bool → KB) (v : Idx d → KB) : Idx d → KB
  | .inl i => a false * v (.inl i)
  | .inr j => a true * v (.inr j)

lemma splitVec_zero (d : Dim) (a : Bool → KB) : splitVec d a 0 = 0 := by
  funext k; cases k <;> simp [splitVec]

def splitSmul (a : Bool → KB) (x : ElB) : ElB :=
  ULift.up (DFinsupp.mapRange (fun d v => splitVec d a v) (fun d => splitVec_zero d a) x.down)

lemma mkEl_apply_same (d : Dim) (v : Idx d → KB) : (mkEl d v).down d = v :=
  DFinsupp.single_eq_same

lemma mkEl_apply_ne {d e : Dim} (h : e ≠ d) (v : Idx d → KB) : (mkEl d v).down e = 0 :=
  DFinsupp.single_eq_of_ne h

lemma mkEl_zero (d : Dim) : mkEl d 0 = 0 := by
  apply ULift.ext; simp [mkEl]

lemma mkEl_add (d : Dim) (u v : Idx d → KB) : mkEl d (u + v) = mkEl d u + mkEl d v := by
  apply ULift.ext; simp [mkEl, DFinsupp.single_add]

lemma splitSmul_down (a : Bool → KB) (x : ElB) (d : Dim) :
    (splitSmul a x).down d = splitVec d a (x.down d) :=
  DFinsupp.mapRange_apply (fun d v => splitVec d a v) (fun d => splitVec_zero d a) x.down d

lemma mkEl_splitSmul (a : Bool → KB) (d : Dim) (v : Idx d → KB) :
    mkEl d (splitVec d a v) = splitSmul a (mkEl d v) := by
  apply ULift.ext; apply DFinsupp.ext; intro e
  rw [splitSmul_down]
  by_cases h : e = d
  · subst h; simp [mkEl]
  · rw [mkEl_apply_ne h, mkEl_apply_ne h, splitVec_zero]

lemma splitSmul_add (a : Bool → KB) (x y : ElB) :
    splitSmul a (x + y) = splitSmul a x + splitSmul a y := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  change (splitSmul a (x + y)).down d = (splitSmul a x).down d + (splitSmul a y).down d
  rw [splitSmul_down, splitSmul_down, splitSmul_down]
  funext k; cases k <;> simp [splitVec, mul_add]

lemma splitSmul_zero (a : Bool → KB) : splitSmul a 0 = 0 := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  rw [splitSmul_down]; exact splitVec_zero d a

lemma splitSmul_neg (a : Bool → KB) (x : ElB) : splitSmul a (-x) = -splitSmul a x := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  change (splitSmul a (-x)).down d = -(splitSmul a x).down d
  rw [splitSmul_down, splitSmul_down]
  funext k; cases k <;> simp [splitVec]

lemma splitSmul_one (x : ElB) : splitSmul (fun _ => 1) x = x := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  rw [splitSmul_down]
  funext k; cases k <;> simp [splitVec]

lemma splitSmul_mul (a b : Bool → KB) (x : ElB) :
    splitSmul (fun i => a i * b i) x = splitSmul a (splitSmul b x) := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  rw [splitSmul_down, splitSmul_down, splitSmul_down]
  funext k; cases k <;> simp [splitVec, mul_assoc]

lemma add_splitSmul (a b : Bool → KB) (x : ElB) :
    splitSmul (fun i => a i + b i) x = splitSmul a x + splitSmul b x := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  change (splitSmul (fun i => a i + b i) x).down d =
    (splitSmul a x).down d + (splitSmul b x).down d
  rw [splitSmul_down, splitSmul_down, splitSmul_down]
  funext k; cases k <;> simp [splitVec, add_mul]

lemma splitVec_const (d : Dim) (c : KB) (v : Idx d → KB) :
    splitVec d (fun _ => c) v = c • v := by
  funext k; cases k <;> rfl

def prB (X : ObB) : ElB →+ ElB where
  toFun x := mkEl X.down (x.down X.down)
  map_zero' := mkEl_zero X.down
  map_add' x y := mkEl_add X.down (x.down X.down) (y.down X.down)

def fiberB (X : ObB) : AddSubgroup ElB :=
  { carrier := { x | ∀ d, d ≠ X.down → x.down d = 0 }
    zero_mem' := fun _ _ => rfl
    , add_mem' := fun {x y} hx hy d hd => by
        change x.down d + y.down d = 0
        rw [hx d hd, hy d hd, add_zero]
    , neg_mem' := fun {x} hx d hd => by
        change -x.down d = 0
        rw [hx d hd, neg_zero] }

lemma prB_mem (X : ObB) (x : ElB) : prB X x ∈ fiberB X :=
  fun _ hd => mkEl_apply_ne hd _

lemma prB_self (X : ObB) {x : ElB} (hx : x ∈ fiberB X) : prB X x = x := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  change (mkEl X.down (x.down X.down)).down d = x.down d
  by_cases h : d = X.down
  · subst h; exact mkEl_apply_same _ _
  · rw [mkEl_apply_ne h, hx d h]

lemma prB_ne {X Y : ObB} {x : ElB} (hne : X ≠ Y) (hx : x ∈ fiberB Y) : prB X x = 0 := by
  apply ULift.ext
  have h1 : X.down ≠ Y.down := fun h => hne (ULift.ext h)
  simp [prB, mkEl, hx X.down h1]

lemma prB_splitSmul (X : ObB) (a : Bool → KB) (x : ElB) :
    prB X (splitSmul a x) = splitSmul a (prB X x) := by
  apply ULift.ext; apply DFinsupp.ext; intro d
  rw [splitSmul_down]
  change (mkEl X.down ((splitSmul a x).down X.down)).down d =
    splitVec d a ((mkEl X.down (x.down X.down)).down d)
  by_cases h : d = X.down
  · subst h; rw [mkEl_apply_same, mkEl_apply_same, splitSmul_down]
  · rw [mkEl_apply_ne h, mkEl_apply_ne h, splitVec_zero]

/-! ## 3. Biproduct maps on the shared carrier -/

def addDim (d e : Dim) : Dim := fun b => d b + e b

def inlVec (d e : Dim) (v : Idx d → KB) : Idx (addDim d e) → KB
  | .inl k => if h : k.val < d false then v (.inl ⟨k.val, h⟩) else 0
  | .inr k => if h : k.val < d true then v (.inr ⟨k.val, h⟩) else 0

def inrVec (d e : Dim) (v : Idx e → KB) : Idx (addDim d e) → KB
  | .inl k => if h : d false ≤ k.val then v (.inl ⟨k.val - d false, by have := k.isLt; dsimp [addDim] at this; omega⟩) else 0
  | .inr k => if h : d true ≤ k.val then v (.inr ⟨k.val - d true, by have := k.isLt; dsimp [addDim] at this; omega⟩) else 0

def fstVec (d e : Dim) (v : Idx (addDim d e) → KB) : Idx d → KB
  | .inl k => v (.inl ⟨k.val, by have := k.isLt; dsimp [addDim]; omega⟩)
  | .inr k => v (.inr ⟨k.val, by have := k.isLt; dsimp [addDim]; omega⟩)

def sndVec (d e : Dim) (v : Idx (addDim d e) → KB) : Idx e → KB
  | .inl k => v (.inl ⟨d false + k.val, by have := k.isLt; dsimp [addDim]; omega⟩)
  | .inr k => v (.inr ⟨d true + k.val, by have := k.isLt; dsimp [addDim]; omega⟩)

def mkVecHom (d e : Dim) (φ : (Idx d → KB) →+ (Idx e → KB)) : ElB →+ ElB where
  toFun x := mkEl e (φ (x.down d))
  map_zero' := by simp [mkEl_zero]
  map_add' x y := by change mkEl e (φ (x.down d + y.down d)) = _; rw [map_add, mkEl_add]

def inlAdd (d e : Dim) : (Idx d → KB) →+ (Idx (addDim d e) → KB) where
  toFun := inlVec d e
  map_zero' := by funext k; cases k with | inl k => dsimp [inlVec]; split_ifs <;> rfl | inr k => dsimp [inlVec]; split_ifs <;> rfl
  map_add' x y := by
    funext k; cases k with
    | inl k => dsimp [inlVec]; split_ifs <;> simp
    | inr k => dsimp [inlVec]; split_ifs <;> simp

def inrAdd (d e : Dim) : (Idx e → KB) →+ (Idx (addDim d e) → KB) where
  toFun := inrVec d e
  map_zero' := by funext k; cases k with | inl k => dsimp [inrVec]; split_ifs <;> rfl | inr k => dsimp [inrVec]; split_ifs <;> rfl
  map_add' x y := by
    funext k; cases k with
    | inl k => dsimp [inrVec]; split_ifs <;> simp
    | inr k => dsimp [inrVec]; split_ifs <;> simp

def fstAdd (d e : Dim) : (Idx (addDim d e) → KB) →+ (Idx d → KB) where
  toFun := fstVec d e
  map_zero' := by funext k; cases k <;> rfl
  map_add' _ _ := by funext k; cases k <;> rfl

def sndAdd (d e : Dim) : (Idx (addDim d e) → KB) →+ (Idx e → KB) where
  toFun := sndVec d e
  map_zero' := by funext k; cases k <;> rfl
  map_add' _ _ := by funext k; cases k <;> rfl

def inlB (X Y : ObB) : ElB →+ ElB := mkVecHom X.down (addDim X.down Y.down) (inlAdd X.down Y.down)
def inrB (X Y : ObB) : ElB →+ ElB := mkVecHom Y.down (addDim X.down Y.down) (inrAdd X.down Y.down)
def fstB (X Y : ObB) : ElB →+ ElB := mkVecHom (addDim X.down Y.down) X.down (fstAdd X.down Y.down)
def sndB (X Y : ObB) : ElB →+ ElB := mkVecHom (addDim X.down Y.down) Y.down (sndAdd X.down Y.down)

lemma inlVec_split (d e : Dim) (a : Bool → KB) (v : Idx d → KB) :
    inlVec d e (splitVec d a v) = splitVec (addDim d e) a (inlVec d e v) := by
  funext k; cases k with
  | inl k => dsimp [inlVec, splitVec]; split_ifs <;> simp
  | inr k => dsimp [inlVec, splitVec]; split_ifs <;> simp

lemma inrVec_split (d e : Dim) (a : Bool → KB) (v : Idx e → KB) :
    inrVec d e (splitVec e a v) = splitVec (addDim d e) a (inrVec d e v) := by
  funext k; cases k with
  | inl k => dsimp [inrVec, splitVec]; split_ifs <;> simp
  | inr k => dsimp [inrVec, splitVec]; split_ifs <;> simp

lemma fstVec_split (d e : Dim) (a : Bool → KB) (v : Idx (addDim d e) → KB) :
    fstVec d e (splitVec (addDim d e) a v) = splitVec d a (fstVec d e v) := by
  funext k; cases k <;> rfl

lemma sndVec_split (d e : Dim) (a : Bool → KB) (v : Idx (addDim d e) → KB) :
    sndVec d e (splitVec (addDim d e) a v) = splitVec e a (sndVec d e v) := by
  funext k; cases k <;> rfl

lemma fstB_pair (X Y : ObB) (x y : ElB) : fstB X Y (inlB X Y x + inrB X Y y) = prB X x := by
  change mkEl X.down (fstVec X.down Y.down
    ((mkEl (addDim X.down Y.down) (inlVec X.down Y.down (x.down X.down)) +
      mkEl (addDim X.down Y.down) (inrVec X.down Y.down (y.down Y.down))).down
      (addDim X.down Y.down))) = mkEl X.down (x.down X.down)
  rw [← mkEl_add, mkEl_apply_same]
  congr 1; funext k; cases k with
  | inl k => simp [fstVec, inlVec, inrVec, show ¬ (X.down false ≤ k.val) by omega]
  | inr k => simp [fstVec, inlVec, inrVec, show ¬ (X.down true ≤ k.val) by omega]

lemma sndB_pair (X Y : ObB) (x y : ElB) : sndB X Y (inlB X Y x + inrB X Y y) = prB Y y := by
  change mkEl Y.down (sndVec X.down Y.down
    ((mkEl (addDim X.down Y.down) (inlVec X.down Y.down (x.down X.down)) +
      mkEl (addDim X.down Y.down) (inrVec X.down Y.down (y.down Y.down))).down
      (addDim X.down Y.down))) = mkEl Y.down (y.down Y.down)
  rw [← mkEl_add, mkEl_apply_same]
  congr 1; funext k; cases k with
  | inl k => simp [sndVec, inlVec, inrVec, show ¬ (X.down false + k.val < X.down false) by omega]
  | inr k => simp [sndVec, inlVec, inrVec, show ¬ (X.down true + k.val < X.down true) by omega]

lemma pair_fst_sndB (X Y : ObB) (z : ElB) :
    inlB X Y (fstB X Y z) + inrB X Y (sndB X Y z) = prB (ULift.up (addDim X.down Y.down)) z := by
  change mkEl (addDim X.down Y.down) (inlVec X.down Y.down ((mkEl X.down (fstVec X.down Y.down (z.down (addDim X.down Y.down)))).down X.down)) +
    mkEl (addDim X.down Y.down) (inrVec X.down Y.down ((mkEl Y.down (sndVec X.down Y.down (z.down (addDim X.down Y.down)))).down Y.down)) =
    mkEl (addDim X.down Y.down) (z.down (addDim X.down Y.down))
  rw [← mkEl_add, mkEl_apply_same, mkEl_apply_same]
  congr 1; funext k; cases k with
  | inl k =>
    simp only [Pi.add_apply, inlVec, inrVec, fstVec, sndVec]
    by_cases h : k.val < X.down false
    · simp [h, show ¬ X.down false ≤ k.val by omega]
    · have h2 : X.down false ≤ k.val := by omega
      simp only [h, ↓reduceDIte, h2, zero_add]
      exact congrArg (z.down (addDim X.down Y.down)) (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
  | inr k =>
    simp only [Pi.add_apply, inlVec, inrVec, fstVec, sndVec]
    by_cases h : k.val < X.down true
    · simp [h, show ¬ X.down true ≤ k.val by omega]
    · have h2 : X.down true ≤ k.val := by omega
      simp only [h, ↓reduceDIte, h2, zero_add]
      exact congrArg (z.down (addDim X.down Y.down)) (congrArg Sum.inr (Fin.ext (by dsimp; omega)))

/-! ## 4. Parameterized Sheet (S : Set (Bool → KB) of allowed scalar actions) -/

abbrev mkSheet (S : Set (Bool → KB)) : Sheet where
  Ob := ObB
  El := ElB
  grp := inferInstance
  adm U :=
    (∃ s : Finset Dim, ∀ x ∈ U, ∀ d, d ∉ s → x.down d = 0) ∧
    (∀ X : ObB, ∀ x ∈ U, prB X x ∈ U) ∧
    (∀ a ∈ S, ∀ x ∈ U, splitSmul a x ∈ U)
  fiber := fiberB
  pr := prB
  arrows X Y :=
    { carrier := { f | (∀ x, f (prB X x) = f x) ∧ (∀ x, f x ∈ fiberB Y) ∧
                       (∀ a ∈ S, ∀ x, f (splitSmul a x) = splitSmul a (f x)) }
      zero_mem' := ⟨fun _ => rfl, fun _ _ _ => rfl, fun a _ _ => (splitSmul_zero a).symm⟩
      , add_mem' := fun {f g} hf hg =>
        ⟨fun x => by simp [hf.1 x, hg.1 x],
         fun x => (fiberB Y).add_mem (hf.2.1 x) (hg.2.1 x),
         fun a ha x => by simp [hf.2.2 a ha x, hg.2.2 a ha x, splitSmul_add]⟩
      neg_mem' := fun {f} hf =>
        ⟨fun x => by simp [hf.1 x],
         fun x => (fiberB Y).neg_mem (hf.2.1 x),
         fun a ha x => by
           change -f (splitSmul a x) = splitSmul a (-f x)
           rw [hf.2.2 a ha x, splitSmul_neg]⟩ }
  zero := ULift.up (fun _ => 0)
  plus X Y := ULift.up (addDim X.down Y.down)
  fst := fstB
  snd := sndB
  inl := inlB
  inr := inrB
  adm_bot :=
    ⟨⟨∅, fun x hx d _ => by rw [AddSubgroup.mem_bot.mp hx]; rfl⟩,
     fun X x hx => by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact zero_mem _,
     fun a _ x hx => by rw [AddSubgroup.mem_bot.mp hx, splitSmul_zero]; exact zero_mem _⟩
  adm_inf hu hv :=
    ⟨let ⟨s, hs⟩ := hu.1; ⟨s, fun x hx => hs x hx.1⟩,
     fun X x hx => ⟨hu.2.1 X x hx.1, hv.2.1 X x hx.2⟩,
     fun a ha x hx => ⟨hu.2.2 a ha x hx.1, hv.2.2 a ha x hx.2⟩⟩
  adm_sup {U V} hu hv := by
    obtain ⟨s1, hs1⟩ := hu.1
    obtain ⟨s2, hs2⟩ := hv.1
    refine ⟨⟨s1 ∪ s2, fun x hx d hd => ?_⟩, fun X x hx => ?_, fun a ha x hx => ?_⟩
    · obtain ⟨u, hu', v, hv', rfl⟩ := AddSubgroup.mem_sup.mp hx
      simp only [Finset.mem_union, not_or] at hd
      change u.down d + v.down d = 0
      rw [hs1 u hu' d hd.1, hs2 v hv' d hd.2, add_zero]
    · obtain ⟨u, hu', v, hv', rfl⟩ := AddSubgroup.mem_sup.mp hx
      rw [map_add]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hu.2.1 X u hu'))
        (AddSubgroup.mem_sup_right (hv.2.1 X v hv'))
    · obtain ⟨u, hu', v, hv', rfl⟩ := AddSubgroup.mem_sup.mp hx
      rw [splitSmul_add]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hu.2.2 a ha u hu'))
        (AddSubgroup.mem_sup_right (hv.2.2 a ha v hv'))
  adm_fiber X :=
    ⟨⟨{X.down}, fun x hx d hd => hx d (by simpa using hd)⟩,
     fun Y x hx => by
       by_cases h : Y = X
       · subst h; rw [prB_self Y hx]; exact hx
       · rw [prB_ne h hx]; exact zero_mem _,
     fun a _ x hx d hd => by
       rw [splitSmul_down, hx d hd, splitVec_zero]⟩
  pr_mem := prB_mem
  pr_self := prB_self
  pr_ne := prB_ne
  adm_closed hu := hu.2.1
  adm_finite {U} hu := by
    obtain ⟨s, hs⟩ := hu.1
    refine ⟨s.image ULift.up, fun x hx => ?_⟩
    apply ULift.ext; apply DFinsupp.ext; intro d
    have hsum : (∑ X ∈ s.image ULift.up, prB X x).down =
        ∑ X ∈ s.image ULift.up, (prB X x).down := by
      induction (s.image ULift.up) using Finset.induction_on with
      | empty => rfl
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat]
        exact congrArg ((prB a x).down + ·) ih
    rw [hsum, show (∑ X ∈ s.image ULift.up, (prB X x).down) d =
      ∑ X ∈ s.image ULift.up, (prB X x).down d from map_sum (DFinsupp.evalAddMonoidHom d) _ _,
      Finset.sum_image (fun _ _ _ _ h => congrArg ULift.down h)]
    by_cases hd : d ∈ s
    · rw [Finset.sum_eq_single d]
      · simp [prB, mkEl]
      · intro b _ hbd; exact DFinsupp.single_eq_of_ne (Ne.symm hbd)
      · intro h; exact absurd hd h
    · rw [hs x hx d hd]
      apply Finset.sum_eq_zero
      intro b hb
      exact DFinsupp.single_eq_of_ne (fun h => hd (h ▸ hb))
  src_rule hf := hf.1
  tgt_rule hf := hf.2.1
  adm_map {X Y f U} hf hu :=
    ⟨⟨{Y.down}, fun y hy d hd => by
       obtain ⟨x, _, rfl⟩ := hy
       exact hf.2.1 x d (by simpa using hd)⟩,
     fun Z y hy => by
       obtain ⟨x, hx, rfl⟩ := hy
       by_cases h : Z = Y
       · subst h; rw [prB_self Z (hf.2.1 x)]; exact ⟨x, hx, rfl⟩
       · rw [prB_ne h (hf.2.1 x)]; exact zero_mem _,
     fun a ha y hy => by
       obtain ⟨x, hx, rfl⟩ := hy
       exact ⟨splitSmul a x, hu.2.2 a ha x hx, hf.2.2 a ha x⟩⟩
  adm_comap {X Y f V} hf hv :=
    ⟨⟨{X.down}, fun x hx d hd => hx.1 d (by simpa using hd)⟩,
     fun Z x hx => by
       by_cases h : Z = X
       · subst h; rw [prB_self Z hx.1]; exact hx
       · rw [prB_ne h hx.1]; exact zero_mem _,
     fun a ha x hx => by
       refine ⟨fun d hd => ?_, ?_⟩
       · rw [splitSmul_down, hx.1 d hd, splitVec_zero]
       · change f (splitSmul a x) ∈ V; rw [hf.2.2 a ha x]; exact hv.2.2 a ha (f x) hx.2⟩
  id_rule X :=
    ⟨fun x => prB_self X (prB_mem X x),
     fun x => prB_mem X x,
     fun a _ x => prB_splitSmul X a x⟩
  comp_rule {X Y Z f g} hf hg :=
    ⟨fun x => by simp [hf.1 x],
     fun x => hg.2.1 (f x),
     fun a ha x => by simp [hf.2.2 a ha x, hg.2.2 a ha (f x)]⟩
  fiber_zero := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [AddSubgroup.mem_bot]
    apply ULift.ext; apply DFinsupp.ext; intro d
    by_cases h : d = fun _ => 0
    · subst h; funext k; cases k with | inl k => exact Fin.elim0 k | inr k => exact Fin.elim0 k
    · exact hx d h
  fst_rule X Y :=
    ⟨fun x => by apply ULift.ext; simp [fstB, mkVecHom, prB, mkEl],
     fun x d hd => mkEl_apply_ne hd _,
     fun a _ x => by
       change mkEl X.down (fstVec X.down Y.down ((splitSmul a x).down (addDim X.down Y.down))) =
         splitSmul a (mkEl X.down (fstVec X.down Y.down (x.down (addDim X.down Y.down))))
       rw [splitSmul_down, fstVec_split, mkEl_splitSmul]⟩
  snd_rule X Y :=
    ⟨fun x => by apply ULift.ext; simp [sndB, mkVecHom, prB, mkEl],
     fun x d hd => mkEl_apply_ne hd _,
     fun a _ x => by
       change mkEl Y.down (sndVec X.down Y.down ((splitSmul a x).down (addDim X.down Y.down))) =
         splitSmul a (mkEl Y.down (sndVec X.down Y.down (x.down (addDim X.down Y.down))))
       rw [splitSmul_down, sndVec_split, mkEl_splitSmul]⟩
  inl_rule X Y :=
    ⟨fun x => by apply ULift.ext; simp [inlB, mkVecHom, prB, mkEl],
     fun x d hd => mkEl_apply_ne hd _,
     fun a _ x => by
       change mkEl (addDim X.down Y.down) (inlVec X.down Y.down ((splitSmul a x).down X.down)) =
         splitSmul a (mkEl (addDim X.down Y.down) (inlVec X.down Y.down (x.down X.down)))
       rw [splitSmul_down, inlVec_split, mkEl_splitSmul]⟩
  inr_rule X Y :=
    ⟨fun x => by apply ULift.ext; simp [inrB, mkVecHom, prB, mkEl],
     fun x d hd => mkEl_apply_ne hd _,
     fun a _ x => by
       change mkEl (addDim X.down Y.down) (inrVec X.down Y.down ((splitSmul a x).down Y.down)) =
         splitSmul a (mkEl (addDim X.down Y.down) (inrVec X.down Y.down (x.down Y.down)))
       rw [splitSmul_down, inrVec_split, mkEl_splitSmul]⟩
  fst_pair := fstB_pair
  snd_pair := sndB_pair
  pair_fst_snd := pair_fst_sndB
  graph_rule X Y f hsrc htgt hadm := by
    refine ⟨hsrc, htgt, fun a ha x => ?_⟩
    have hmem : (inlB X Y + (inrB X Y).comp f) (prB X x) ∈
        (fiberB X).map (inlB X Y + (inrB X Y).comp f) :=
      ⟨prB X x, prB_mem X x, rfl⟩
    obtain ⟨z, hz, heq⟩ := hadm.2.2 a ha _ hmem
    have hlin_fst : ∀ u, fstB X Y (splitSmul a u) = splitSmul a (fstB X Y u) := fun u => by
      change mkEl X.down (fstVec X.down Y.down ((splitSmul a u).down _)) =
        splitSmul a (mkEl X.down (fstVec X.down Y.down (u.down _)))
      rw [splitSmul_down, fstVec_split, mkEl_splitSmul]
    have hlin_snd : ∀ u, sndB X Y (splitSmul a u) = splitSmul a (sndB X Y u) := fun u => by
      change mkEl Y.down (sndVec X.down Y.down ((splitSmul a u).down _)) =
        splitSmul a (mkEl Y.down (sndVec X.down Y.down (u.down _)))
      rw [splitSmul_down, sndVec_split, mkEl_splitSmul]
    have hfst : z = splitSmul a (prB X x) := by
      have h1 := congrArg (fstB X Y) heq
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at h1
      rw [hlin_fst, fstB_pair, fstB_pair, prB_self X hz, prB_self X (prB_mem X x)] at h1
      exact h1
    have hsnd : f z = splitSmul a (f (prB X x)) := by
      have h2 := congrArg (sndB X Y) heq
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at h2
      rw [hlin_snd, sndB_pair, sndB_pair, prB_self Y (htgt z), prB_self Y (htgt (prB X x))] at h2
      exact h2
    calc f (splitSmul a x)
        = f (prB X (splitSmul a x)) := (hsrc _).symm
      _ = f (splitSmul a (prB X x)) := by rw [prB_splitSmul]
      _ = f z := by rw [hfst]
      _ = splitSmul a (f (prB X x)) := hsnd
      _ = splitSmul a (f x) := by rw [hsrc x]

/-! ## 5. Concrete sheets C (split) and D (full) -/

abbrev Ssplit : Set (Bool → KB) := Set.univ
abbrev Sfull : Set (Bool → KB) := Set.range (fun c : KB => fun _ : Bool => c)

abbrev CSheet : Sheet := mkSheet Ssplit
abbrev DSheet : Sheet := mkSheet Sfull

lemma Sfull_sub_Ssplit : Sfull ⊆ Ssplit := fun _ _ => Set.mem_univ _

/-! ## 6. Shared slice, Length, and Ranked for any S containing constants -/

section LengthRanked

variable (S : Set (Bool → KB)) (hconst : ∀ c : KB, (fun _ : Bool => c) ∈ S)

def sliceOf (U : (mkSheet S).Cut) (d : Dim) : Submodule KB (Idx d → KB) :=
  { carrier := { v | mkEl d v ∈ U.sg }
    zero_mem' := by change mkEl d 0 ∈ U.sg; rw [mkEl_zero]; exact U.sg.zero_mem
    , add_mem' := fun {u v} hu hv => by change mkEl d (u + v) ∈ U.sg; rw [mkEl_add]; exact U.sg.add_mem hu hv
    , smul_mem' := fun c v hv => by
        change mkEl d (c • v) ∈ U.sg
        rw [← splitVec_const, mkEl_splitSmul]
        exact U.adm.2.2 (fun _ => c) (hconst c) _ hv }

lemma sliceOf_inf (U V : (mkSheet S).Cut) (d : Dim) :
    sliceOf S hconst (U ⊓ V) d = sliceOf S hconst U d ⊓ sliceOf S hconst V d := rfl

lemma sliceOf_sup (U V : (mkSheet S).Cut) (d : Dim) :
    sliceOf S hconst (U ⊔ V) d = sliceOf S hconst U d ⊔ sliceOf S hconst V d := by
  ext v
  simp only [sliceOf, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_sup]
  constructor
  · intro hv
    obtain ⟨u, hu, w, hw, heq⟩ := AddSubgroup.mem_sup.mp hv
    refine ⟨u.down d, U.adm.2.1 (ULift.up d) u hu, w.down d, V.adm.2.1 (ULift.up d) w hw, ?_⟩
    have h1 := congrArg (fun z : ElB => z.down d) heq
    simpa [mkEl] using h1
  · rintro ⟨u, hu, w, hw, rfl⟩
    rw [mkEl_add]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hu) (AddSubgroup.mem_sup_right hw)

def arrLinOf (f : (mkSheet S).Arr) :
    (Idx f.src.down → KB) →ₗ[KB] (Idx f.tgt.down → KB) where
  toFun v := (f (mkEl f.src.down v)).down f.tgt.down
  map_add' x y := by
    have h1 : f.run (mkEl f.src.down (x + y)) =
        f.run (mkEl f.src.down x) + f.run (mkEl f.src.down y) := by
      rw [mkEl_add]; exact f.run.map_add _ _
    exact congrArg (fun z : ElB => z.down f.tgt.down) h1
  map_smul' c x := by
    have h1 : f.run (mkEl f.src.down (c • x)) =
        splitSmul (fun _ => c) (f.run (mkEl f.src.down x)) := by
      rw [← splitVec_const, mkEl_splitSmul]
      exact f.good.2.2 (fun _ => c) (hconst c) _
    have h2 : (f.run (mkEl f.src.down (c • x))).down f.tgt.down =
        (splitSmul (fun _ => c) (f.run (mkEl f.src.down x))).down f.tgt.down :=
      congrArg (fun z : ElB => z.down f.tgt.down) h1
    rw [splitSmul_down, splitVec_const] at h2
    exact h2

lemma sliceOf_map (f : (mkSheet S).Arr) {U : (mkSheet S).Cut} (_hu : U ≤ f.src.full) :
    sliceOf S hconst (f.map U) f.tgt.down =
      Submodule.map (arrLinOf S hconst f) (sliceOf S hconst U f.src.down) := by
  ext w
  simp only [sliceOf, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, heq⟩
    refine ⟨x.down f.src.down, U.adm.2.1 f.src x hx, ?_⟩
    have h1 : f (prB f.src x) = f x := f.good.1 x
    have h2 := congrArg (fun z : ElB => z.down f.tgt.down) (h1.trans heq)
    simpa [arrLinOf, prB, mkEl] using h2
  · rintro ⟨v, hv, rfl⟩
    refine ⟨mkEl f.src.down v, hv, ?_⟩
    exact (prB_self f.tgt (f.good.2.1 (mkEl f.src.down v))).symm

lemma sliceOf_inf_ker (f : (mkSheet S).Arr) {U : (mkSheet S).Cut}
    (_hu : U ≤ f.src.full) :
    sliceOf S hconst (U ⊓ f.ker) f.src.down =
      sliceOf S hconst U f.src.down ⊓ LinearMap.ker (arrLinOf S hconst f) := by
  ext v
  simp only [sliceOf, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hv, hker⟩
    refine ⟨hv, ?_⟩
    have h0 : f.run (mkEl f.src.down v) = 0 := AddSubgroup.mem_bot.mp hker.2
    change (f.run (mkEl f.src.down v)).down f.tgt.down = 0
    rw [h0]; rfl
  · rintro ⟨hv, h0⟩
    refine ⟨hv, fun d hd => mkEl_apply_ne hd v, ?_⟩
    have hpr : prB f.tgt (f.run (mkEl f.src.down v)) = f.run (mkEl f.src.down v) :=
      prB_self f.tgt (f.good.2.1 (mkEl f.src.down v))
    change f.run (mkEl f.src.down v) = 0
    rw [← hpr]
    change mkEl f.tgt.down (arrLinOf S hconst f v) = 0
    rw [h0]; exact mkEl_zero f.tgt.down

lemma sliceOf_eq_bot_of_out {U : (mkSheet S).Cut} {d : Dim}
    (h : ∀ x ∈ U.sg, x.down d = 0) : sliceOf S hconst U d = ⊥ := by
  ext v
  simp only [sliceOf, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_bot]
  constructor
  · intro hv
    have := h (mkEl d v) hv
    rwa [mkEl_apply_same] at this
  · rintro rfl; rw [mkEl_zero]; exact U.sg.zero_mem

def evalOf (U : (mkSheet S).Cut) : ℝ :=
  (1 / 2 : ℝ) * ∑ d ∈ U.adm.1.choose, (Module.finrank KB ↥(sliceOf S hconst U d) : ℝ)

lemma evalOf_eq_sum {U : (mkSheet S).Cut} (s : Finset Dim)
    (hs : ∀ x ∈ U.sg, ∀ d, d ∉ s → x.down d = 0) :
    evalOf S hconst U = (1 / 2 : ℝ) * ∑ d ∈ s, (Module.finrank KB ↥(sliceOf S hconst U d) : ℝ) := by
  unfold evalOf
  congr 1
  let s0 := U.adm.1.choose
  have hs0 := U.adm.1.choose_spec
  have h1 : ∑ d ∈ s0, (Module.finrank KB ↥(sliceOf S hconst U d) : ℝ) =
      ∑ d ∈ s0 ∪ s, (Module.finrank KB ↥(sliceOf S hconst U d) : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_
    rw [sliceOf_eq_bot_of_out S hconst (fun x hx => hs0 x hx d hd), finrank_bot, Nat.cast_zero]
  have h2 : ∑ d ∈ s, (Module.finrank KB ↥(sliceOf S hconst U d) : ℝ) =
      ∑ d ∈ s0 ∪ s, (Module.finrank KB ↥(sliceOf S hconst U d) : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_
    rw [sliceOf_eq_bot_of_out S hconst (fun x hx => hs x hx d hd), finrank_bot, Nat.cast_zero]
  exact h1.trans h2.symm

lemma evalOf_single {X : (mkSheet S).Ob} {U : (mkSheet S).Cut} (hu : U ≤ X.full) :
    evalOf S hconst U = (1 / 2 : ℝ) * (Module.finrank KB ↥(sliceOf S hconst U X.down) : ℝ) := by
  rw [evalOf_eq_sum S hconst {X.down} (fun x hx d hd => hu hx d (by simpa using hd)),
    Finset.sum_singleton]

def chargeOf : (mkSheet S).Charge where
  eval := evalOf S hconst
  zero := by
    rw [evalOf_eq_sum S hconst ∅ (fun x hx d _ => by rw [AddSubgroup.mem_bot.mp hx]; rfl),
      Finset.sum_empty, mul_zero]
  val U V := by
    let s := U.adm.1.choose ∪ V.adm.1.choose
    have hU : ∀ x ∈ U.sg, ∀ d, d ∉ s → x.down d = 0 := fun x hx d hd =>
      U.adm.1.choose_spec x hx d (fun h => hd (Finset.mem_union_left _ h))
    have hV : ∀ x ∈ V.sg, ∀ d, d ∉ s → x.down d = 0 := fun x hx d hd =>
      V.adm.1.choose_spec x hx d (fun h => hd (Finset.mem_union_right _ h))
    have hInf : ∀ x ∈ (U ⊓ V).sg, ∀ d, d ∉ s → x.down d = 0 := fun x hx d hd => hU x hx.1 d hd
    have hSup : ∀ x ∈ (U ⊔ V).sg, ∀ d, d ∉ s → x.down d = 0 := fun x hx d hd => by
      obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
      change u.down d + v.down d = 0
      rw [hU u hu d hd, hV v hv d hd, add_zero]
    rw [evalOf_eq_sum S hconst s hInf, evalOf_eq_sum S hconst s hSup,
      evalOf_eq_sum S hconst s hU, evalOf_eq_sum S hconst s hV]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sliceOf_inf, sliceOf_sup]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (sliceOf S hconst U d) (sliceOf S hconst V d)
    have hR : ((Module.finrank KB ↥(sliceOf S hconst U d ⊔ sliceOf S hconst V d) : ℕ) : ℝ) +
        ((Module.finrank KB ↥(sliceOf S hconst U d ⊓ sliceOf S hconst V d) : ℕ) : ℝ) =
        (Module.finrank KB ↥(sliceOf S hconst U d) : ℝ) +
        (Module.finrank KB ↥(sliceOf S hconst V d) : ℝ) := by exact_mod_cast h
    linarith
  map f U hu := by
    rw [evalOf_single S hconst (f.map_le_full U),
      evalOf_single S hconst (inf_le_left.trans hu),
      evalOf_single S hconst hu,
      sliceOf_map S hconst f hu, sliceOf_inf_ker S hconst f hu]
    let g := (arrLinOf S hconst f).domRestrict (sliceOf S hconst U f.src.down)
    have hrg : LinearMap.range g =
        Submodule.map (arrLinOf S hconst f) (sliceOf S hconst U f.src.down) := by
      ext w; simp [g, Submodule.mem_map]
    have hker : Module.finrank KB (LinearMap.ker g) =
        Module.finrank KB ↥(sliceOf S hconst U f.src.down ⊓ LinearMap.ker (arrLinOf S hconst f)) := by
      let e : LinearMap.ker g ≃ₗ[KB]
          ↥(sliceOf S hconst U f.src.down ⊓ LinearMap.ker (arrLinOf S hconst f)) :=
        { toFun := fun ⟨⟨v, hv⟩, hk⟩ => ⟨v, hv, hk⟩
          invFun := fun ⟨v, hv, hk⟩ => ⟨⟨v, hv⟩, hk⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [hrg, hker] at hrn
    have hR : (Module.finrank KB ↥(Submodule.map (arrLinOf S hconst f) (sliceOf S hconst U f.src.down)) : ℝ) +
        (Module.finrank KB ↥(sliceOf S hconst U f.src.down ⊓ LinearMap.ker (arrLinOf S hconst f)) : ℝ) =
        (Module.finrank KB ↥(sliceOf S hconst U f.src.down) : ℝ) := by exact_mod_cast hrn
    linarith

abbrev lengthOf : (mkSheet S).Length where
  toCharge := chargeOf S hconst
  mono U V huv := by
    let s := V.adm.1.choose
    have hV := V.adm.1.choose_spec
    have hU : ∀ x ∈ U.sg, ∀ d, d ∉ s → x.down d = 0 := fun x hx => hV x (huv hx)
    change evalOf S hconst U ≤ evalOf S hconst V
    rw [evalOf_eq_sum S hconst s hU, evalOf_eq_sum S hconst s hV]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by norm_num)
    exact_mod_cast Submodule.finrank_mono (show sliceOf S hconst U d ≤ sliceOf S hconst V d from
      fun v hv => huv hv)

def rankedOf : @Sheet.Ranked (mkSheet S) (lengthOf S hconst) := by
  let _ : (mkSheet S).Length := lengthOf S hconst
  refine ⟨fun U V hlt => by
    have hle : U ≤ V := hlt.le
    let s := V.adm.1.choose
    have hV := V.adm.1.choose_spec
    have hU : ∀ x ∈ U.sg, ∀ d, d ∉ s → x.down d = 0 := fun x hx => hV x (hle hx)
    change evalOf S hconst U < evalOf S hconst V
    rw [evalOf_eq_sum S hconst s hU, evalOf_eq_sum S hconst s hV]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    have hne : U.sg ≠ V.sg := fun h => hlt.ne (Cut.sg_injective h)
    have hex : ∃ x, x ∈ V.sg ∧ x ∉ U.sg := by
      by_contra h
      push Not at h
      exact hne (le_antisymm hle h)
    obtain ⟨x, hxV, hxU⟩ := hex
    have hxd : ∃ d ∈ s, mkEl d (x.down d) ∉ U.sg := by
      by_contra hall
      push Not at hall
      apply hxU
      have hdecomp : x = ∑ d ∈ s, mkEl d (x.down d) := by
        apply ULift.ext; apply DFinsupp.ext; intro d
        have hsum : (∑ e ∈ s, mkEl e (x.down e)).down = ∑ e ∈ s, (mkEl e (x.down e)).down := by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.sum_insert hat]
            exact congrArg ((mkEl a (x.down a)).down + ·) ih
        rw [hsum, show (∑ e ∈ s, (mkEl e (x.down e)).down) d =
          ∑ e ∈ s, (mkEl e (x.down e)).down d from map_sum (DFinsupp.evalAddMonoidHom d) _ _]
        by_cases hd : d ∈ s
        · rw [Finset.sum_eq_single d]
          · exact (mkEl_apply_same d (x.down d)).symm
          · intro b _ hbd; exact mkEl_apply_ne (Ne.symm hbd) _
          · intro h; exact absurd hd h
        · rw [hV x hxV d hd]
          symm; apply Finset.sum_eq_zero; intro b hb
          exact mkEl_apply_ne (fun (h : d = b) => hd (h.symm ▸ hb)) _
      rw [hdecomp]
      exact U.sg.sum_mem hall
    obtain ⟨d0, hd0, hnot⟩ := hxd
    refine Finset.sum_lt_sum (fun d _ => ?_) ⟨d0, hd0, ?_⟩
    · exact_mod_cast Submodule.finrank_mono (show sliceOf S hconst U d ≤ sliceOf S hconst V d from
        fun v hv => hle hv)
    · have hmemV : x.down d0 ∈ sliceOf S hconst V d0 := V.adm.2.1 (ULift.up d0) x hxV
      have hlt_sub : sliceOf S hconst U d0 < sliceOf S hconst V d0 :=
        lt_of_le_of_ne (fun v hv => hle hv) (fun h => hnot (show x.down d0 ∈ sliceOf S hconst U d0 from h.symm ▸ hmemV))
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt hlt_sub⟩

lemma rkOf (X : (mkSheet S).Ob) :
    @Sheet.Ob.rk (mkSheet S) (lengthOf S hconst) X =
      (1 / 2 : ℝ) * ((X.down false + X.down true : ℕ) : ℝ) := by
  change evalOf S hconst X.full = _
  rw [evalOf_single S hconst le_rfl]
  have htop : sliceOf S hconst X.full X.down = ⊤ := by
    ext v
    simp only [sliceOf, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
    exact fun d hd => mkEl_apply_ne hd v
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

end LengthRanked

lemma hconstC : ∀ c : KB, (fun _ => c) ∈ Ssplit := fun _ => Set.mem_univ _
lemma hconstD : ∀ c : KB, (fun _ => c) ∈ Sfull := fun c => ⟨c, rfl⟩

lemma mkEl_mem_fiber (d : Dim) (v : Idx d → KB) : mkEl d v ∈ fiberB (ULift.up d) :=
  fun _ he => mkEl_apply_ne he v

instance instLengthC : CSheet.Length := lengthOf Ssplit hconstC
instance instRankedC : CSheet.Ranked := rankedOf Ssplit hconstC
instance instLengthD : DSheet.Length := lengthOf Sfull hconstD
instance instRankedD : DSheet.Ranked := rankedOf Sfull hconstD

/-! ## 7. Abelian structure (Reg + Coker) on CSheet and DSheet -/

def sliceComp (U : CSheet.Cut) (d : Dim) (b : Bool) : Submodule KB (Fin (d b) → KB) :=
  { carrier := { v | match b with
      | false => mkEl d (Sum.elim v (0 : Fin (d true) → KB)) ∈ U.sg
      | true => mkEl d (Sum.elim (0 : Fin (d false) → KB) v) ∈ U.sg }
    zero_mem' := by
      cases b
      · change mkEl d (Sum.elim (0 : Fin (d false) → KB) (0 : Fin (d true) → KB)) ∈ U.sg
        have h : Sum.elim (0 : Fin (d false) → KB) (0 : Fin (d true) → KB) = 0 := by
          funext k; cases k <;> rfl
        rw [h, mkEl_zero]; exact U.sg.zero_mem
      · change mkEl d (Sum.elim (0 : Fin (d false) → KB) (0 : Fin (d true) → KB)) ∈ U.sg
        have h : Sum.elim (0 : Fin (d false) → KB) (0 : Fin (d true) → KB) = 0 := by
          funext k; cases k <;> rfl
        rw [h, mkEl_zero]; exact U.sg.zero_mem
    , add_mem' := fun {u v} hu hv => by
      cases b
      · change mkEl d (Sum.elim (u + v) (0 : Fin (d true) → KB)) ∈ U.sg
        have h : Sum.elim (u + v) (0 : Fin (d true) → KB) =
            Sum.elim u (0 : Fin (d true) → KB) + Sum.elim v (0 : Fin (d true) → KB) := by
          funext k; cases k <;> simp
        rw [h, mkEl_add]; exact U.sg.add_mem hu hv
      · change mkEl d (Sum.elim (0 : Fin (d false) → KB) (u + v)) ∈ U.sg
        have h : Sum.elim (0 : Fin (d false) → KB) (u + v) =
            Sum.elim (0 : Fin (d false) → KB) u + Sum.elim (0 : Fin (d false) → KB) v := by
          funext k; cases k <;> simp
        rw [h, mkEl_add]; exact U.sg.add_mem hu hv
    , smul_mem' := fun c v hv => by
      cases b
      · change mkEl d (Sum.elim (c • v) (0 : Fin (d true) → KB)) ∈ U.sg
        have h : Sum.elim (c • v) (0 : Fin (d true) → KB) =
            splitVec d (fun _ => c) (Sum.elim v (0 : Fin (d true) → KB)) := by
          funext k; cases k <;> simp [splitVec]
        rw [h, mkEl_splitSmul]; exact U.adm.2.2 _ (Set.mem_univ _) _ hv
      · change mkEl d (Sum.elim (0 : Fin (d false) → KB) (c • v)) ∈ U.sg
        have h : Sum.elim (0 : Fin (d false) → KB) (c • v) =
            splitVec d (fun _ => c) (Sum.elim (0 : Fin (d false) → KB) v) := by
          funext k; cases k <;> simp [splitVec]
        rw [h, mkEl_splitSmul]; exact U.adm.2.2 _ (Set.mem_univ _) _ hv }

lemma mem_CSheet_iff {U : CSheet.Cut} {d : Dim} (v : Idx d → KB) :
    mkEl d v ∈ U.sg ↔
      (v ∘ Sum.inl) ∈ sliceComp U d false ∧ (v ∘ Sum.inr) ∈ sliceComp U d true := by
  constructor
  · intro hv
    constructor
    · have h1 : Sum.elim (v ∘ Sum.inl) (0 : Fin (d true) → KB) =
          splitVec d (fun b => if b then 0 else 1) v := by
        funext k; cases k <;> simp [splitVec]
      change mkEl d (Sum.elim (v ∘ Sum.inl) (0 : Fin (d true) → KB)) ∈ U.sg
      rw [h1, mkEl_splitSmul]; exact U.adm.2.2 _ (Set.mem_univ _) _ hv
    · have h2 : Sum.elim (0 : Fin (d false) → KB) (v ∘ Sum.inr) =
          splitVec d (fun b => if b then 1 else 0) v := by
        funext k; cases k <;> simp [splitVec]
      change mkEl d (Sum.elim (0 : Fin (d false) → KB) (v ∘ Sum.inr)) ∈ U.sg
      rw [h2, mkEl_splitSmul]; exact U.adm.2.2 _ (Set.mem_univ _) _ hv
  · rintro ⟨hf, ht⟩
    have hv : v = Sum.elim (v ∘ Sum.inl) (0 : Fin (d true) → KB) +
        Sum.elim (0 : Fin (d false) → KB) (v ∘ Sum.inr) := by
      funext k; cases k <;> simp
    rw [hv, mkEl_add]
    exact U.sg.add_mem hf ht

def mkSplitArr (d e : Dim)
    (φf : (Fin (d false) → KB) →ₗ[KB] (Fin (e false) → KB))
    (φt : (Fin (d true) → KB) →ₗ[KB] (Fin (e true) → KB)) : CSheet.Arr where
  src := ULift.up d
  tgt := ULift.up e
  run := mkVecHom d e
    { toFun := fun v => Sum.elim (φf (v ∘ Sum.inl)) (φt (v ∘ Sum.inr))
      map_zero' := by funext k; cases k <;> simp
      map_add' := fun x y => by
        funext k; cases k with
        | inl i => exact congrFun (φf.map_add (x ∘ Sum.inl) (y ∘ Sum.inl)) i
        | inr j => exact congrFun (φt.map_add (x ∘ Sum.inr) (y ∘ Sum.inr)) j }
  good :=
    ⟨fun x => by apply ULift.ext; simp [mkVecHom, prB, mkEl],
     fun x _ hd => mkEl_apply_ne hd _,
     fun a _ x => by
       change mkEl e (Sum.elim (φf ((splitSmul a x).down d ∘ Sum.inl))
         (φt ((splitSmul a x).down d ∘ Sum.inr))) =
         splitSmul a (mkEl e (Sum.elim (φf (x.down d ∘ Sum.inl)) (φt (x.down d ∘ Sum.inr))))
       rw [← mkEl_splitSmul]
       congr 1; funext k; cases k with
       | inl i =>
         have h1 : (splitSmul a x).down d ∘ Sum.inl = a false • (x.down d ∘ Sum.inl) := by
           funext r; rw [Function.comp_apply, splitSmul_down]; rfl
         rw [h1, map_smul]; rfl
       | inr j =>
         have h2 : (splitSmul a x).down d ∘ Sum.inr = a true • (x.down d ∘ Sum.inr) := by
           funext r; rw [Function.comp_apply, splitSmul_down]; rfl
         rw [h2, map_smul]; rfl⟩

lemma mkSplitArr_apply (d e : Dim)
    (φf : (Fin (d false) → KB) →ₗ[KB] (Fin (e false) → KB))
    (φt : (Fin (d true) → KB) →ₗ[KB] (Fin (e true) → KB)) (x : ElB) :
    (mkSplitArr d e φf φt) x =
      mkEl e (Sum.elim (φf (x.down d ∘ Sum.inl)) (φt (x.down d ∘ Sum.inr))) := rfl

instance instRegC : CSheet.Reg where
  incl X U _ :=
    let kf := Module.finrank KB (sliceComp U X.down false)
    let kt := Module.finrank KB (sliceComp U X.down true)
    let ef : (Fin kf → KB) ≃ₗ[KB] sliceComp U X.down false :=
      (Module.finBasis KB (sliceComp U X.down false)).equivFun.symm
    let et : (Fin kt → KB) ≃ₗ[KB] sliceComp U X.down true :=
      (Module.finBasis KB (sliceComp U X.down true)).equivFun.symm
    mkSplitArr (fun b => if b then kt else kf) X.down
      ((sliceComp U X.down false).subtype.comp ef.toLinearMap)
      ((sliceComp U X.down true).subtype.comp et.toLinearMap)
  incl_tgt _ _ _ := rfl
  incl_mono X U _ := by
    let kf := Module.finrank KB (sliceComp U X.down false)
    let kt := Module.finrank KB (sliceComp U X.down true)
    let d0 : Dim := fun b => if b then kt else kf
    let ef : (Fin kf → KB) ≃ₗ[KB] sliceComp U X.down false :=
      (Module.finBasis KB (sliceComp U X.down false)).equivFun.symm
    let et : (Fin kt → KB) ≃ₗ[KB] sliceComp U X.down true :=
      (Module.finBasis KB (sliceComp U X.down true)).equivFun.symm
    apply Cut.sg_injective; ext x
    change (x ∈ fiberB (ULift.up d0) ∧
      mkEl X.down (Sum.elim ((ef (x.down d0 ∘ Sum.inl) : Fin (X.down false) → KB))
        ((et (x.down d0 ∘ Sum.inr) : Fin (X.down true) → KB))) = 0) ↔ x = 0
    constructor
    · rintro ⟨hx, hfx⟩
      have h0 : Sum.elim ((ef (x.down d0 ∘ Sum.inl) : Fin (X.down false) → KB))
          ((et (x.down d0 ∘ Sum.inr) : Fin (X.down true) → KB)) = 0 := by
        have := congrArg (fun z : ElB => z.down X.down) hfx
        rwa [mkEl_apply_same] at this
      have hf0 : x.down d0 ∘ Sum.inl = 0 := by
        apply ef.injective
        rw [map_zero]; apply Subtype.ext; funext i; exact congrFun h0 (.inl i)
      have ht0 : x.down d0 ∘ Sum.inr = 0 := by
        apply et.injective
        rw [map_zero]; apply Subtype.ext; funext j; exact congrFun h0 (.inr j)
      have hx0 : x.down d0 = 0 := by
        funext k; cases k with
        | inl i => exact congrFun hf0 i
        | inr j => exact congrFun ht0 j
      rw [← prB_self (ULift.up d0) hx]
      change mkEl d0 (x.down d0) = 0
      rw [hx0, mkEl_zero]
    · rintro rfl
      refine ⟨zero_mem _, ?_⟩
      have hf0 : (0 : ElB).down d0 ∘ Sum.inl = 0 := rfl
      have ht0 : (0 : ElB).down d0 ∘ Sum.inr = 0 := rfl
      rw [hf0, ht0, map_zero, map_zero]
      simp only [ZeroMemClass.coe_zero]
      have hs : Sum.elim (0 : Fin (X.down false) → KB) (0 : Fin (X.down true) → KB) = 0 := by
        funext k; cases k <;> rfl
      rw [hs, mkEl_zero]
  incl_im X U hu := by
    let kf := Module.finrank KB (sliceComp U X.down false)
    let kt := Module.finrank KB (sliceComp U X.down true)
    let d0 : Dim := fun b => if b then kt else kf
    let ef : (Fin kf → KB) ≃ₗ[KB] sliceComp U X.down false :=
      (Module.finBasis KB (sliceComp U X.down false)).equivFun.symm
    let et : (Fin kt → KB) ≃ₗ[KB] sliceComp U X.down true :=
      (Module.finBasis KB (sliceComp U X.down true)).equivFun.symm
    apply Cut.sg_injective; ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      change mkEl X.down _ ∈ U.sg
      rw [mem_CSheet_iff]
      exact ⟨(ef (x.down d0 ∘ Sum.inl)).2, (et (x.down d0 ∘ Sum.inr)).2⟩
    · intro hy
      have hyX : y ∈ fiberB X := hu hy
      have hy_eq : y = mkEl X.down (y.down X.down) := (prB_self X hyX).symm
      rw [hy_eq] at hy
      obtain ⟨hyf, hyt⟩ := (mem_CSheet_iff (y.down X.down)).mp hy
      let bf : Fin kf → KB := ef.symm ⟨_, hyf⟩
      let bt : Fin kt → KB := et.symm ⟨_, hyt⟩
      refine ⟨mkEl d0 (Sum.elim bf bt), mkEl_mem_fiber d0 _, ?_⟩
      change mkEl X.down (Sum.elim ((ef ((mkEl d0 (Sum.elim bf bt)).down d0 ∘ Sum.inl)) : Fin (X.down false) → KB)
        ((et ((mkEl d0 (Sum.elim bf bt)).down d0 ∘ Sum.inr)) : Fin (X.down true) → KB)) = y
      rw [hy_eq]
      congr 1; funext k; cases k with
      | inl i =>
        have h1 : (mkEl d0 (Sum.elim bf bt)).down d0 ∘ Sum.inl = bf := by
          funext r; rw [Function.comp_apply, mkEl_apply_same]; rfl
        rw [h1, LinearEquiv.apply_symm_apply]; rfl
      | inr j =>
        have h2 : (mkEl d0 (Sum.elim bf bt)).down d0 ∘ Sum.inr = bt := by
          funext r; rw [Function.comp_apply, mkEl_apply_same]; rfl
        rw [h2, LinearEquiv.apply_symm_apply]; rfl

instance instCokerC : CSheet.Coker where
  proj X U _ :=
    let qf := Module.finrank KB ((Fin (X.down false) → KB) ⧸ sliceComp U X.down false)
    let qt := Module.finrank KB ((Fin (X.down true) → KB) ⧸ sliceComp U X.down true)
    let ef := (Module.finBasis KB ((Fin (X.down false) → KB) ⧸ sliceComp U X.down false)).equivFun
    let et := (Module.finBasis KB ((Fin (X.down true) → KB) ⧸ sliceComp U X.down true)).equivFun
    mkSplitArr X.down (fun b => if b then qt else qf)
      (ef.toLinearMap.comp (sliceComp U X.down false).mkQ)
      (et.toLinearMap.comp (sliceComp U X.down true).mkQ)
  proj_src _ _ _ := rfl
  proj_epi X U _ := by
    let qf := Module.finrank KB ((Fin (X.down false) → KB) ⧸ sliceComp U X.down false)
    let qt := Module.finrank KB ((Fin (X.down true) → KB) ⧸ sliceComp U X.down true)
    let d1 : Dim := fun b => if b then qt else qf
    let ef := (Module.finBasis KB ((Fin (X.down false) → KB) ⧸ sliceComp U X.down false)).equivFun
    let et := (Module.finBasis KB ((Fin (X.down true) → KB) ⧸ sliceComp U X.down true)).equivFun
    apply Cut.sg_injective; ext y
    constructor
    · rintro ⟨x, _, rfl⟩; exact fun d hd => mkEl_apply_ne hd _
    · intro hy
      have hy_eq : y = mkEl d1 (y.down d1) := (prB_self (ULift.up d1) hy).symm
      obtain ⟨vf, hvf⟩ := Submodule.mkQ_surjective (sliceComp U X.down false) (ef.symm (y.down d1 ∘ Sum.inl))
      obtain ⟨vt, hvt⟩ := Submodule.mkQ_surjective (sliceComp U X.down true) (et.symm (y.down d1 ∘ Sum.inr))
      refine ⟨mkEl X.down (Sum.elim vf vt), mkEl_mem_fiber X.down _, ?_⟩
      change mkEl d1 (Sum.elim (ef ((sliceComp U X.down false).mkQ ((mkEl X.down (Sum.elim vf vt)).down X.down ∘ Sum.inl)))
        (et ((sliceComp U X.down true).mkQ ((mkEl X.down (Sum.elim vf vt)).down X.down ∘ Sum.inr)))) = y
      rw [hy_eq]; congr 1; funext k; cases k with
      | inl i =>
        have h1 : (mkEl X.down (Sum.elim vf vt)).down X.down ∘ Sum.inl = vf := by
          funext r; rw [Function.comp_apply, mkEl_apply_same]; rfl
        rw [h1, hvf, LinearEquiv.apply_symm_apply]; rfl
      | inr j =>
        have h2 : (mkEl X.down (Sum.elim vf vt)).down X.down ∘ Sum.inr = vt := by
          funext r; rw [Function.comp_apply, mkEl_apply_same]; rfl
        rw [h2, hvt, LinearEquiv.apply_symm_apply]; rfl
  proj_ker X U hu := by
    let qf := Module.finrank KB ((Fin (X.down false) → KB) ⧸ sliceComp U X.down false)
    let qt := Module.finrank KB ((Fin (X.down true) → KB) ⧸ sliceComp U X.down true)
    let d1 : Dim := fun b => if b then qt else qf
    let ef := (Module.finBasis KB ((Fin (X.down false) → KB) ⧸ sliceComp U X.down false)).equivFun
    let et := (Module.finBasis KB ((Fin (X.down true) → KB) ⧸ sliceComp U X.down true)).equivFun
    apply Cut.sg_injective; ext x
    change (x ∈ fiberB X ∧
      mkEl d1 (Sum.elim (ef ((sliceComp U X.down false).mkQ (x.down X.down ∘ Sum.inl)))
        (et ((sliceComp U X.down true).mkQ (x.down X.down ∘ Sum.inr)))) = 0) ↔ x ∈ U.sg
    constructor
    · rintro ⟨hx, hfx⟩
      have hx_eq : x = mkEl X.down (x.down X.down) := (prB_self X hx).symm
      rw [hx_eq, mem_CSheet_iff]
      have h0 : Sum.elim (ef ((sliceComp U X.down false).mkQ (x.down X.down ∘ Sum.inl)))
          (et ((sliceComp U X.down true).mkQ (x.down X.down ∘ Sum.inr))) = 0 := by
        have := congrArg (fun z : ElB => z.down d1) hfx
        rwa [mkEl_apply_same] at this
      constructor
      · have hq : (sliceComp U X.down false).mkQ (x.down X.down ∘ Sum.inl) = 0 := by
          apply ef.injective; rw [map_zero]; funext i; exact congrFun h0 (.inl i)
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      · have hq : (sliceComp U X.down true).mkQ (x.down X.down ∘ Sum.inr) = 0 := by
          apply et.injective; rw [map_zero]; funext j; exact congrFun h0 (.inr j)
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
    · intro hx
      have hxX : x ∈ fiberB X := hu hx
      refine ⟨hxX, ?_⟩
      have hx_eq : x = mkEl X.down (x.down X.down) := (prB_self X hxX).symm
      rw [hx_eq] at hx
      obtain ⟨hxf, hxt⟩ := (mem_CSheet_iff (x.down X.down)).mp hx
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hxf, (Submodule.Quotient.mk_eq_zero _).mpr hxt,
        map_zero, map_zero]
      have h0 : Sum.elim (0 : Fin qf → KB) (0 : Fin qt → KB) = 0 := by funext k; cases k <;> rfl
      rw [h0, mkEl_zero]

instance instAbC : CSheet.Ab where

def mkFullArr (d e : Dim) (φ : (Idx d → KB) →ₗ[KB] (Idx e → KB)) : DSheet.Arr where
  src := ULift.up d
  tgt := ULift.up e
  run := mkVecHom d e φ.toAddMonoidHom
  good :=
    ⟨fun x => by apply ULift.ext; simp [mkVecHom, prB, mkEl],
     fun x _ hd => mkEl_apply_ne hd _,
     fun a ha x => by
       obtain ⟨c, rfl⟩ := ha
       change mkEl e (φ ((splitSmul (fun _ => c) x).down d)) =
         splitSmul (fun _ => c) (mkEl e (φ (x.down d)))
       rw [splitSmul_down, splitVec_const, map_smul, ← splitVec_const, mkEl_splitSmul]⟩

instance instRegD : DSheet.Reg where
  incl X U _ :=
    let W := sliceOf Sfull hconstD U X.down
    let k := Module.finrank KB W
    let e0 : (Fin k → KB) ≃ₗ[KB] W := (Module.finBasis KB W).equivFun.symm
    let e1 : (Idx (fun b => if b then 0 else k) → KB) ≃ₗ[KB] (Fin k → KB) :=
      { toFun := fun v => v ∘ Sum.inl
        invFun := fun v => Sum.elim v (fun j => Fin.elim0 j)
        left_inv := fun v => by funext i; cases i with | inl i => rfl | inr j => exact Fin.elim0 j
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    mkFullArr (fun b => if b then 0 else k) X.down
      (W.subtype.comp (e0.toLinearMap.comp e1.toLinearMap))
  incl_tgt _ _ _ := rfl
  incl_mono X U _ := by
    let W := sliceOf Sfull hconstD U X.down
    let k := Module.finrank KB W
    let d0 : Dim := fun b => if b then 0 else k
    let e0 : (Fin k → KB) ≃ₗ[KB] W := (Module.finBasis KB W).equivFun.symm
    apply Cut.sg_injective; ext x
    change (x ∈ fiberB (ULift.up d0) ∧
      mkEl X.down (e0 (x.down d0 ∘ Sum.inl) : Idx X.down → KB) = 0) ↔ x = 0
    constructor
    · rintro ⟨hx, hfx⟩
      have h0 : (e0 (x.down d0 ∘ Sum.inl) : Idx X.down → KB) = 0 := by
        have := congrArg (fun z : ElB => z.down X.down) hfx
        rwa [mkEl_apply_same] at this
      have h1 : x.down d0 ∘ Sum.inl = 0 := by
        apply e0.injective; rw [map_zero]; exact Subtype.ext h0
      have hx0 : x.down d0 = 0 := by
        funext i; cases i with | inl i => exact congrFun h1 i | inr j => exact Fin.elim0 j
      rw [← prB_self (ULift.up d0) hx]
      change mkEl d0 (x.down d0) = 0
      rw [hx0, mkEl_zero]
    · rintro rfl
      refine ⟨zero_mem _, ?_⟩
      have h0 : (0 : ElB).down d0 ∘ Sum.inl = 0 := rfl
      rw [h0, map_zero]
      exact mkEl_zero _
  incl_im X U hu := by
    let W := sliceOf Sfull hconstD U X.down
    let k := Module.finrank KB W
    let d0 : Dim := fun b => if b then 0 else k
    let e0 : (Fin k → KB) ≃ₗ[KB] W := (Module.finBasis KB W).equivFun.symm
    apply Cut.sg_injective; ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact (e0 (x.down d0 ∘ Sum.inl)).2
    · intro hy
      have hyX : y ∈ fiberB X := hu hy
      have hy_eq : y = mkEl X.down (y.down X.down) := (prB_self X hyX).symm
      rw [hy_eq] at hy
      let v0 : Fin k → KB := e0.symm ⟨y.down X.down, hy⟩
      refine ⟨mkEl d0 (Sum.elim v0 (fun j => Fin.elim0 j)), mkEl_mem_fiber d0 _, ?_⟩
      change mkEl X.down (e0 ((mkEl d0 (Sum.elim v0 (fun j => Fin.elim0 j))).down d0 ∘ Sum.inl) : Idx X.down → KB) = y
      rw [hy_eq]; congr 1
      have h1 : (mkEl d0 (Sum.elim v0 (fun j => Fin.elim0 j))).down d0 ∘ Sum.inl = v0 := by
        funext i; rw [Function.comp_apply, mkEl_apply_same]; rfl
      rw [h1, LinearEquiv.apply_symm_apply]

instance instCokerD : DSheet.Coker where
  proj X U _ :=
    let W := sliceOf Sfull hconstD U X.down
    let q := Module.finrank KB ((Idx X.down → KB) ⧸ W)
    let e0 := (Module.finBasis KB ((Idx X.down → KB) ⧸ W)).equivFun
    let e1 : (Fin q → KB) ≃ₗ[KB] (Idx (fun b => if b then 0 else q) → KB) :=
      { toFun := fun v => Sum.elim v (fun j => Fin.elim0 j)
        invFun := fun v => v ∘ Sum.inl
        left_inv := fun _ => rfl
        right_inv := fun v => by funext i; cases i with | inl i => rfl | inr j => exact Fin.elim0 j
        map_add' := fun _ _ => by funext i; cases i with | inl i => rfl | inr j => exact Fin.elim0 j
        map_smul' := fun _ _ => by funext i; cases i with | inl i => rfl | inr j => exact Fin.elim0 j }
    mkFullArr X.down (fun b => if b then 0 else q)
      (e1.toLinearMap.comp (e0.toLinearMap.comp W.mkQ))
  proj_src _ _ _ := rfl
  proj_epi X U _ := by
    let W := sliceOf Sfull hconstD U X.down
    let q := Module.finrank KB ((Idx X.down → KB) ⧸ W)
    let d1 : Dim := fun b => if b then 0 else q
    let e0 := (Module.finBasis KB ((Idx X.down → KB) ⧸ W)).equivFun
    apply Cut.sg_injective; ext y
    constructor
    · rintro ⟨x, _, rfl⟩; exact fun d hd => mkEl_apply_ne hd _
    · intro hy
      have hy_eq : y = mkEl d1 (y.down d1) := (prB_self (ULift.up d1) hy).symm
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W (e0.symm (y.down d1 ∘ Sum.inl))
      refine ⟨mkEl X.down v, mkEl_mem_fiber X.down _, ?_⟩
      change mkEl d1 (Sum.elim (e0 (W.mkQ ((mkEl X.down v).down X.down))) (fun j => Fin.elim0 j)) = y
      rw [hy_eq]; congr 1
      funext k; cases k with
      | inl i =>
        change e0 (W.mkQ ((mkEl X.down v).down X.down)) i = _
        rw [mkEl_apply_same, hv, LinearEquiv.apply_symm_apply]; rfl
      | inr j => exact Fin.elim0 j
  proj_ker X U hu := by
    let W := sliceOf Sfull hconstD U X.down
    let q := Module.finrank KB ((Idx X.down → KB) ⧸ W)
    let d1 : Dim := fun b => if b then 0 else q
    let e0 := (Module.finBasis KB ((Idx X.down → KB) ⧸ W)).equivFun
    apply Cut.sg_injective; ext x
    change (x ∈ fiberB X ∧
      mkEl d1 (Sum.elim (e0 (W.mkQ (x.down X.down))) (fun j : Fin 0 => Fin.elim0 j)) = 0) ↔ x ∈ U.sg
    constructor
    · rintro ⟨hx, hfx⟩
      have hx_eq : x = mkEl X.down (x.down X.down) := (prB_self X hx).symm
      rw [hx_eq]
      have h0 : Sum.elim (e0 (W.mkQ (x.down X.down))) (fun j : Fin 0 => Fin.elim0 j) = 0 := by
        have := congrArg (fun z : ElB => z.down d1) hfx
        rwa [mkEl_apply_same] at this
      have hq : W.mkQ (x.down X.down) = 0 := by
        apply e0.injective; rw [map_zero]; funext i; exact congrFun h0 (.inl i)
      exact (Submodule.Quotient.mk_eq_zero W).mp hq
    · intro hx
      have hxX : x ∈ fiberB X := hu hx
      refine ⟨hxX, ?_⟩
      have hx_eq : x = mkEl X.down (x.down X.down) := (prB_self X hxX).symm
      rw [hx_eq] at hx
      have hxW : x.down X.down ∈ W := hx
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hxW, map_zero]
      have h0 : Sum.elim (0 : Fin q → KB) (fun j : Fin 0 => Fin.elim0 j) = 0 := by
        funext k; cases k with | inl _ => rfl | inr j => exact Fin.elim0 j
      rw [h0, mkEl_zero]

instance instAbD : DSheet.Ab where

/-! ## 8. Linear KB instances on CSheet (standard and twisted) -/

def scaArrC (ρ : Bool → (KB →+* KB)) (a : KB) (X : CSheet.Ob) : CSheet.Arr where
  src := X
  tgt := X
  run :=
    { toFun := fun x => splitSmul (fun b => ρ b a) (prB X x)
      map_zero' := by simp [splitSmul_zero]
      map_add' := fun x y => by rw [map_add, splitSmul_add] }
  good :=
    ⟨fun x => by simp [prB_self X (prB_mem X x)],
     fun x d hd => by
       change (splitSmul (fun b => ρ b a) (prB X x)).down d = 0
       rw [splitSmul_down, prB_mem X x d hd, splitVec_zero],
     fun c _ x => by
       change splitSmul (fun b => ρ b a) (prB X (splitSmul c x)) =
         splitSmul c (splitSmul (fun b => ρ b a) (prB X x))
       rw [prB_splitSmul, ← splitSmul_mul, ← splitSmul_mul]
       congr 1; funext b; exact mul_comm _ _⟩

private lemma arrC_ext {f g : CSheet.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hx : ∀ x, f x = g x) : f = g := by
  cases f; cases g; dsimp at hs ht; subst hs ht
  congr 1; exact AddMonoidHom.ext hx

def mkLinearC (ρ : Bool → (KB →+* KB)) : CSheet.Linear KB where
  scalar a :=
    { app := scaArrC ρ a
      on := fun _ => ⟨rfl, rfl⟩
      natural := fun f => arrC_ext rfl rfl fun x => by
        change f (splitSmul (fun b => ρ b a) (prB f.src x)) =
          splitSmul (fun b => ρ b a) (prB f.tgt (f x))
        rw [f.good.2.2 _ (Set.mem_univ _) _, f.good.1 x, prB_self f.tgt (f.good.2.1 x)]
      stable := fun X U _ => by
        rintro _ ⟨x, hx, rfl⟩
        change splitSmul (fun b => ρ b a) (prB X x) ∈ U.sg
        exact U.adm.2.2 _ (Set.mem_univ _) _ (U.adm.2.1 X x hx) }
  add X a b := arrC_ext rfl rfl fun x => by
    change splitSmul (fun i => ρ i (a + b)) (prB X x) =
      splitSmul (fun i => ρ i a) (prB X x) +
        prB X (splitSmul (fun i => ρ i b) (prB X (prB X x)))
    rw [prB_self X (prB_mem X x), prB_splitSmul, prB_self X (prB_mem X x)]
    rw [show (fun i => ρ i (a + b)) = fun i => ρ i a + ρ i b from funext fun i => map_add (ρ i) a b]
    exact add_splitSmul _ _ _
  mul X a b := arrC_ext rfl rfl fun x => by
    change splitSmul (fun i => ρ i (a * b)) (prB X x) =
      splitSmul (fun i => ρ i a) (prB X (splitSmul (fun i => ρ i b) (prB X x)))
    rw [prB_splitSmul, prB_self X (prB_mem X x), ← splitSmul_mul]
    congr 1; funext i; exact map_mul (ρ i) a b
  one X := arrC_ext rfl rfl fun x => by
    change splitSmul (fun i => ρ i 1) (prB X x) = prB X x
    rw [show (fun i => ρ i 1) = fun _ => (1 : KB) from funext fun i => map_one (ρ i)]
    exact splitSmul_one _

def stdLinearC : CSheet.Linear KB := mkLinearC (fun _ => RingHom.id KB)

def twistLinearC (σ : KB →+* KB) : CSheet.Linear KB :=
  mkLinearC (fun b => if b then σ else RingHom.id KB)

/-! ## 9. Exact forgetful functor forgetMap : CSheet → DSheet -/

def forgetCut (U : CSheet.Cut) : DSheet.Cut :=
  ⟨U.sg, U.adm.1, U.adm.2.1, fun a ha => U.adm.2.2 a (Sfull_sub_Ssplit ha)⟩

def forgetArr (f : CSheet.Arr) : DSheet.Arr :=
  ⟨f.src, f.tgt, f.run, f.good.1, f.good.2.1, fun a ha => f.good.2.2 a (Sfull_sub_Ssplit ha)⟩

def forgetMap : CSheet.Map DSheet where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X
  arr := forgetArr
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

instance instTotalForget : forgetMap.Total := ⟨fun _ => trivial⟩

instance instPPForget : forgetMap.PP where
  cut := forgetCut
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl

lemma forgetCut_len (U : CSheet.Cut) : len (forgetCut U) = len U := by
  let s := U.adm.1.choose
  have hU := U.adm.1.choose_spec
  change evalOf Sfull hconstD (forgetCut U) = evalOf Ssplit hconstC U
  rw [evalOf_eq_sum Sfull hconstD s hU, evalOf_eq_sum Ssplit hconstC s hU]
  rfl

lemma forgetOb_rk (X : CSheet.Ob) : (forgetMap.ob X).rk = X.rk :=
  forgetCut_len X.full

/-! ## 10. Diagonal embedding in DSheet and incompatibility with twisted scalar -/

abbrev ob11 : ObB := ULift.up (fun _ : Bool => 1)
abbrev ob10 : ObB := ULift.up (fun b : Bool => if b then 0 else 1)

lemma ob11_rk_C : Sheet.Ob.rk (C := CSheet) ob11 = 1 := by
  change @Sheet.Ob.rk CSheet (lengthOf Ssplit hconstC) ob11 = 1
  rw [rkOf]; norm_num

lemma ob10_rk_D : Sheet.Ob.rk (C := DSheet) ob10 = 1 / 2 := by
  change @Sheet.Ob.rk DSheet (lengthOf Sfull hconstD) ob10 = 1 / 2
  rw [rkOf]; norm_num

def diagLin : (Idx ob10.down → KB) →ₗ[KB] (Idx ob11.down → KB) where
  toFun v
    | .inl _ => v (.inl ⟨0, by decide⟩)
    | .inr _ => v (.inl ⟨0, by decide⟩)
  map_add' _ _ := by funext k; cases k <;> rfl
  map_smul' _ _ := by funext k; cases k <;> rfl

def diagArr : DSheet.Arr := mkFullArr ob10.down ob11.down diagLin

lemma diagArr_on : diagArr.On (ob10 : DSheet.Ob) (ob11 : DSheet.Ob) := ⟨rfl, rfl⟩

lemma diagArr_im_mem (y : ElB) :
    y ∈ diagArr.im.sg ↔ ∃ c : KB, y = mkEl ob11.down (fun _ => c) := by
  constructor
  · rintro ⟨x, _, rfl⟩
    refine ⟨x.down ob10.down (.inl ⟨0, by decide⟩), ?_⟩
    change mkEl ob11.down (diagLin (x.down ob10.down)) =
      mkEl ob11.down (fun _ => x.down ob10.down (.inl ⟨0, by decide⟩))
    congr 1; funext k; cases k <;> rfl
  · rintro ⟨c, rfl⟩
    refine ⟨mkEl ob10.down (Sum.elim (fun _ => c) (fun j => Fin.elim0 j)), mkEl_mem_fiber ob10.down _, ?_⟩
    change mkEl ob11.down (diagLin ((mkEl ob10.down _).down ob10.down)) = _
    rw [mkEl_apply_same]
    congr 1; funext k; cases k <;> rfl

lemma stdSca_keeps_diag (a : KB) :
    (forgetMap.arr (@Sheet.Ob.sca CSheet KB _ stdLinearC ob11 a)).map diagArr.im ≤ diagArr.im := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨c, rfl⟩ := (diagArr_im_mem x).mp hx
  change _ ∈ diagArr.im.sg
  rw [diagArr_im_mem]
  refine ⟨a * c, ?_⟩
  change splitSmul (fun _ => a) (prB ob11 (mkEl ob11.down (fun _ => c))) = _
  rw [prB_self ob11 (mkEl_mem_fiber ob11.down _), ← mkEl_splitSmul]
  congr 1; funext k; cases k <;> rfl

lemma twistSca_breaks_diag (σ : KB →+* KB) (α : KB) (_hα : α ≠ 0) (hne : σ α ≠ α) :
    ¬ ((forgetMap.arr (@Sheet.Ob.sca CSheet KB _ (twistLinearC σ) ob11 α)).map diagArr.im ≤ diagArr.im) := by
  intro hle
  have h1 : mkEl ob11.down (fun _ => (1 : KB)) ∈ diagArr.im.sg :=
    (diagArr_im_mem _).mpr ⟨1, rfl⟩
  have hmem : (forgetMap.arr (@Sheet.Ob.sca CSheet KB _ (twistLinearC σ) ob11 α))
      (mkEl ob11.down (fun _ => (1 : KB))) ∈ diagArr.im.sg :=
    hle ⟨_, h1, rfl⟩
  obtain ⟨c, hc⟩ := (diagArr_im_mem _).mp hmem
  have hval : (splitSmul (fun b => if b then σ α else α)
      (prB ob11 (mkEl ob11.down (fun _ => (1 : KB))))).down ob11.down = fun _ => c := by
    have := congrArg (fun z : ElB => z.down ob11.down) hc
    rwa [mkEl_apply_same] at this
  rw [prB_self ob11 (mkEl_mem_fiber ob11.down _), splitSmul_down, mkEl_apply_same] at hval
  have hf := congrFun hval (.inl 0)
  have ht := congrFun hval (.inr 0)
  simp only [splitVec, Bool.false_eq_true, ↓reduceIte, mul_one] at hf ht
  exact hne (ht.trans hf.symm)

end Conjectures.Cuts.DiagSecondRefute
