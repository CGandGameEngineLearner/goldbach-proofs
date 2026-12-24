import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section

private theorem root_map_one_b {M N F : Type*} [One M] [One N] [FunLike F M N] [OneHomClass F M N]
    (f : F) : f 1 = 1 := map_one f


/- Adapted from EC/AG/Space.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace LR

@[simp] lemma restrict_id (R : LR A) : R.restrict (.id A) = R := rfl

lemma restrict_comp (R : LR C) (g : B →+* C) (f : A →+* B) :
    R.restrict (g.comp f) = (R.restrict g).restrict f := rfl

end LR

namespace Grid

variable {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}

@[simp] lemma proj_apply (i : ι) (x : (i : ι) → R i) : proj R i x = x i := rfl

@[simp] lemma thenMap_apply (f : ∀ j, Grid R (S j)) (g : Grid S T) (x : ∀ i, R i) :
    thenMap f g x = g (fun j => f j x) := rfl

end Grid

namespace Space

variable {X Y Z : Space A}

section

variable (pts : LR B → Type)
  (map : ∀ {ι : Type} {R : ι → LR B} {S : LR B},
    Grid R S → (∀ i, pts (R i)) → pts S)

end

@[simp] lemma base_id (X : Space A) : X.base (.id A) = X := rfl

lemma base_base (X : Space A) (φ : A →+* B) (ψ : B →+* C) :
    (X.base φ).base ψ = X.base (ψ.comp φ) := rfl

lemma Hom.base_apply (f : X ⟶ Y) (φ : A →+* B) {R} (x : X.base φ R) :
    f.base φ x = f (R := R.restrict φ) x := rfl

@[simp] lemma fst_apply {R} (x : X.prod Y R) : fst X Y x = x.1 := rfl

@[simp] lemma snd_apply {R} (x : X.prod Y R) : snd X Y x = x.2 := rfl

@[simp] lemma Hom.pair_apply (f : Z ⟶ X) (g : Z ⟶ Y) {R} (z : Z R) :
    f.pair g z = (f z, g z) := rfl

@[simp] lemma Hom.prod_apply {W : Space A} (f : X ⟶ Y) (g : Z ⟶ W) {R} (x : X.prod Z R) :
    f.prod g x = (f x.1, g x.2) := rfl

section

variable {ι : Type} {F : ι → Space A}

@[simp] lemma proj_apply (i : ι) {R} (x : pi F R) : proj F i x = x i := rfl

end

namespace Subspace

@[simp] lemma inf_apply (U V : X.Subspace) {R} (x : X R) :
    (U ⊓ V : X.Subspace) x ↔ U x ∧ V x := Iff.rfl

@[simp] lemma top_apply {R} (x : X R) : (⊤ : X.Subspace) x := trivial

@[simp] lemma ι_apply (U : X.Subspace) {R} (x : U.space R) : U.ι x = x.1 := rfl

@[simp] lemma incl_apply (U V : X.Subspace) (h : U ≤ V) {R} (x : U.space R) :
    U.incl V h x = ⟨x.1, h _ x.2⟩ := rfl

@[simp] lemma pull_apply (U : X.Subspace) (f : Y ⟶ X) {R} (x : Y R) :
    U.pull f x ↔ U (f x) := Iff.rfl

end Subspace

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Fn.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Space

variable {X Y Z : Space A} {R : LR A}

namespace Fn

variable (f g : X.Fn) (x : X R)

@[simp] lemma zero_apply : (0 : X.Fn) x = 0 := rfl

@[simp] lemma sub_apply : (f - g : X.Fn) x = f x - g x := rfl

@[simp] lemma eval_apply : eval x f = f x := rfl

@[simp] lemma smul_apply (a : A) : (a • f : X.Fn) x = a • f x := rfl

@[simp] lemma algebraMap_apply (a : A) :
    (algebraMap A X.Fn a) x = algebraMap A R a := rfl

@[simp] lemma natCast_apply (n : ℕ) : (n : X.Fn) x = n := map_natCast (eval x) n

@[simp] lemma intCast_apply (n : ℤ) : (n : X.Fn) x = n := map_intCast (eval x) n

@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : X.Fn) x = ofNat(n) := natCast_apply x n

@[simp] lemma sum_apply {ι : Type*} (t : Finset ι) (s : ι → X.Fn) :
    (∑ i ∈ t, s i) x = ∑ i ∈ t, s i x := map_sum (eval x) s t

@[simp] lemma prod_apply {ι : Type*} (t : Finset ι) (s : ι → X.Fn) :
    (∏ i ∈ t, s i) x = ∏ i ∈ t, s i x := map_prod (eval x) s t

lemma isUnit_iff : IsUnit f ↔ ∀ {R} (x : X R), IsUnit (f x) := by
  constructor
  · intro h R x; exact h.map (eval x)
  · intro h
    let g : X.Fn := fun _ x => ↑((h x).unit⁻¹)
    have : f*g=1 := by exact Fn.ext _ _ fun x => (h x).unit.val_inv
    exact ⟨⟨f,g,this,(mul_comm _ _).trans this⟩,rfl⟩

end Fn

lemma extend_apply (φ : A →+* B) (s : X.Fn) {R} (x : X.base φ R) :
    X.extend φ s x = @s (R.restrict φ) x := rfl

lemma extend_smul (φ : A →+* B) (s : X.Fn) (a : A) :
    X.extend φ (a • s) = φ a • X.extend φ s := rfl

namespace Test

variable {S : LR A}

end Test

@[simp] lemma Hom.reg_val (f : X ⟶ Y) (s : Y.Reg) :
    (f.reg s).val = f.comap s := rfl

@[simp] lemma extendReg_val (φ : A →+* B) (s : X.Reg) :
    (X.extendReg φ s).val = X.extend φ s := rfl

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Line.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

namespace Line

variable (L M : Line X)

@[simp] lemma sub_act {S} (t : X.Test S) : (L-M).act t = L.act t / M.act t := by
  simp [sub_eq_add_neg, div_eq_mul_inv]

@[simp] lemma zsmul_act (n : ℤ) {S} (t : X.Test S) : (n • L).act t = L.act t ^ n := by
  cases n with
  | ofNat _ => simp
  | negSucc n => rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, neg_smul, neg_act, zpow_neg, zpow_natCast, natCast_zsmul, nsmul_act]

variable {L M} {s p : X.Fn}

lemma prod_mem {ι : Type*} (S : Finset ι) (L : ι → Line X) {s : ι → X.Fn}
    (h : ∀ i ∈ S, s i ∈ (L i).sects) : ∏ i ∈ S, s i ∈ (∑ i ∈ S, L i).sects := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_mem
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hx => h _ (Finset.mem_insert_of_mem hx)))

variable (L)

@[simp] lemma pull_zero (f : Y ⟶ X) : (0 : Line X).pull f = 0 := rfl

@[simp] lemma pull_add (M : Line X) (f : Y ⟶ X) :
    (L+M).pull f = L.pull f + M.pull f := rfl

@[simp] lemma pull_nsmul (n : ℕ) (f : Y ⟶ X) :
    (n • L).pull f = n • L.pull f := map_nsmul (pullAdd f) _ _

@[simp] lemma pull_zsmul (n : ℤ) (f : Y ⟶ X) :
    (n • L).pull f = n • L.pull f := map_zsmul (pullAdd f) _ _

section

variable (act : ∀ {S} (_ : X.Test S), Sˣ)

end

@[simp] lemma base_zero (φ : A →+* B) : (0 : Line X).base φ = 0 := rfl

@[simp] lemma base_add (M : Line X) (φ : A →+* B) :
    (L+M).base φ = L.base φ + M.base φ := rfl

@[simp] lemma base_neg (φ : A →+* B) : (-L).base φ = -L.base φ := rfl

@[simp] lemma base_sub (M : Line X) (φ : A →+* B) :
    (L-M).base φ = L.base φ - M.base φ := rfl

@[simp] lemma base_nsmul (n : ℕ) (φ : A →+* B) :
    (n • L).base φ = n • L.base φ := map_nsmul (baseAdd φ) _ _

@[simp] lemma base_zsmul (n : ℤ) (φ : A →+* B) :
    (n • L).base φ = n • L.base φ := map_zsmul (baseAdd φ) _ _

@[simp] lemma D_apply (hs : s ∈ L.sects) {R} (x : X R) : L.D hs x ↔ IsUnit (s x) := Iff.rfl

@[simp] lemma V_apply (hs : s ∈ L.sects) {R} (x : X R) : L.V hs x ↔ s x = 0 := Iff.rfl

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Pic.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

namespace Line

end Line

namespace Line

end Line

namespace Space

@[simp] lemma id_pic (x : X.Pic) : Hom.pic (𝟙 X) x = x :=
  by obtain ⟨L, rfl⟩ := Line.pic_surjective x; rfl

@[simp] lemma comp_pic (g : Z ⟶ Y) (f : Y ⟶ X) (x : X.Pic) :
    (g ≫ f).pic x = g.pic (f.pic x) :=
  by obtain ⟨L, rfl⟩ := Line.pic_surjective x; rfl

lemma extendPic_comp (φ : A →+* B) (ψ : B →+* C) (x : X.Pic) :
    X.extendPic (ψ.comp φ) x = (X.base φ).extendPic ψ (X.extendPic φ x) :=
  by obtain ⟨L, rfl⟩ := Line.pic_surjective x; rfl

lemma extendPic_pull (φ : A →+* B) (f : Y ⟶ X) (x : X.Pic) :
    Y.extendPic φ (f.pic x) = (f.base φ).pic (X.extendPic φ x) :=
  by obtain ⟨L, rfl⟩ := Line.pic_surjective x; rfl

end Space

namespace Line

variable (L : Line X)

@[simp] lemma pic_pull (f : Y ⟶ X) : (L.pull f).pic = f.pic L.pic := rfl

@[simp] lemma pic_base (φ : A →+* B) :
    (L.base φ).pic = X.extendPic φ L.pic := rfl

variable {L} {M : Line X} {s t : X.Fn}

lemma mul_mem_iff (hs : s ∈ (M-L).sects) (u : IsUnit s) :
    s*t ∈ M.sects ↔ t ∈ L.sects := by
  refine ⟨fun h => ?_, mul_mem_sub hs⟩
  have hi := inv_mem (u := u.unit) hs
  rw [neg_sub] at hi
  simpa only [← mul_assoc, show (u.unit⁻¹ : X.Fnˣ).val * s = 1 from Units.inv_mul u.unit,
    one_mul] using mul_mem_sub hi h

lemma nonempty_equiv (h : L.pic = M.pic) : Nonempty (L.sects ≃ₗ[A] M.sects) := by
  obtain ⟨_,hs,u⟩ := pic_eq.mp h
  exact ⟨Γequiv hs u⟩

@[simp] lemma Γpull_val (f : Y ⟶ X) (s : L.sects) :
    (L.Γpull f s).val = f.comap s := rfl

@[simp] lemma Γbase_val (φ : A →+* B) (s : L.sects) :
    (L.Γbase φ s).val = X.extend φ s := rfl

@[simp] lemma Γmap_val (hs : s ∈ (M-L).sects) (t : L.sects) :
    (Γmap hs t).val = s * t.val := rfl

@[simp] lemma Γequiv_val (hs : s ∈ (M-L).sects) (u : IsUnit s) (t : L.sects) :
    (Γequiv hs u t).val = s * t.val := rfl

@[simp] lemma Γequiv_symm_val (hs : s ∈ (M-L).sects) (u : IsUnit s) (t : M.sects) :
    ((Γequiv hs u).symm t).val = (u.unit⁻¹ : X.Fnˣ).val * t.val := rfl

@[simp] lemma Γmul_val (s : L.sects) (t : M.sects) :
    (L.Γmul M s t).val = s.val * t.val := rfl

variable (L)

@[simp] lemma Γeval_apply {R} (x : X R) (s : L.sects) :
    L.Γeval x s = s.val x := rfl

@[simp] lemma Γiso_val (e : Y ≅ X) (s : L.sects) :
    (L.Γiso e s).val = e.hom.comap s := rfl

@[simp] lemma Γiso_symm_val (e : Y ≅ X) (s : (L.pull e.hom).sects) :
    ((L.Γiso e).symm s).val = e.inv.comap s := rfl

variable {L}

@[simp] lemma Γcongr_val (h : L = M) (s : L.sects) : (Γcongr h s).val = s.val := rfl

@[simp] lemma Γcongr_symm (h : L = M) : (Γcongr h).symm = Γcongr h.symm := rfl

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Around.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

namespace LR

@[simp] theorem up_apply (R : LR A) (S : LR R) (a : R) :
    R.up S a = algebraMap R S a := rfl

end LR

namespace Space

variable {X Y : Space A} {R : LR A}

theorem around_apply (x : X R) {S : LR R} (o : pt R S) :
    around x o = X.mapOne (R.up S) x := rfl

section Local

variable [IsLocalRing A]

theorem ofValue_apply (x : X (LR.self A)) (o : pt A R) :
    ofValue x o = X.mapOne (R := LR.self A) (S := R) (Algebra.ofId A R) x := rfl

theorem value_injective : Function.Injective (value (X := X)) :=
  Function.LeftInverse.injective ofValue_value

end Local

theorem induction_point {motive : ∀ R : LR A, X R → Prop}
    (step : ∀ (B : Type) [CommRing B] [IsLocalRing B] (φ : A →+* B)
      (x : pt B ⟶ X.base φ),
      motive ((LR.self B).restrict φ) (value x))
    (R : LR A) (x : X R) : motive R x := by
  induction R using LR.induction_self with
  | step B φ =>
    have h := step B φ (ofValue (X := X.base φ) x)
    erw [value_ofValue] at h
    exact h

theorem around_map (f : X ⟶ Y) (x : X R) :
    around (f x) = around x ≫ f.base (algebraMap A R) :=
  Hom.ext _ _ fun _ => (f.natural_one _ x).symm

theorem around_restrict [IsLocalRing B] (φ : A →+* B)
    (x : X ((LR.self B).restrict φ)) :
    around x = ofValue (X := X.base φ) x := rfl

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Group.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

variable {W X Y Z : Space A} {ι : Type}

section Map

variable (X) [Space.Group (X := X)] {R : ι → LR A} {S T : LR A}

@[simp] theorem mapOne_zero (u : S →ₐ[A] T) :
    X.mapOne u (0) = 0 :=
  map_zero (X.mapOneAddHom u)

@[simp] theorem mapOne_add (u : S →ₐ[A] T) (f g : X S) :
    X.mapOne u (f + g) = X.mapOne u f + X.mapOne u g :=
  map_add (X.mapOneAddHom u) f g

@[simp] theorem mapOne_neg (u : S →ₐ[A] T) (f : X S) :
    X.mapOne u (-f) = -X.mapOne u f :=
  map_neg (X.mapOneAddHom u) f

@[simp] theorem mapOne_sub (u : S →ₐ[A] T) (f g : X S) :
    X.mapOne u (f - g) = X.mapOne u f - X.mapOne u g :=
  map_sub (X.mapOneAddHom u) f g

@[simp] theorem mapOne_nsmul (u : S →ₐ[A] T) (n : ℕ) (f : X S) :
    X.mapOne u (n • f) = n • X.mapOne u f :=
  map_nsmul (X.mapOneAddHom u) n f

@[simp] theorem mapOne_zsmul (u : S →ₐ[A] T) (n : ℤ) (f : X S) :
    X.mapOne u (n • f) = n • X.mapOne u f :=
  map_zsmul (X.mapOneAddHom u) n f

@[simp] theorem mapOne_sum (u : S →ₐ[A] T) {κ : Type*} (s : Finset κ) (f : κ → (X S)) :
    X.mapOne u (∑ i ∈ s, f i) = ∑ i ∈ s, X.mapOne u (f i) :=
  map_sum (X.mapOneAddHom u) f s

variable {X}

@[simp] theorem Group.map_sum (u : Grid R S) {κ : Type*} (s : Finset κ) (f : κ → (∀ i, X (R i))) :
    X.map u (∑ i ∈ s, f i) = ∑ i ∈ s, X.map u (f i) :=
  root_map_sum (X.mapAddHom u) f s

end Map

section Morphisms

variable [Space.Group (X := Y)]

@[simp] theorem Hom.zero_apply {R : LR A} (x : X R) :
    (0 : X ⟶ Y) x = 0 := rfl

@[simp] theorem Hom.sub_apply (f g : X ⟶ Y) {R : LR A} (x : X R) :
    (f - g) x = f x - g x := rfl

@[simp] theorem Hom.nsmul_apply (n : ℕ) (f : X ⟶ Y) {R : LR A} (x : X R) :
    (n • f) x = n • f x := rfl

@[simp] theorem Hom.zsmul_apply (n : ℤ) (f : X ⟶ Y) {R : LR A} (x : X R) :
    (n • f) x = n • f x := rfl

@[simp] theorem Hom.sum_apply {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) {R : LR A} (x : X R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x :=
  root_map_sum (evalAddHom Y x) f s

@[simp] theorem Hom.comp_add (u : W ⟶ X) (f g : X ⟶ Y) :
    u ≫ (f + g) = (u ≫ f) + (u ≫ g) := rfl

@[simp] theorem Hom.comp_neg (u : W ⟶ X) (f : X ⟶ Y) :
    u ≫ (-f) = -(u ≫ f) := rfl

@[simp] theorem Hom.comp_sub (u : W ⟶ X) (f g : X ⟶ Y) :
    u ≫ (f - g) = (u ≫ f) - (u ≫ g) := rfl

@[simp] theorem Hom.comp_nsmul (u : W ⟶ X) (n : ℕ) (f : X ⟶ Y) :
    u ≫ (n • f) = n • (u ≫ f) := rfl

@[simp] theorem Hom.comp_zsmul (u : W ⟶ X) (n : ℤ) (f : X ⟶ Y) :
    u ≫ (n • f) = n • (u ≫ f) := rfl

@[simp] theorem Hom.comp_sum (u : W ⟶ X) {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) :
    u ≫ (∑ i ∈ s, f i) = ∑ i ∈ s, (u ≫ (f i)) :=
  root_map_sum (precompAddHom Y u) f s

@[simp] theorem Hom.base_zero (φ : A →+* B) :
    (0 : X ⟶ Y).base φ = 0 := rfl

@[simp] theorem Hom.base_add (f g : X ⟶ Y) (φ : A →+* B) :
    (f + g).base φ = f.base φ + g.base φ := rfl

@[simp] theorem Hom.base_neg (f : X ⟶ Y) (φ : A →+* B) :
    (-f).base φ = -f.base φ := rfl

@[simp] theorem Hom.base_sub (f g : X ⟶ Y) (φ : A →+* B) :
    (f - g).base φ = f.base φ - g.base φ := rfl

@[simp] theorem Hom.base_nsmul (n : ℕ) (f : X ⟶ Y) (φ : A →+* B) :
    (n • f).base φ = n • f.base φ := rfl

@[simp] theorem Hom.base_zsmul (n : ℤ) (f : X ⟶ Y) (φ : A →+* B) :
    (n • f).base φ = n • f.base φ := rfl

@[simp] theorem Hom.base_sum {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) (φ : A →+* B) :
    (∑ i ∈ s, f i).base φ = ∑ i ∈ s, (f i).base φ :=
  root_map_sum (baseAddHom X Y φ) f s

end Morphisms

section Value

variable [IsLocalRing A] [Space.Group (X := X)]

@[simp] theorem valueEquiv_apply (f : pt A ⟶ X) : X.valueEquiv f = value f := rfl

@[simp] theorem valueEquiv_symm_apply (x : X (LR.self A)) :
    X.valueEquiv.symm x = ofValue x := rfl

@[simp] theorem value_zero :
    value (0 : pt A ⟶ X) = 0 := rfl

@[simp] theorem value_add (f g : pt A ⟶ X) :
    value (f + g) = value f + value g := rfl

@[simp] theorem value_neg (f : pt A ⟶ X) :
    value (-f) = -value f := rfl

@[simp] theorem value_sub (f g : pt A ⟶ X) :
    value (f - g) = value f - value g := rfl

@[simp] theorem value_nsmul (n : ℕ) (f : pt A ⟶ X) :
    value (n • f) = n • value f := rfl

@[simp] theorem value_zsmul (n : ℤ) (f : pt A ⟶ X) :
    value (n • f) = n • value f := rfl

@[simp] theorem value_sum {κ : Type*} (s : Finset κ) (f : κ → (pt A ⟶ X)) :
    value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) :=
  root_map_sum (X.valueEquiv) f s

@[simp] theorem ofValue_zero :
    ofValue (0 : X (LR.self A)) = 0 :=
  root_map_zero (X.valueEquiv.symm)

@[simp] theorem ofValue_add (f g : X (LR.self A)) :
    ofValue (f + g) = ofValue f + ofValue g :=
  root_map_add (X.valueEquiv.symm) f g

@[simp] theorem ofValue_neg (f : X (LR.self A)) :
    ofValue (-f) = -ofValue f :=
  root_map_neg (X.valueEquiv.symm) f

@[simp] theorem ofValue_sub (f g : X (LR.self A)) :
    ofValue (f - g) = ofValue f - ofValue g :=
  root_map_sub (X.valueEquiv.symm) f g

@[simp] theorem ofValue_nsmul (n : ℕ) (f : X (LR.self A)) :
    ofValue (n • f) = n • ofValue f :=
  root_map_nsmul (X.valueEquiv.symm) n f

@[simp] theorem ofValue_zsmul (n : ℤ) (f : X (LR.self A)) :
    ofValue (n • f) = n • ofValue f :=
  root_map_zsmul (X.valueEquiv.symm) n f

@[simp] theorem ofValue_sum {κ : Type*} (s : Finset κ) (f : κ → (X (LR.self A))) :
    ofValue (∑ i ∈ s, f i) = ∑ i ∈ s, ofValue (f i) :=
  root_map_sum (X.valueEquiv.symm) f s

end Value

section Translation

variable [Space.Group (X := X)]

@[simp] theorem translate_apply (p : pt A ⟶ X) {R : LR A} (x : X R) :
    translate p x = x + p (R := R) () := rfl

theorem comp_translate (f : Y ⟶ X) (p : pt A ⟶ X) :
    f ≫ translate p = f + (toPt Y ≫ p) := rfl

@[simp] theorem point_translate (p q : pt A ⟶ X) :
    p ≫ translate q = p + q := rfl

theorem base_translate (p : pt A ⟶ X) (φ : A →+* B) :
    (translate p).base φ = translate (p.base φ) := rfl

end Translation

section Additive

variable [Space.Group (X := X)] [Space.Group (X := Y)] [Space.Group (X := Z)]

namespace Hom.Additive

section Map

variable {u : X ⟶ Y} (h : u.Additive)

include h

variable {R : LR A}

theorem map_sum {κ : Type*} (s : Finset κ) (f : κ → (X R)) :
    u (∑ i ∈ s, f i) = ∑ i ∈ s, u (f i) :=
  root_map_sum (h.addHom R) f s

theorem zero_comp :
    (0 : W ⟶ X) ≫ u = 0 :=
  root_map_zero (h.postcompAddHom W)

theorem add_comp (f g : W ⟶ X) :
    (f + g) ≫ u = (f ≫ u) + (g ≫ u) :=
  root_map_add (h.postcompAddHom W) f g

theorem neg_comp (f : W ⟶ X) :
    (-f) ≫ u = -(f ≫ u) :=
  root_map_neg (h.postcompAddHom W) f

theorem sub_comp (f g : W ⟶ X) :
    (f - g) ≫ u = (f ≫ u) - (g ≫ u) :=
  root_map_sub (h.postcompAddHom W) f g

theorem nsmul_comp (n : ℕ) (f : W ⟶ X) :
    (n • f) ≫ u = n • (f ≫ u) :=
  root_map_nsmul (h.postcompAddHom W) n f

theorem zsmul_comp (n : ℤ) (f : W ⟶ X) :
    (n • f) ≫ u = n • (f ≫ u) :=
  root_map_zsmul (h.postcompAddHom W) n f

theorem sum_comp {κ : Type*} (s : Finset κ) (f : κ → (W ⟶ X)) :
    (∑ i ∈ s, f i) ≫ u = ∑ i ∈ s, ((f i) ≫ u) :=
  root_map_sum (h.postcompAddHom W) f s

theorem translate_comp (p : pt A ⟶ X) :
    translate p ≫ u = u ≫ translate (p ≫ u) :=
  Hom.ext _ _ fun _ => h _ _

end Map

end Hom.Additive

@[simp] theorem mem_additives (u : X ⟶ Y) : u ∈ additives X Y ↔ u.Additive := Iff.rfl

namespace Hom.Additive

theorem sub {u v : X ⟶ Y} (hu : u.Additive) (hv : v.Additive) :
    (u - v).Additive :=
  (additives X Y).sub_mem hu hv

theorem sum {κ : Type*} {s : Finset κ} {u : κ → (X ⟶ Y)}
    (hu : ∀ i ∈ s, (u i).Additive) :
    (∑ i ∈ s, u i).Additive :=
  (additives X Y).sum_mem hu

variable {F : ι → Space A} [∀ i, Space.Group (X := (F i))]

end Hom.Additive

end Additive

section Projections

variable {R : LR A} [Space.Group (X := X)] [Space.Group (X := Y)]

@[simp] theorem prod_fst_zero :
    (0 : X.prod Y R).1 = 0 := rfl

@[simp] theorem prod_fst_add (f g : X.prod Y R) :
    (f + g).1 = f.1 + g.1 := rfl

@[simp] theorem prod_fst_neg (f : X.prod Y R) :
    (-f).1 = -f.1 := rfl

@[simp] theorem prod_fst_sub (f g : X.prod Y R) :
    (f - g).1 = f.1 - g.1 := rfl

@[simp] theorem prod_fst_nsmul (n : ℕ) (f : X.prod Y R) :
    (n • f).1 = n • f.1 := rfl

@[simp] theorem prod_fst_zsmul (n : ℤ) (f : X.prod Y R) :
    (n • f).1 = n • f.1 := rfl

@[simp] theorem prod_fst_sum {κ : Type*} (s : Finset κ) (f : κ → (X.prod Y R)) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  (Hom.Additive.fst (X := X) (Y := Y)).map_sum s f

@[simp] theorem prod_snd_zero :
    (0 : X.prod Y R).2 = 0 := rfl

@[simp] theorem prod_snd_add (f g : X.prod Y R) :
    (f + g).2 = f.2 + g.2 := rfl

@[simp] theorem prod_snd_neg (f : X.prod Y R) :
    (-f).2 = -f.2 := rfl

@[simp] theorem prod_snd_sub (f g : X.prod Y R) :
    (f - g).2 = f.2 - g.2 := rfl

@[simp] theorem prod_snd_nsmul (n : ℕ) (f : X.prod Y R) :
    (n • f).2 = n • f.2 := rfl

@[simp] theorem prod_snd_zsmul (n : ℤ) (f : X.prod Y R) :
    (n • f).2 = n • f.2 := rfl

@[simp] theorem prod_snd_sum {κ : Type*} (s : Finset κ) (f : κ → (X.prod Y R)) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  (Hom.Additive.snd (X := X) (Y := Y)).map_sum s f

variable {F : ι → Space A} [∀ i, Space.Group (X := (F i))]

@[simp] theorem pi_zero_apply (j : ι) :
    (0 : pi F R) j = 0 := rfl

@[simp] theorem pi_add_apply (f g : pi F R) (j : ι) :
    (f + g) j = f j + g j := rfl

@[simp] theorem pi_neg_apply (f : pi F R) (j : ι) :
    (-f) j = -f j := rfl

@[simp] theorem pi_sub_apply (f g : pi F R) (j : ι) :
    (f - g) j = f j - g j := rfl

@[simp] theorem pi_nsmul_apply (n : ℕ) (f : pi F R) (j : ι) :
    (n • f) j = n • f j := rfl

@[simp] theorem pi_zsmul_apply (n : ℤ) (f : pi F R) (j : ι) :
    (n • f) j = n • f j := rfl

@[simp] theorem pi_sum_apply {κ : Type*} (s : Finset κ) (f : κ → (pi F R)) (j : ι) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i) j :=
  (Hom.Additive.proj (i := j) (F := F)).map_sum s f

end Projections

end Conjectures.Bsd.SeedEcTower.AG.Space

end

end

end


/- Adapted from EC/AG/Spec.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

namespace Space

def Hom.isoOfBijective (f : X ⟶ Y) (h : ∀ R, Function.Bijective (f (R := R))) : X ≅ Y where
  hom := f
  inv := {
    app {R} := (Equiv.ofBijective _ (h R)).symm
    natural {ι R S} g x := by
      apply (h S).1
      rw [f.natural]
      have e (T) (y : Y T) : f ((Equiv.ofBijective _ (h T)).symm y) = y :=
        Equiv.apply_symm_apply (Equiv.ofBijective _ (h T)) y
      simp_rw [e]
  }
  hom_inv_id := Hom.ext _ _ fun {_} x =>
    Equiv.symm_apply_apply (Equiv.ofBijective _ (h _)) x
  inv_hom_id := Hom.ext _ _ fun {_} x =>
    Equiv.apply_symm_apply (Equiv.ofBijective _ (h _)) x

@[simp] lemma Hom.isoOfBijective_hom (f : X ⟶ Y)
    (h : ∀ R, Function.Bijective (f (R := R))) : (f.isoOfBijective h).hom = f := rfl

lemma bijective_hom (e : X ≅ Y) (R) : Function.Bijective (e.hom (R := R)) :=
  ⟨Function.LeftInverse.injective (g := e.inv (R := R)) (inv_hom_apply e),
    fun y => ⟨_, hom_inv_apply e y⟩⟩

def prodIso {W : Space A} (e : X ≅ Y) (d : Z ≅ W) : X.prod Z ≅ Y.prod W where
  hom := e.hom.prod d.hom
  inv := e.inv.prod d.inv
  hom_inv_id := Hom.ext _ _ fun x => Prod.ext (inv_hom_apply e x.1) (inv_hom_apply d x.2)
  inv_hom_id := Hom.ext _ _ fun x => Prod.ext (hom_inv_apply e x.1) (hom_inv_apply d x.2)

def evalReg {R} (x : X R) : X.Reg →ₐ[A] R := (Fn.eval x).comp X.Reg.val

@[simp] lemma evalReg_apply {R} (x : X R) (s : X.Reg) : evalReg x s = s.val x := rfl

end Space

open Space

abbrev Spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Space A where
  pts R := B →ₐ[A] R
  map g x := g.comp (AlgHom.pi x)
  map_proj _ _ _ := rfl
  map_thenMap _ _ _ := rfl

namespace Spec

variable [Algebra A B] [Algebra A C]

def coord (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] (Spec A B).Fn where
  toFun b _ x := x b
  map_one' := Fn.ext _ _ fun x => map_one x
  map_zero' := Fn.ext _ _ fun x => map_zero x
  map_mul' b c := Fn.ext _ _ fun x => map_mul x b c
  map_add' b c := Fn.ext _ _ fun x => map_add x b c
  commutes' a := Fn.ext _ _ fun x => x.commutes a

@[simp] lemma coord_apply {R} (b : B) (x : Spec A B R) : coord A B b x = x b := rfl

lemma coord_mem (A : Type) [CommRing A] [Algebra A B] (b : B) :
    coord A B b ∈ (Spec A B).Reg :=
  fun _ _ => rfl

def reg (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] (Spec A B).Reg :=
  (coord A B).codRestrict _ (coord_mem A)

@[simp] lemma reg_val (A : Type) [CommRing A] [Algebra A B] (b : B) :
    (reg A B b).val = coord A B b := rfl

def lift (φ : B →ₐ[A] X.Reg) : X ⟶ Spec A B where
  app x := (evalReg x).comp φ
  natural g x := AlgHom.ext fun b => (φ b).prop ⟨g,x⟩

@[simp] lemma lift_apply (φ : B →ₐ[A] X.Reg) {R} (x : X R) (b : B) :
    lift φ x b = (φ b).val x := rfl

def homEquiv : (X ⟶ Spec A B) ≃ (B →ₐ[A] X.Reg) where
  toFun f := f.reg.comp (reg A B)
  invFun := lift
  left_inv _ := rfl
  right_inv _ := rfl

def map (φ : B →ₐ[A] C) : Spec A C ⟶ Spec A B where
  app x := x.comp φ
  natural _ _ := rfl

@[simp] lemma map_apply (φ : B →ₐ[A] C) {R} (x : Spec A C R) :
    map φ x = x.comp φ := rfl

def iso (e : B ≃ₐ[A] C) : Spec A C ≅ Spec A B where
  hom := map e.toAlgHom
  inv := map e.symm.toAlgHom
  hom_inv_id := Hom.ext _ _ fun x => AlgHom.ext fun b =>
    congrArg (fun c => x c) (e.apply_symm_apply b)
  inv_hom_id := Hom.ext _ _ fun x => AlgHom.ext fun b =>
    congrArg (fun c => x c) (e.symm_apply_apply b)

def taut (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    pt B ⟶ (Spec A B).base (algebraMap A B) where
  app {R} _ := ⟨algebraMap B R, fun _ => rfl⟩
  natural g _ := AlgHom.ext fun b => (g.commutes b).symm

def pair (B : Type) [CommRing B] [Algebra A B] (X : Space A) :
    X.base (algebraMap A B) ⟶ ((Spec A B).prod X).base (algebraMap A B) :=
  Hom.pair (toPt _ ≫ taut A B) (𝟙 _)

def chart {ι : Type} {R : ι → LR A} (x : ∀ i, X (R i)) :
    Spec A (∀ i, R i) ⟶ X where
  app g := X.map g x
  natural g y := X.map_thenMap y g x

@[simp] lemma chart_apply {ι : Type} {R : ι → LR A} (x : ∀ i, X (R i))
    {S} (g : Spec A (∀ i, R i) S) :
    chart x g = X.map g x := rfl

def atPt {R : LR A} (x : X R) : Spec A R ⟶ X where
  app f := X.mapOne f x
  natural g y := X.map_thenMap (fun i => Grid.one (y i)) g _

@[simp] lemma atPt_apply {R : LR A} (x : X R) {S} (f : Spec A R S) :
    atPt x f = X.mapOne f x := rfl

def ptIso (A : Type) [CommRing A] : pt A ≅ Spec A A where
  hom := taut A A
  inv := toPt _
  hom_inv_id := rfl
  inv_hom_id := Hom.ext _ _ fun x => AlgHom.ext fun a =>
    (x.commutes a).symm

end Spec

namespace Space

def IsAffine (X : Space A) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Nonempty (X ≅ Spec A B)

lemma IsAffine.of_iso (h : X.IsAffine) (e : X ≅ Y) : Y.IsAffine := by
  obtain ⟨B, _, _, ⟨d⟩⟩ := h
  exact ⟨B, _, _, ⟨e.symm ≪≫ d⟩⟩

lemma IsAffine.spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (Spec A B).IsAffine :=
  ⟨B, _, _, ⟨Iso.refl _⟩⟩

lemma IsAffine.pt (A : Type) [CommRing A] : (pt A).IsAffine :=
  ⟨A, _, _, ⟨Spec.ptIso A⟩⟩

variable {φ : A →+* B} {W : Space B}

def sigmaPts (f : W ⟶ X.base φ) : (Σ (R : LR B), W R) → Σ (R : LR A), X R :=
  fun ⟨R,x⟩ => ⟨R.restrict φ, f x⟩

def sigmaTest (f : W ⟶ X.base φ) :
    (Σ (R : LR B), W.Test R) → Σ (R : LR A), X.Test R :=
  fun ⟨R,t⟩ => ⟨R.restrict φ, (t.post f).restrict⟩

structure IsRelIso (f : W ⟶ X.base φ) : Prop where
  pts : Function.Bijective (sigmaPts f)
  tests : Function.Surjective (sigmaTest f)

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Const.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y Z : Space A}

theorem ProperConnected.of_retract [X.ProperConnected] (i : Y ⟶ X) (p : X ⟶ Y)
    (h : i ≫ p = 𝟙 Y) : Y.ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    have hh := reg_const ((p.base φ).comap_reg hs) (i.base φ x) (i.base φ y)
    change s ((i ≫ p).base φ x) = s ((i ≫ p).base φ y) at hh
    rw [h] at hh
    exact hh

theorem ProperConnected.of_iso [X.ProperConnected] (e : X ≅ Y) : Y.ProperConnected :=
  ProperConnected.of_retract e.inv e.hom e.inv_hom_id

variable {ι : Type} {F : ι → Space A} {R : LR A}

open Filter

end Conjectures.Bsd.SeedEcTower.AG.Space

end

end

end


/- Adapted from EC/AG/Bundle.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {m n p : Type}

namespace Mat

section

variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S] (φ : F)

lemma map_zero : (0 : Matrix m n R).map φ = 0 :=
  Matrix.map_zero _ (root_map_zero φ)

lemma map_one [DecidableEq m] : (1 : Matrix m m R).map φ = 1 :=
  Matrix.map_one _ (root_map_zero φ) (root_map_one_b φ)

lemma map_add (x y : Matrix m n R) : (x + y).map φ = x.map φ + y.map φ :=
  Matrix.map_add _ (root_map_add φ) _ _

lemma map_smul (r : R) (x : Matrix m n R) : (r • x).map φ = φ r • x.map φ := by
  ext
  exact map_mul φ _ _

end

lemma fn_ext {f g : Matrix m n X.Fn}
    (h : ∀ {R} (x : X R), f.map (Fn.eval x) = g.map (Fn.eval x)) : f = g := by
  apply Matrix.ext; intro i j; apply Fn.ext; intro R x
  exact Matrix.ext_iff.mpr (h x) i j

def fn (f : ∀ {R}, X R → Matrix m n R) : Matrix m n X.Fn :=
  Matrix.of fun i j => fun _ x => f x i j

@[simp] lemma fn_eval (f : ∀ {R}, X R → Matrix m n R) {R} (x : X R) :
    (fn f).map (Fn.eval x) = f x := rfl

end Mat

namespace Grid

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

def mat (M : ∀ i, Matrix m n (R i)) : Matrix m n S :=
  Matrix.of fun j k => g fun i => M i j k

lemma mat_apply (M : ∀ i, Matrix m n (R i)) (j k) :
    g.mat M j k = g (fun i => M i j k) := rfl

@[simp] lemma mat_one [DecidableEq m] :
    g.mat (fun _ => (1 : Matrix m m _)) = 1 := by
  ext j k
  simp only [mat_apply, Matrix.one_apply]
  split
  · exact map_one g
  · exact map_zero g

lemma mat_mul [Fintype n] (M : ∀ i, Matrix m n (R i)) (N : ∀ i, Matrix n p (R i)) :
    g.mat (fun i => M i * N i) = g.mat M * g.mat N := by
  ext j k
  simp only [mat_apply, Matrix.mul_apply]
  simp_rw [← map_mul, ← map_sum]
  congr 1
  ext
  simp

lemma mat_smul (r : ∀ i, R i) (M : ∀ i, Matrix m n (R i)) :
    g.mat (fun i => r i • M i) = g r • g.mat M := by
  ext j k
  exact map_mul g r _

end Grid

structure Bundle (X : Space A) (m : Type) [Fintype m] [DecidableEq m] where
  act : ∀ {S} (_ : X.Test S), Matrix m m S
  unit {S} (t : X.Test S) : IsUnit (act t)
  proj {ι : Type} (R : ι → LR A) (i : ι) (x) :
    act ⟨.proj R i,x⟩ = 1
  comp {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x) :
    act ⟨.thenMap f g,x⟩ =
      act ⟨g,fun j => X.map (f j) x⟩ * g.mat (fun j => act ⟨f j,x⟩)

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

namespace Bundle

lemma ext {V W : Bundle X m}
    (h : ∀ {S} (t : X.Test S), V.act t = W.act t) : V = W := by
  cases V; cases W; congr; funext S t; exact h _

def free (X : Space A) (m : Type) [Fintype m] [DecidableEq m] : Bundle X m where
  act _ := 1
  unit _ := isUnit_one
  proj _ _ _ := rfl
  comp _ _ _ := by simp

@[simp] lemma free_act {S} (t : X.Test S) : (free X m).act t = 1 := rfl

variable (V : Bundle X m) (W : Bundle X n) (P : Bundle X p)

def hom : Submodule X.Reg (Matrix n m X.Fn) := by
  refine { carrier := {f | ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt * V.act t = W.act t * f.map t.src},
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro f g h k S t
    rw [Mat.map_add, Mat.map_add, Matrix.add_mul, Matrix.mul_add, h t, k t]
  · intro S t; rw [Mat.map_zero, Mat.map_zero, Matrix.zero_mul, Matrix.mul_zero]
  · intro r f h S t
    change (r.val • f).map t.tgt * _ = _ * (r.val • f).map t.src
    rw [Mat.map_smul, Mat.map_smul, Matrix.smul_mul, Matrix.mul_smul, h t, r.property t]

abbrev sects : Submodule X.Reg (Matrix m Unit X.Fn) := (free X Unit).hom V

lemma one_mem : 1 ∈ V.hom V := by
  intro S t
  rw [Mat.map_one, Mat.map_one, Matrix.one_mul, Matrix.mul_one]

variable {V W P} {f : Matrix n m X.Fn}

lemma mem_hom : f ∈ V.hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt * V.act t = W.act t * f.map t.src := Iff.rfl

lemma mem_hom_grid : f ∈ V.hom W ↔
    ∀ {ι : Type} {R : ι → LR A} {S} (g : Grid R S) (x),
      f.map (Fn.eval (X.map g x)) * V.act ⟨g,x⟩ =
        W.act ⟨g,x⟩ * g.mat (fun i => f.map (Fn.eval (x i))) :=
  ⟨fun h _ _ _ g x => h ⟨g,x⟩, fun h _ t => h t.grid t.x⟩

lemma mem_from_free : f ∈ (free X m).hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt = W.act t * f.map t.src := by
  simp [mem_hom]

lemma mem_sects {s : Matrix m Unit X.Fn} : s ∈ V.sects ↔
    ∀ ⦃S⦄ (t : X.Test S), s.map t.tgt = V.act t * s.map t.src := mem_from_free

lemma mem_free_free : f ∈ (free X m).hom (free X n) ↔ ∀ i j, f i j ∈ X.Reg := by
  simp only [mem_from_free, free_act, Matrix.one_mul]
  exact ⟨fun h i j _ t => Matrix.ext_iff.mpr (h t) i j,
    fun h _ t => Matrix.ext fun i j => h i j t⟩

lemma mul_mem {g : Matrix p n X.Fn} (hg : g ∈ W.hom P) (hf : f ∈ V.hom W) :
    g * f ∈ V.hom P := by
  intro S t
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, hf t,
    ← Matrix.mul_assoc, hg t, Matrix.mul_assoc]

lemma inv_mem (hf : f ∈ V.hom W) {g : Matrix m n X.Fn}
    (h : g * f = 1) (k : f * g = 1) : g ∈ W.hom V := by
  intro S t
  calc
    _ = (g.map t.tgt * W.act t) * (f * g).map t.src := by rw [k, Mat.map_one, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W.act t),
        ← hf t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, h,
        Mat.map_one, Matrix.one_mul]

variable (V)

def pull (u : Y ⟶ X) : Bundle Y m where
  act t := V.act (t.post u)
  unit _ := V.unit _
  proj _ _ _ := V.proj ..
  comp {ι κ R S T} g h x := by
    change V.act ⟨.thenMap g h, fun i => u (x i)⟩ =
      V.act ⟨h,fun j => u (Y.map (g j) x)⟩ * _
    rw [V.comp]
    simp_rw [u.natural]

section

variable (act : ∀ {S} (_ : X.Test S), Matrix m m S)

def UnitLaw : Prop := ∀ {S} (t : X.Test S), IsUnit (act t)

def ProjLaw : Prop := ∀ {ι : Type} (R : ι → LR A) (i : ι) (x),
    act ⟨.proj R i,x⟩ = 1

def CompLaw : Prop := ∀ {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x),
    act ⟨.thenMap f g,x⟩ =
      act ⟨g,fun j => X.map (f j) x⟩ * g.mat (fun j => act ⟨f j,x⟩)

abbrev mkFast (h : UnitLaw act) (k : ProjLaw act) (l : CompLaw act) : Bundle X m :=
  @Bundle.mk _ _ _ _ _ _ @act
    (@id (UnitLaw act) @h) (@id (ProjLaw act) @k) (@id (CompLaw act) @l)

end

def base (φ : A →+* B) : Bundle (X.base φ) m :=
  mkFast (fun t => V.act t.restrict) (fun _ => V.unit _) (fun _ _ _ => V.proj ..)
    (fun g h x => V.comp (fun j => (g j).restrict φ) (h.restrict φ) x)

@[simp] lemma pull_act (u : Y ⟶ X) {S} (t : Y.Test S) :
    (V.pull u).act t = V.act (t.post u) := rfl

lemma base_act (φ : A →+* B) {S} (t : (X.base φ).Test S) :
    (V.base φ).act t = V.act t.restrict := rfl

lemma pull_free (u : Y ⟶ X) : (free X m).pull u = free Y m := rfl

lemma base_free (φ : A →+* B) : (free X m).base φ = free (X.base φ) m := rfl

variable {V}

lemma comap_mem (u : Y ⟶ X) (hf : f ∈ V.hom W) :
    f.map u.comap ∈ (V.pull u).hom (W.pull u) := by
  intro S t
  rw [show (f.map u.comap).map t.tgt = f.map (t.post u).tgt from
    Matrix.ext (fun _ _ => (t.tgt_post u _).symm)]
  exact hf _

lemma extend_mem (φ : A →+* B) (hf : f ∈ V.hom W) :
    f.map (X.extend φ) ∈ (V.base φ).hom (W.base φ) :=
  fun _ t => hf t.restrict

def mulLeft (hf : f ∈ V.hom W) (P : Bundle X p) :
    P.hom V →ₗ[X.Reg] P.hom W where
  toFun s := ⟨f * s.val, mul_mem hf s.property⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add ..)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul ..)

def mulRight (hf : f ∈ V.hom W) (P : Bundle X p) :
    W.hom P →ₗ[X.Reg] V.hom P where
  toFun s := ⟨s.val * f, mul_mem s.property hf⟩
  map_add' _ _ := Subtype.ext (Matrix.add_mul ..)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul ..)

variable (V W)

def homPull (u : Y ⟶ X) : V.hom W →ₗ[A] (V.pull u).hom (W.pull u) where
  toFun s := ⟨s.val.map u.comap, comap_mem u s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homBase (φ : A →+* B) : V.hom W →ₛₗ[φ] (V.base φ).hom (W.base φ) where
  toFun s := ⟨s.val.map (X.extend φ), extend_mem φ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Γpull (u : Y ⟶ X) : V.sects →ₗ[A] (V.pull u).sects :=
  homPull (free X Unit) V u

def Γbase (φ : A →+* B) : V.sects →ₛₗ[φ] (V.base φ).sects :=
  homBase (free X Unit) V φ

variable {V W}

def Γmap (hf : f ∈ V.hom W) : V.sects →ₗ[A] W.sects :=
  (mulLeft hf (free X Unit)).restrictScalars A

@[simp] lemma mulLeft_val (hf : f ∈ V.hom W) (s : P.hom V) :
    (mulLeft hf P s).val = f * s.val := rfl

@[simp] lemma mulRight_val (hf : f ∈ V.hom W) (s : W.hom P) :
    (mulRight hf P s).val = s.val * f := rfl

@[simp] lemma homPull_val (u : Y ⟶ X) (s : V.hom W) :
    (homPull V W u s).val = s.val.map u.comap := rfl

@[simp] lemma homBase_val (φ : A →+* B) (s : V.hom W) :
    (homBase V W φ s).val = s.val.map (X.extend φ) := rfl

@[simp] lemma Γpull_val (u : Y ⟶ X) (s : V.sects) :
    (Γpull V u s).val = s.val.map u.comap := rfl

@[simp] lemma Γbase_val (φ : A →+* B) (s : V.sects) :
    (Γbase V φ s).val = s.val.map (X.extend φ) := rfl

@[simp] lemma Γmap_val (hf : f ∈ V.hom W) (s : V.sects) :
    (Γmap hf s).val = f * s.val := rfl

variable (V)

def twist (L : Line X) : Bundle X m where
  act {S} t := (L.act t : S) • V.act t
  unit {S} t := by
    rw [Algebra.smul_def]
    exact ((L.act t).isUnit.map (algebraMap S _)).mul (V.unit t)
  proj R i x := by rw [V.proj, L.proj, one_smul]
  comp g h x := by
    rw [V.comp, L.comp, Grid.mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

@[simp] lemma twist_act (L : Line X) {S} (t : X.Test S) :
    (V.twist L).act t = (L.act t : S) • V.act t := rfl

lemma twist_zero : V.twist 0 = V := ext fun _ => one_smul _ _

lemma twist_twist (L M : Line X) : (V.twist L).twist M = V.twist (L+M) := by
  apply ext
  intro S t
  rw [twist_act, twist_act, twist_act, smul_smul, mul_comm]
  rfl

lemma pull_twist (L : Line X) (u : Y ⟶ X) :
    (V.twist L).pull u = (V.pull u).twist (L.pull u) := rfl

lemma base_twist (L : Line X) (φ : A →+* B) :
    (V.twist L).base φ = (V.base φ).twist (L.base φ) := rfl

variable {V}

lemma twist_mem (L : Line X) (hf : f ∈ V.hom W) :
    f ∈ (V.twist L).hom (W.twist L) := by
  intro S t
  rw [twist_act, twist_act, Matrix.mul_smul, Matrix.smul_mul, hf t]

lemma hom_twist_twist (V : Bundle X m) (W : Bundle X n) (L : Line X) :
    (V.twist L).hom (W.twist L) = V.hom W := by
  apply le_antisymm
  · intro f hf
    simpa only [twist_twist, add_neg_cancel, twist_zero] using twist_mem (-L) hf
  · exact fun _ hf => twist_mem L hf

lemma smul_mem {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) (hf : f ∈ V.hom W) :
    s • f ∈ V.hom (W.twist L) := by
  intro S t
  rw [Mat.map_smul, Mat.map_smul, twist_act, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hf t, hs t]

lemma twist_left (V : Bundle X m) (W : Bundle X n) (L : Line X) :
    (V.twist L).hom W = V.hom (W.twist (-L)) := by
  rw [← hom_twist_twist (V.twist L) W (-L), twist_twist, add_neg_cancel, twist_zero]

end Bundle

namespace Line

open Bundle

variable (L M : Line X)

def bundle : Bundle X Unit where
  act t := Matrix.of fun _ _ => (L.act t).val
  unit t := by
    rw [show Matrix.of (fun (_ _ : Unit) => (L.act t).val) =
      (L.act t).val • 1 by ext; simp]
    exact ((free X Unit).twist L).unit t
  proj _ _ _ := Matrix.ext fun _ _ => L.proj ..
  comp _ _ _ := by
    ext
    simp [Matrix.mul_apply]
    exact L.comp ..

@[simp] lemma bundle_act {S} (t : X.Test S) (i j : Unit) :
    L.bundle.act t i j = (L.act t : S) := rfl

lemma bundle_zero : (0 : Line X).bundle = free X Unit := rfl

lemma pull_bundle (u : Y ⟶ X) :
    L.bundle.pull u = (L.pull u).bundle := rfl

lemma base_bundle (φ : A →+* B) :
    L.bundle.base φ = (L.base φ).bundle := rfl

lemma twist_bundle : L.bundle.twist M = (M+L).bundle := rfl

lemma mem_bundle_sects {s : Matrix Unit Unit X.Fn} :
    s ∈ L.bundle.sects ↔ s () () ∈ L.sects := by
  simp [Bundle.mem_sects, mem_sects, ← Matrix.ext_iff, Matrix.mul_apply]
  exact ⟨fun h _ t => h t (), fun h _ t _ => h t⟩

lemma free_twist : (free X Unit).twist L = L.bundle := by
  rw [← bundle_zero, twist_bundle, add_zero]

lemma hom_bundle_left (V : Bundle X m) :
    L.bundle.hom V = (V.twist (-L)).sects := by
  rw [← free_twist, twist_left]

lemma mem_bundle_hom {s : Matrix Unit Unit X.Fn} :
    s ∈ L.bundle.hom M.bundle ↔ s () () ∈ (M-L).sects := by
  rw [hom_bundle_left, twist_bundle, mem_bundle_sects, sub_eq_add_neg, add_comm]

def sectsEquivReg : L.sects ≃ₗ[X.Reg] L.bundle.sects where
  toFun s := ⟨Matrix.of fun _ _ => s.val, (mem_bundle_sects L).mpr s.property⟩
  invFun s := ⟨s.val () (), (mem_bundle_sects L).mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectsEquiv : L.sects ≃ₗ[A] L.bundle.sects :=
  L.sectsEquivReg.restrictScalars A

@[simp] lemma sectsEquiv_val (s : L.sects) :
    (L.sectsEquiv s).val = Matrix.of fun _ _ => s.val := rfl

@[simp] lemma sectsEquiv_symm_val (s : L.bundle.sects) :
    (L.sectsEquiv.symm s).val = s.val () () := rfl

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Grid.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {ι κ : Type} {R : ι → LR A} {S : LR A}
  {m : Type} [Fintype m] [DecidableEq m]

namespace Grid

def pre (R : ι → LR A) (a : κ → ι) (g : Grid (fun j => R (a j)) S) : Grid R S :=
  thenMap (fun j => proj R (a j)) g

@[simp] lemma pre_apply (a : κ → ι) (g : Grid (fun j => R (a j)) S) (x : ∀ i, R i) :
    pre R a g x = g (fun j => x (a j)) := rfl

end Grid

section reindex

variable (a : κ → ι) (g : Grid (fun j => R (a j)) S) (x : ∀ i, X (R i))

@[simp] lemma Space.map_pre :
    X.map (Grid.pre R a g) x = X.map g (fun j => x (a j)) := by
  simp [Grid.pre]

@[simp] lemma Bundle.act_pre (V : Bundle X m) :
    V.act ⟨Grid.pre R a g,x⟩ = V.act ⟨g,fun j => x (a j)⟩ := by
  simp [Grid.pre, V.comp, V.proj]

@[simp] lemma Line.act_pre (L : Line X) :
    L.act ⟨Grid.pre R a g,x⟩ = L.act ⟨g,fun j => x (a j)⟩ :=
  Units.ext (Matrix.ext_iff.mpr (L.bundle.act_pre a g x) () ())

end reindex

namespace Grid

def Large (g : Grid R S) (p : ι → Prop) : Prop :=
  ∃ h : Grid (fun i : Subtype p => R i) S, g = Grid.pre R Subtype.val h

lemma large_of_unit (g : Grid R S) (p : ι → Prop) (x : ∀ i, R i)
    (h : IsUnit (g x)) (hx : ∀ i, ¬ p i → x i = 0) : g.Large p := by
  classical
  let z (y : ∀ i : Subtype p, R i) (i : ι) : R i :=
    if hi : p i then y ⟨i,hi⟩ else 0
  have e (y : ∀ i, R i) : g y = g (z (fun i => y i)) := by
    apply h.mul_left_cancel
    rw [← map_mul, ← map_mul]
    congr 1
    ext i
    by_cases hi : p i
    · simp [z, hi]
    · simp [hx _ hi]
  let f : Grid (fun i : Subtype p => R i) S := {
    toFun y := g (z y)
    map_zero' := (e 0).symm.trans (map_zero g)
    map_one' := (e 1).symm.trans (map_one g)
    commutes' a := (e _).symm.trans (g.commutes a)
    map_add' _ _ := by
      rw [← map_add]; congr 1; ext i; by_cases hi : p i <;> simp [z,hi]
    map_mul' _ _ := by
      rw [← map_mul]; congr 1; ext i; by_cases hi : p i <;> simp [z,hi]
  }
  exact ⟨f, AlgHom.ext e⟩

lemma exists_large {J : Type*} [Finite J] (g : Grid R S)
    (p : J → ι → Prop) (h : ∀ i, ∃ j, p j i) : ∃ j, g.Large (p j) := by
  classical
  choose a ha using h
  let := Fintype.ofFinite J
  let e (j : J) (i : ι) : R i := if a i = j then 1 else 0
  have : ∑ j, e j = (1 : ∀ i, R i) := by ext; simp [e]
  have : IsUnit (∑ j, g (e j)) := by rw [← map_sum, this, map_one]; exact isUnit_one
  obtain ⟨j,_,u⟩ := IsLocalRing.exists_of_isUnit_sum this
  refine ⟨j, g.large_of_unit _ _ u (fun i hi => ?_)⟩
  exact ite_eq_right (by rintro rfl; exact hi (ha i))

lemma arity_nonempty (g : Grid R S) : Nonempty ι := by
  by_contra! h
  exact zero_ne_one (α := S) (by rw [← map_zero g, ← map_one g, Subsingleton.elim 0 1])

end Grid

section covers

variable {J : Type*} [Finite J] {W : J → Space A}
  (u : ∀ j, W j ⟶ X)
  (cov : ∀ ⦃T⦄ (x : X T), ∃ j y, u j y = x)

include cov

lemma Space.exists_lift_grid (g : Grid R S) (x : ∀ i, X (R i)) :
    ∃ (j : J) (k : Type) (a : k → ι) (d : Grid (fun i => R (a i)) S)
      (y : ∀ i, W j (R (a i))),
      g = Grid.pre R a d ∧ (fun i => x (a i)) = fun i => u j (y i) := by
  let p (j : J) (i : ι) := ∃ y, u j y = x i
  obtain ⟨j,d,e⟩ := g.exists_large p (fun i => cov (x i))
  have : ∀ i : Subtype (p j), ∃ y, u j y = x i := fun i => i.2
  choose y hy using this
  exact ⟨j, _, Subtype.val, d, y, e, (funext hy).symm⟩

lemma Space.natural_of_cover (f : ∀ {T}, X T → Y T) (F : ∀ j, W j ⟶ Y)
    (h : ∀ j {T} (y : W j T), f (u j y) = F j y)
    (g : Grid R S) (x : ∀ i, X (R i)) :
    f (X.map g x) = Y.map g (fun i => f (x i)) := by
  obtain ⟨j,k,a,d,y,rfl,e⟩ := exists_lift_grid u cov g x
  rw [map_pre, map_pre, e, ← (u j).natural, h, (F j).natural]
  congr 1
  funext i
  exact (h j (y i)).symm.trans (congrArg f (congrFun e i).symm)

variable {n : Type} [Fintype n] [DecidableEq n] {V : Bundle X m} {P : Bundle X n}

lemma Bundle.mem_hom_of_family {f : Matrix n m X.Fn}
    (hf : ∀ j, f.map (u j).comap ∈ (V.pull (u j)).hom (P.pull (u j))) :
    f ∈ V.hom P := by
  rw [mem_hom_grid]
  intro ι R S g x
  obtain ⟨j,k,a,d,y,rfl,e⟩ := exists_lift_grid u cov g x
  rw [map_pre, act_pre, act_pre]
  suffices ∀ z : ∀ i, X (R (a i)), z = (fun i => u j (y i)) →
     f.map (Fn.eval (X.map d z)) * V.act ⟨d,z⟩ =
       P.act ⟨d,z⟩ * d.mat (fun i => f.map (Fn.eval (z i))) from this _ e
  rintro _ rfl
  rw [← (u j).natural]
  exact mem_hom_grid.mp (hf j) d y

lemma Line.mem_sects_of_family {L : Line X} {s : X.Fn}
    (hs : ∀ j, (u j).comap s ∈ (L.pull (u j)).sects) :
    s ∈ L.sects := by
  let f : Matrix Unit Unit X.Fn := Matrix.of fun _ _ => s
  apply (L.mem_bundle_sects (s := f)).mp
  exact Bundle.mem_hom_of_family u cov fun j => ((L.pull (u j)).mem_bundle_sects).mpr (hs j)

end covers

section

variable {n : Type} [Fintype n] [DecidableEq n] {V : Bundle X m} {P : Bundle X n}
  {f : Matrix n m X.Fn} {L : Line X} {s : X.Fn}

lemma Bundle.mem_hom_of_surjective (u : Y ⟶ X)
    (h : ∀ T, Function.Surjective (u (R := T)))
    (hf : f.map u.comap ∈ (V.pull u).hom (P.pull u)) : f ∈ V.hom P :=
  Bundle.mem_hom_of_family (W := fun _ : Unit => Y) (fun _ => u)
    (fun T x => ⟨(), h T x⟩) (fun _ => hf)

lemma Line.mem_sects_of_surjective (u : Y ⟶ X)
    (h : ∀ T, Function.Surjective (u (R := T)))
    (hs : u.comap s ∈ (L.pull u).sects) : s ∈ L.sects :=
  Line.mem_sects_of_family (W := fun _ : Unit => Y) (fun _ => u)
    (fun T x => ⟨(), h T x⟩) (fun _ => hs)

variable {J : Type*} (U : J → X.Subspace)
  (cov : ∀ ⦃T⦄ (x : X T), ∃ j, U j x)

include cov

lemma Space.Subspace.exists_lift ⦃T⦄ (x : X T) : ∃ j y, (U j).ι y = x := by
  obtain ⟨j,h⟩ := cov x
  exact ⟨j, ⟨x,h⟩, rfl⟩

variable [Finite J]

lemma Bundle.mem_hom_of_cover
    (hf : ∀ j, f.map (U j).ι.comap ∈ (V.pull (U j).ι).hom (P.pull (U j).ι)) :
    f ∈ V.hom P :=
  Bundle.mem_hom_of_family (fun j => (U j).ι) (Subspace.exists_lift U cov) hf

lemma Line.mem_sects_of_cover
    (hs : ∀ j, (U j).ι.comap s ∈ (L.pull (U j).ι).sects) :
    s ∈ L.sects :=
  Line.mem_sects_of_family (fun j => (U j).ι) (Subspace.exists_lift U cov) hs

lemma Space.mem_Reg_of_cover
    (hs : ∀ j, (U j).ι.comap s ∈ (U j).space.Reg) : s ∈ X.Reg :=
  Line.mem_zero.mp (Line.mem_sects_of_cover U cov (fun j => Line.mem_zero.mpr (hs j)))

end

namespace Space.Subspace

def image (u : Y ⟶ X) : X.Subspace where
  mem x := ∃ y, u y = x
  map_mem g _ h := by
    choose y e using h
    exact ⟨Y.map g y, (u.natural g y).trans (congrArg _ (funext e))⟩

lemma image_apply (u : Y ⟶ X) {T} (x : X T) : image u x ↔ ∃ y, u y = x := Iff.rfl

def equalizer (u v : X ⟶ Y) : X.Subspace where
  mem x := u x = v x
  map_mem g _ h := by rw [u.natural, v.natural]; exact congrArg _ (funext h)

@[simp] lemma equalizer_apply (u v : X ⟶ Y) {T} (x : X T) :
    equalizer u v x ↔ u x = v x := Iff.rfl

instance : OrderBot X.Subspace where
  bot := ⟨fun _ => False, fun g _ h => h g.arity_nonempty.some⟩
  bot_le _ _ _ := False.elim

@[simp] lemma bot_apply {T} (x : X T) : ¬ (⊥ : X.Subspace) x := id

lemma map_mem_of_large (U : X.Subspace) (g : Grid R S) (x : ∀ i, X (R i))
    (h : g.Large (fun i => U (x i))) : U (X.map g x) := by
  obtain ⟨d,rfl⟩ := h
  rw [map_pre]
  exact U.map_mem d (fun i => i.2)

instance : SemilatticeSup X.Subspace where
  sup U V := {
    mem x := U x ∨ V x
    map_mem g x h := by
      let W : Bool → X.Subspace | false => U | true => V
      have : ∀ i, ∃ b, W b (x i) := fun i =>
        (h i).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
      obtain ⟨b,hb⟩ := g.exists_large _ this
      cases b
      · exact .inl (U.map_mem_of_large g x hb)
      · exact .inr (V.map_mem_of_large g x hb)
  }
  le_sup_left _ _ _ _ := Or.inl
  le_sup_right _ _ _ _ := Or.inr
  sup_le _ _ _ h k _ x a := Or.elim a (h x) (k x)

@[simp] lemma sup_apply (U V : X.Subspace) {T} (x : X T) :
    (U ⊔ V : X.Subspace) x ↔ U x ∨ V x := Iff.rfl

instance : DistribLattice X.Subspace where
  le_sup_inf U V W _ x := by simp [or_and_left]

instance : BoundedOrder X.Subspace where

end Space.Subspace

section unary

variable {T : LR A}

lemma Space.map_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    X.map (f.comp g) x = X.mapOne f (X.map g x) :=
  X.map_thenMap (fun _ => g) (.one f) x

variable {D : LR A}

lemma Space.mapOne_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    X.mapOne (g.comp f) x = X.mapOne g (X.mapOne f x) :=
  X.map_post (.one f) g (fun _ => x)

namespace Space

def Test.one (f : D →ₐ[A] S) (x : X D) : X.Test S := ⟨.one f,fun _ => x⟩

lemma Test.src_one (f : D →ₐ[A] S) (x : X D) (s : X.Fn) :
    (Test.one f x).src s = f (s x) := rfl

lemma Test.tgt_one (f : D →ₐ[A] S) (x : X D) (s : X.Fn) :
    (Test.one f x).tgt s = s (X.mapOne f x) := rfl

end Space

namespace Bundle

variable (V : Bundle X m)

lemma act_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    V.act ⟨f.comp g,x⟩ = V.act (.one f (X.map g x)) * (V.act ⟨g,x⟩).map f :=
  V.comp (fun _ => g) (.one f) x

@[simp] lemma act_one_id (x : X D) : V.act (.one (.id A D) x) = 1 :=
  V.proj (fun _ : Unit => D) () _

lemma act_one_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    V.act (.one (g.comp f) x) =
      V.act (.one g (X.mapOne f x)) * (V.act (.one f x)).map g :=
  V.act_post (.one f) g (fun _ => x)

lemma map_sect_one {s : Matrix m Unit X.Fn} (hs : s ∈ V.sects)
    (f : D →ₐ[A] S) (x : X D) :
    s.map (Fn.eval (X.mapOne f x)) =
      V.act (.one f x) * (s.map (Fn.eval x)).map f :=
  mem_sects.mp hs (.one f x)

end Bundle

namespace Line

variable (L : Line X)

lemma act_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    (L.act ⟨f.comp g,x⟩ : T) =
      (L.act (.one f (X.map g x)) : T) * f (L.act ⟨g,x⟩) :=
  L.comp (fun _ => g) (.one f) x

@[simp] lemma act_one_id (x : X D) : L.act (.one (.id A D) x) = 1 :=
  Units.ext (L.proj (fun _ : Unit => D) () _)

lemma act_one_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    (L.act (.one (g.comp f) x) : T) =
      (L.act (.one g (X.mapOne f x)) : T) * g (L.act (.one f x)) :=
  L.act_post (.one f) g (fun _ => x)

lemma map_sect_one {s : X.Fn} (hs : s ∈ L.sects) (f : D →ₐ[A] S) (x : X D) :
    s (X.mapOne f x) = (L.act (.one f x) : S) * f (s x) :=
  hs (.one f x)

end Line

variable {P : ι → LR A}

def Grid.preOne (g : Grid P S) (f : ∀ i, R i →ₐ[A] P i) : Grid R S :=
  Grid.thenMap (fun i => (f i).comp (Grid.proj R i)) g

variable (g : Grid P S) (f : ∀ i, R i →ₐ[A] P i) (x : ∀ i, X (R i))

@[simp] lemma Grid.preOne_apply (z : ∀ i, R i) :
    g.preOne f z = g (fun i => f i (z i)) := rfl

lemma Space.map_preOne :
    X.map (g.preOne f) x = X.map g (fun i => X.mapOne (f i) (x i)) := by
  simp [Grid.preOne, map_post]

lemma Bundle.act_preOne (V : Bundle X m) :
    V.act ⟨g.preOne f,x⟩ =
      V.act ⟨g,fun i => X.mapOne (f i) (x i)⟩ *
        g.mat (fun i => V.act (.one (f i) (x i))) := by
  simp [Grid.preOne, V.comp, act_post, map_post, V.proj]

lemma Line.act_preOne (L : Line X) :
    (L.act ⟨g.preOne f,x⟩ : S) =
      (L.act ⟨g,fun i => X.mapOne (f i) (x i)⟩ : S) *
        g (fun i => L.act (.one (f i) (x i))) := by
  simp [Grid.preOne, L.comp, act_post, map_post, L.proj]

end unary

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Frame.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {m n : Type} [Fintype m] [DecidableEq m]

namespace Mat

section

variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S]
  {f : Matrix m m R}

lemma unit_det (u : IsUnit f) : IsUnit f.det := (Matrix.isUnit_iff_isUnit_det _).mp u

lemma inv_mul (u : IsUnit f) : f⁻¹ * f = 1 := Matrix.nonsing_inv_mul _ (unit_det u)

lemma mul_inv (u : IsUnit f) : f * f⁻¹ = 1 := Matrix.mul_nonsing_inv _ (unit_det u)

lemma cancel_left (u : IsUnit f) {g h : Matrix m n R} (e : f*g = f*h) : g = h := by
  simpa only [← Matrix.mul_assoc, inv_mul u, Matrix.one_mul] using congrArg (f⁻¹ * ·) e

lemma cancel_right (u : IsUnit f) {g h : Matrix n m R} (e : g*f = h*f) : g = h := by
  simpa only [Matrix.mul_assoc, mul_inv u, Matrix.mul_one] using congrArg (· * f⁻¹) e

lemma map_unit (φ : F) (u : IsUnit f) : IsUnit (f.map φ) :=
  u.map ((φ : R →+* S).mapMatrix)

lemma map_inv (φ : F) (u : IsUnit f) : f⁻¹.map φ = (f.map φ)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, inv_mul u, map_one]

end

lemma isUnit_fn {f : Matrix m m X.Fn} :
    IsUnit f ↔ ∀ ⦃R⦄ (x : X R), IsUnit (f.map (Fn.eval x)) := by
  refine ⟨fun u _ _ => map_unit _ u, fun h => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Fn.isUnit_iff]
  intro R x
  change IsUnit (Fn.eval x f.det)
  rw [AlgHom.map_det]
  exact unit_det (h x)

end Mat

namespace Bundle

structure Frame (V : Bundle X m) (e : Matrix m m X.Fn) : Prop where
  mem : e ∈ (free X m).hom V
  unit : IsUnit e

namespace Frame

variable {V : Bundle X m} {e : Matrix m m X.Fn}

lemma one : (free X m).Frame 1 := ⟨one_mem _, isUnit_one⟩

lemma inv_mul (h : V.Frame e) : e⁻¹ * e = 1 := Mat.inv_mul h.unit

lemma mul_inv (h : V.Frame e) : e * e⁻¹ = 1 := Mat.mul_inv h.unit

lemma inv_mem (h : V.Frame e) : e⁻¹ ∈ V.hom (free X m) :=
  Bundle.inv_mem h.mem h.inv_mul h.mul_inv

lemma pull (h : V.Frame e) (u : Y ⟶ X) : (V.pull u).Frame (e.map u.comap) :=
  ⟨(comap_mem u h.mem : _), Mat.map_unit _ h.unit⟩

lemma base (h : V.Frame e) (φ : A →+* B) :
    (V.base φ).Frame (e.map (X.extend φ)) :=
  ⟨(extend_mem φ h.mem : _), Mat.map_unit _ h.unit⟩

variable [Fintype n] [DecidableEq n] {W : Bundle X n} {d : Matrix n n X.Fn}

lemma mem_iff (he : V.Frame e) (hd : W.Frame d) (f : Matrix n m X.Fn) :
    f ∈ V.hom W ↔ ∀ i j, (d⁻¹ * f * e) i j ∈ X.Reg := by
  rw [← mem_free_free]
  refine ⟨fun h => mul_mem (mul_mem hd.inv_mem h) he.mem, fun h => ?_⟩
  have k := mul_mem (mul_mem hd.mem h) he.inv_mem
  rwa [← Matrix.mul_assoc d, ← Matrix.mul_assoc d, hd.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, he.mul_inv, Matrix.mul_one] at k

end Frame

end Bundle

namespace Line

structure Frame (L : Line X) (s : X.Fn) : Prop where
  mem : s ∈ L.sects
  unit : IsUnit s

namespace Frame

variable {L M : Line X} {s t : X.Fn}

lemma one : (0 : Line X).Frame 1 := ⟨one_mem, isUnit_one⟩

lemma mul (h : L.Frame s) (k : M.Frame t) : (L+M).Frame (s*t) :=
  ⟨mul_mem h.mem k.mem, h.unit.mul k.unit⟩

open scoped Ring

lemma inv (h : L.Frame s) : (-L).Frame s⁻¹ʳ :=
  ⟨inv_mem_of_mul h.mem (Ring.mul_inverse_cancel _ h.unit), h.unit.ringInverse⟩

lemma pull (h : L.Frame s) (u : Y ⟶ X) : (L.pull u).Frame (u.comap s) :=
  ⟨L.comap_mem u h.mem, h.unit.map u.comap⟩

lemma base (h : L.Frame s) (φ : A →+* B) :
    (L.base φ).Frame (X.extend φ s) :=
  ⟨L.extend_mem φ h.mem, h.unit.map (X.extend φ)⟩

lemma bundle_iff {e : Matrix Unit Unit X.Fn} :
    L.bundle.Frame e ↔ L.Frame (e () ()) := by
  constructor
  · intro h
    exact ⟨(L.mem_bundle_sects).mp h.mem, by simpa using Mat.unit_det h.unit⟩
  · intro h
    exact ⟨(L.mem_bundle_sects).mpr h.mem, (Matrix.isUnit_iff_isUnit_det _).mpr
      (by simpa using h.unit)⟩

lemma bundle (h : L.Frame s) : L.bundle.Frame (Matrix.of fun _ _ => s) :=
  bundle_iff.mpr h

end Frame

end Line

lemma Bundle.Frame.twist {L : Line X} {s : X.Fn} {V : Bundle X m} {e : Matrix m m X.Fn}
    (h : V.Frame e) (k : L.Frame s) : (V.twist L).Frame (s • e) := by
  refine ⟨Bundle.smul_mem k.mem h.mem, ?_⟩
  rw [Algebra.smul_def]
  exact (k.unit.map (algebraMap X.Fn _)).mul h.unit

namespace Space

def FF (X : Space A) : Prop :=
  ∀ ⦃m : Type⦄ [Fintype m] [DecidableEq m] (V : Bundle X m), ∃ e, V.Frame e

lemma FF.line (h : X.FF) (L : Line X) : ∃ s, L.Frame s := by
  obtain ⟨e,he⟩ := h L.bundle
  exact ⟨_, Line.Frame.bundle_iff.mp he⟩

lemma FF.iso (h : X.FF) (d : X ≅ Y) : Y.FF := by
  intro m _ _ V
  obtain ⟨e,he⟩ := h (V.pull d.hom)
  have eq : (V.pull d.hom).pull d.inv = V := congrArg V.pull d.inv_hom_id
  exact ⟨_, eq ▸ he.pull d.inv⟩

end Space

namespace Bundle

section product

variable {ι : Type} (R : ι → LR A) (V : Bundle (Spec A (∀ i, R i)) m)

def piFrame : Matrix m m (Spec A (∀ i, R i)).Fn :=
  Mat.fn fun g => V.act ⟨g, Grid.proj R⟩

lemma piFrame_eval {S} (g : Grid R S) :
    (piFrame R V).map (Fn.eval g) = V.act ⟨g, Grid.proj R⟩ := rfl

lemma piFrame_proj (i : ι) :
    (piFrame R V).map (Fn.eval (Grid.proj R i)) = 1 := V.proj ..

lemma frame_piFrame : V.Frame (piFrame R V) where
  mem := mem_from_free.mpr fun _ t => V.comp t.x t.grid (Grid.proj R)
  unit := Mat.isUnit_fn.mpr fun _ _ => V.unit _

lemma piFrame_unique {e : Matrix m m (Spec A (∀ i, R i)).Fn}
    (he : e ∈ (free _ m).hom V) (h : ∀ i, e.map (Fn.eval (Grid.proj R i)) = 1) :
    e = piFrame R V := by
  apply Mat.fn_ext
  intro S g
  have k := mem_hom_grid.mp he g (Grid.proj R)
  simp only [free_act, Matrix.mul_one, h, Grid.mat_one] at k
  exact k

end product

section helpers

variable {V : Bundle X m} {s : Matrix m Unit X.Fn}

lemma comap_sect_mem (u : Y ⟶ X) (hs : s ∈ V.sects) :
    s.map u.comap ∈ (V.pull u).sects := (comap_mem u hs : _)

lemma extend_sect_mem (φ : A →+* B) (hs : s ∈ V.sects) :
    s.map (X.extend φ) ∈ (V.base φ).sects := (extend_mem φ hs : _)

end helpers

end Bundle

lemma Space.FF.spec_pi {ι : Type} (R : ι → LR A) : (Spec A (∀ i, R i)).FF :=
  fun _ _ _ V => ⟨_, V.frame_piFrame R⟩

section initial

variable {D : LR A} {x : X D}

def Space.Universal (x : X D) : Prop :=
  ∀ S, Function.Bijective (fun g : D →ₐ[A] (S : LR A) => X.mapOne g x)

lemma Space.Universal.spec (D : LR A) :
    Universal (X := Spec A D) (D := D) (AlgHom.id A D) :=
  fun _ => Function.bijective_id

lemma Space.Universal.pt (A : Type) [CommRing A] [IsLocalRing A] :
    Universal (X := pt A) (D := LR.of A A) () :=
  fun _ => ⟨fun _ _ _ => AlgHom.ext fun a =>
    (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm, fun _ => ⟨Algebra.ofId A _, rfl⟩⟩

namespace Bundle

variable (V : Bundle X m)

def Γeval (x : X D) : V.sects →ₗ[A] Matrix m Unit D where
  toFun s := s.val.map (Fn.eval x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma Γeval_apply (x : X D) (s : V.sects) :
    V.Γeval x s = s.val.map (Fn.eval x) := rfl

lemma free_eval_bijective [Fintype n] [DecidableEq n] (h : Universal x) :
    Function.Bijective (fun s : (free X n).hom V => s.val.map (Fn.eval x)) := by
  constructor
  · intro s t e
    apply Subtype.ext
    apply Mat.fn_ext
    intro S y
    obtain ⟨g,rfl⟩ := (h S).2 y
    have eq (s : (free X n).hom V) :
        s.val.map (Fn.eval (X.mapOne g x)) =
          V.act (.one g x) * (s.val.map (Fn.eval x)).map g :=
      mem_from_free.mp s.property (.one g x)
    change s.val.map (Fn.eval x) = t.val.map (Fn.eval x) at e
    rw [eq, eq, e]
  · intro M
    choose φ hφ using fun S => (h S).2
    let f : Matrix m n X.Fn := Mat.fn fun {S} y =>
      V.act (.one (φ S y) x) * M.map (φ S y)
    have ef {S : LR A} (g : D →ₐ[A] S) : f.map (Fn.eval (X.mapOne g x)) =
        V.act (.one g x) * M.map g := by
      dsimp only [f]
      rw [Mat.fn_eval, show φ S (X.mapOne g x) = g from (h S).1 (hφ S _)]
    refine ⟨⟨f, ?_⟩, ?_⟩
    · rw [mem_hom_grid]
      intro ι R S g y
      rw [free_act, Matrix.mul_one]
      choose k hk using fun i => (h (R i)).2 (y i)
      rw [← funext hk]
      let u := g.comp (AlgHom.pi k)
      have em : X.mapOne u x = X.map g (fun i => X.mapOne (k i) x) :=
        X.map_thenMap (fun i => Grid.one (k i)) g (fun _ => x)
      have ea : V.act (.one u x) = V.act ⟨g,fun i => X.mapOne (k i) x⟩ *
          g.mat (fun i => V.act (.one (k i) x)) :=
        V.comp (fun i => Grid.one (k i)) g (fun _ => x)
      rw [← em, ef, ea, Matrix.mul_assoc]
      simp_rw [ef]
      rw [Grid.mat_mul]
      rfl
    · simpa using ef (AlgHom.id A D)

lemma Γeval_bijective (h : Universal x) :
    Function.Bijective (V.Γeval x) :=
  V.free_eval_bijective h

end Bundle

lemma Space.Universal.ff (h : Universal x) : X.FF := by
  intro I _ _ V
  obtain ⟨s,e⟩ := (V.free_eval_bijective (n := I) h).2 1
  change s.val.map (Fn.eval x) = 1 at e
  refine ⟨_, s.property, Mat.isUnit_fn.mpr ?_⟩
  intro S y
  obtain ⟨g,rfl⟩ := (h S).2 y
  have eq : s.val.map (Fn.eval (X.mapOne g x)) =
      V.act (.one g x) * (s.val.map (Fn.eval x)).map g :=
    Bundle.mem_from_free.mp s.property (.one g x)
  rw [eq, e, Mat.map_one, Matrix.mul_one]
  exact V.unit _

lemma Line.eval_bijective (L : Line X) (h : Universal x) :
    Function.Bijective (fun s : L.sects => s.val x) := by
  constructor
  · intro s t e
    apply L.sectsEquiv.injective
    apply (L.bundle.Γeval_bijective h).1
    exact Matrix.ext (fun _ _ => e)
  · intro a
    obtain ⟨f,e⟩ := (L.bundle.Γeval_bijective h).2 (Matrix.of fun _ _ => a)
    exact ⟨L.sectsEquiv.symm f, Matrix.ext_iff.mpr e () ()⟩

end initial

def Spec.coeff [Algebra A B] : (Spec A B).Fn → B :=
  Function.invFun (Spec.coord A B)

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
