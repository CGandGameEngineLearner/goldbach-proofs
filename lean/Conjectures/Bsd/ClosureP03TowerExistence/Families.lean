import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Sheaves
import Conjectures.Bsd.ClosureP03TowerExistence.Complexes

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/AG/AffineBC.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

open Space Function

namespace IsBC

variable {A B M N P Q : Type*} [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q]
  {φ : A →+* B} {f : M →ₛₗ[φ] N}

lemma retract (h : IsBC f) {g : P →ₛₗ[φ] Q}
    (i : P →ₗ[A] M) (r : M →ₗ[A] P)
    (j : Q →ₗ[B] N) (s : N →ₗ[B] Q)
    (ri : ∀ x, r (i x) = x) (sj : ∀ y, s (j y) = y)
    (hi : ∀ x, j (g x) = f (i x)) (hr : ∀ x, s (f x) = g (r x)) :
    IsBC g := by
  let := φ.toAlgebra
  let t := tensor A B P
  let u := h.lift (t.comp r)
  have e (x) : linearize g (t x) = g x := by simp [t]
  have l : (linearize g).comp u = s := by
    apply h.ext
    intro x
    simp only [u, LinearMap.comp_apply, lift_apply, e, hr]
  have k : (u.comp j).comp (linearize g) = LinearMap.id := by
    apply (tensor_isBC (A := A) (B := B) (M := P)).ext
    intro x
    rw [LinearMap.comp_apply, e, LinearMap.comp_apply, hi, lift_apply,
      LinearMap.comp_apply, ri, LinearMap.id_apply]
  apply iff_linearize.mpr
  exact ⟨LeftInverse.injective (g := u.comp j) (DFunLike.congr_fun k),
    fun x => ⟨u (j x), (DFunLike.congr_fun l (j x)).trans (sj x)⟩⟩

lemma surjective (h : IsBC f) (k : Surjective φ) : Surjective f := by
  intro y
  induction y using h.induction with
  | gen b x =>
    obtain ⟨a,rfl⟩ := k b
    exact ⟨a • x,map_smulₛₗ f a x⟩
  | add u v hu hv =>
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact ⟨_,map_add f x y⟩

lemma ringHom (φ : A →+* B) : IsBC φ.toSemilinearMap := by
  let := φ.toAlgebra
  apply of_equiv (TensorProduct.AlgebraTensorModule.rid A B B)
  intro x
  change x • (1 : B) = φ x
  rw [Algebra.smul_def, mul_one]
  rfl

variable {ι : Type*} {U V : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module A (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module B (V i)]

def piMap (g : ∀ i, U i →ₛₗ[φ] V i) : (∀ i, U i) →ₛₗ[φ] ∀ i, V i where
  toFun x i := g i (x i)
  map_add' _ _ := funext fun i => map_add (g i) _ _
  map_smul' _ _ := funext fun i => map_smulₛₗ (g i) _ _

lemma pi [Finite ι] {g : ∀ i, U i →ₛₗ[φ] V i} (h : ∀ i, IsBC (g i)) : IsBC (piMap g) := by
  let := φ.toAlgebra
  let := Fintype.ofFinite ι
  classical
  apply of_equiv ((TensorProduct.piRight A B B U).trans (.piCongrRight fun i => (h i).equiv))
  intro x
  funext i
  rw [LinearEquiv.trans_apply, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  exact (equiv_tmul (h i) 1 (x i)).trans (one_smul _ _)

lemma of_eqv {g : P →ₛₗ[φ] Q} (h : IsBC g)
    (u : M ≃ₗ[A] P) (v : N ≃ₗ[B] Q) (k : ∀ x, v (f x) = g (u x)) : IsBC f :=
  h.square u.symm.toLinearMap v.symm.toLinearMap (fun x => by
    change v.symm (g x) = f (u.symm x)
    apply v.injective
    rw [k, v.apply_symm_apply, u.apply_symm_apply])
    u.symm.bijective v.symm.bijective

lemma of_pi [Finite ι] {g : ∀ i, U i →ₛₗ[φ] V i} (h : ∀ i, IsBC (g i))
    (u : M ≃ₗ[A] ∀ i, U i) (v : N ≃ₗ[B] ∀ i, V i)
    (k : ∀ x i, v (f x) i = g i (u x i)) : IsBC f :=
  (pi h).of_eqv u v (fun x => funext (k x))

end IsBC

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y : Space A} {m : Type} [Fintype m] [DecidableEq m]

namespace Bundle

def freeSectReg (X : Space A) (m : Type) [Fintype m] [DecidableEq m] :
    (free X m).sects ≃ₗ[X.Reg] (m → X.Reg) where
  toFun s i := ⟨_,mem_free_free.mp s.property i ()⟩
  invFun v := ⟨Matrix.of fun i _ => (v i).val, mem_free_free.mpr fun i _ => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def freeSect (X : Space A) (m : Type) [Fintype m] [DecidableEq m] :
    (free X m).sects ≃ₗ[A] (m → X.Reg) :=
  (freeSectReg X m).restrictScalars A

def ΓmapReg {n : Type} [Fintype n] [DecidableEq n]
    {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}
    (hf : f ∈ V.hom W) : V.sects →ₗ[X.Reg] W.sects := mulLeft hf (free X Unit)

lemma Γmap_left_inverse {n : Type} [Fintype n] [DecidableEq n]
    {V : Bundle X m} {W : Bundle X n} {f : Matrix m n X.Fn} {g : Matrix n m X.Fn}
    (hf : f ∈ W.hom V) (hg : g ∈ V.hom W) (e : f*g=1) (x) :
    Γmap hf (Γmap hg x) = x :=
  Subtype.ext (by rw [Γmap_val, Γmap_val, ← Matrix.mul_assoc,e,Matrix.one_mul])

variable (V : Bundle X m)

lemma finite_sects_reg (a : X.IsAffine) : Module.Finite X.Reg V.sects := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have := Module.Finite.equiv (freeSectReg X (Fin n)).symm
  exact Module.Finite.of_surjective (ΓmapReg hf) (fun x => ⟨_,Γmap_left_inverse hf hg e x⟩)

lemma projective_sects_reg (a : X.IsAffine) : Module.Projective X.Reg V.sects := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have := Module.Projective.of_equiv (freeSectReg X (Fin n)).symm
  exact Module.Projective.of_split (ΓmapReg hg) (ΓmapReg hf)
    (LinearMap.ext (Γmap_left_inverse hf hg e))

lemma finite_sects_affine (a : X.IsAffine) [Module.Finite A X.Reg] :
    Module.Finite A V.sects :=
  let _ := V.finite_sects_reg a
  Module.Finite.trans X.Reg _

lemma projective_sects_affine (a : X.IsAffine) [Module.Projective A X.Reg] :
    Module.Projective A V.sects :=
  by
    obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
    have : Module.Projective A (Fin n → X.Reg) :=
      Module.Projective.of_equiv' DFinsupp.linearEquivFunOnFintype
    have := Module.Projective.of_equiv' (freeSect X (Fin n)).symm
    exact Module.Projective.of_split (Γmap hg) (Γmap hf)
      (LinearMap.ext (Γmap_left_inverse hf hg e))

def ΓpullReg (u : Y ⟶ X) :
    V.sects →ₛₗ[u.reg.toRingHom] (V.pull u).sects where
  toFun := V.Γpull u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isBC_ΓpullReg (a : X.IsAffine) (u : Y ⟶ X) : IsBC (V.ΓpullReg u) := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have freeBC : IsBC ((free X (Fin n)).ΓpullReg u) :=
    IsBC.of_pi (fun _ => IsBC.ringHom u.reg.toRingHom)
      (freeSectReg X (Fin n)) (freeSectReg Y (Fin n)) (fun _ _ => rfl)
  refine freeBC.retract (ΓmapReg hg) (ΓmapReg hf)
    (ΓmapReg (comap_mem u hg)) (ΓmapReg (comap_mem u hf))
    (Γmap_left_inverse hf hg e) ?_ ?_ ?_
  · exact Γmap_left_inverse (comap_mem u hf) (comap_mem u hg)
      (by rw [← Matrix.map_mul,e,Mat.map_one])
  · exact fun x => Subtype.ext (Matrix.map_mul (L := g) (M := x.val) (f := u.comap)).symm
  · exact fun x => Subtype.ext (Matrix.map_mul (L := f) (M := x.val) (f := u.comap)).symm

lemma Γpull_surjective (a : X.IsAffine) (u : Y ⟶ X) (h : Surjective u.reg) :
    Surjective (V.Γpull u) := (V.isBC_ΓpullReg a u).surjective h

def ΓevalReg {R} (x : X R) :
    V.sects →ₛₗ[(evalReg x).toRingHom] Matrix m Unit R where
  toFun := V.Γeval x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isBC_ΓevalReg (a : X.IsAffine) {R} (x : X R) : IsBC (V.ΓevalReg x) := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  let u : Matrix (Fin n) Unit R ≃ₗ[R] (Fin n → R) :=
    { toFun := fun v i => v i ()
      invFun := fun v => Matrix.of fun i _ => v i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have freeBC : IsBC ((free X (Fin n)).ΓevalReg x) :=
    IsBC.of_pi (fun _ => IsBC.ringHom (evalReg x).toRingHom)
      (freeSectReg X (Fin n)) u (fun _ _ => rfl)
  let L {i j : Type} [Fintype j] (b : Matrix i j X.Fn) :
      Matrix j Unit R →ₗ[R] Matrix i Unit R := {
    toFun := (b.map (Fn.eval x) * ·)
    map_add' := Matrix.mul_add _
    map_smul' := fun _ _ => Matrix.mul_smul ..
  }
  refine freeBC.retract (ΓmapReg hg) (ΓmapReg hf) (L g) (L f)
    (Γmap_left_inverse hf hg e) ?_ ?_ ?_
  · intro y
    change f.map (Fn.eval x) * (g.map (Fn.eval x) * y) = y
    rw [← Matrix.mul_assoc, ← Matrix.map_mul,e,Mat.map_one,Matrix.one_mul]
  · exact fun s => (Matrix.map_mul (L := g) (M := s.val) (f := Fn.eval x)).symm
  · exact fun s => (Matrix.map_mul (L := f) (M := s.val) (f := Fn.eval x)).symm

end Bundle

namespace Space

def extendRegSL (X : Space A) (φ : A →+* B) :
    X.Reg →ₛₗ[φ] (X.base φ).Reg where
  toFun := X.extendReg φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma IsAffine.isBC_extendRegSL (a : X.IsAffine) (φ : A →+* B) :
    IsBC (X.extendRegSL φ) := by
  let := φ.toAlgebra
  apply IsBC.of_equiv
    (LinearEquiv.ofBijective (X.baseReg B).toLinearMap (a.baseReg_bijective B))
  intro x
  exact one_smul B (X.extendRegSL φ x)

end Space

namespace Bundle

variable (V : Bundle X m)

lemma isBC_Γbase (a : X.IsAffine) (φ : A →+* B) : IsBC (V.Γbase φ) := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have freeBC : IsBC ((free X (Fin n)).Γbase φ) :=
    IsBC.of_pi (fun _ => a.isBC_extendRegSL φ)
      (freeSect X (Fin n)) (freeSect (X.base φ) (Fin n)) (fun _ _ => rfl)
  refine freeBC.retract (Γmap hg) (Γmap hf)
    (Γmap (extend_mem φ hg)) (Γmap (extend_mem φ hf))
    (Γmap_left_inverse hf hg e) ?_ ?_ ?_
  · exact Γmap_left_inverse (extend_mem φ hf) (extend_mem φ hg)
      (by rw [← Matrix.map_mul,e,Mat.map_one])
  · exact fun x => Subtype.ext (Matrix.map_mul (L := g) (M := x.val) (f := X.extend φ)).symm
  · exact fun x => Subtype.ext (Matrix.map_mul (L := f) (M := x.val) (f := X.extend φ)).symm

end Bundle

namespace Space

lemma finite_pt_reg : Module.Finite A (pt A).Reg :=
  Module.Finite.of_surjective (Algebra.linearMap A (pt A).Reg) (pt_reg_bijective A).2

lemma projective_pt_reg : Module.Projective A (pt A).Reg :=
  Module.Projective.of_equiv'
    (LinearEquiv.ofBijective (Algebra.linearMap A (pt A).Reg) (pt_reg_bijective A))

end Space

namespace Bundle

lemma finite_pt (V : Bundle (pt A) m) : Module.Finite A V.sects :=
  let _ := finite_pt_reg (A := A)
  V.finite_sects_affine (.pt _)

lemma projective_pt (V : Bundle (pt A) m) : Module.Projective A V.sects :=
  let _ := projective_pt_reg (A := A)
  V.projective_sects_affine (.pt _)

end Bundle

namespace Line

variable (L : Line X)

lemma finite_sects_reg (a : X.IsAffine) : Module.Finite X.Reg L.sects :=
  let _ := L.bundle.finite_sects_reg a
  Module.Finite.equiv L.sectsEquivReg.symm

lemma projective_sects_reg (a : X.IsAffine) : Module.Projective X.Reg L.sects :=
  let _ := L.bundle.projective_sects_reg a
  Module.Projective.of_equiv' L.sectsEquivReg.symm

lemma finite_pt (L : Line (pt A)) : Module.Finite A L.sects :=
  let _ := L.bundle.finite_pt
  Module.Finite.equiv L.sectsEquiv.symm

lemma projective_pt (L : Line (pt A)) : Module.Projective A L.sects :=
  let _ := L.bundle.projective_pt
  Module.Projective.of_equiv' L.sectsEquiv.symm

lemma isBC_Γbase (a : X.IsAffine) (φ : A →+* B) : IsBC (L.Γbase φ) :=
  (L.bundle.isBC_Γbase a φ).of_eqv L.sectsEquiv (L.base φ).sectsEquiv (fun _ => rfl)

def ΓpullReg (u : Y ⟶ X) :
    L.sects →ₛₗ[u.reg.toRingHom] (L.pull u).sects where
  toFun := L.Γpull u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isBC_ΓpullReg (a : X.IsAffine) (u : Y ⟶ X) : IsBC (L.ΓpullReg u) :=
  (L.bundle.isBC_ΓpullReg a u).of_eqv L.sectsEquivReg (L.pull u).sectsEquivReg (fun _ => rfl)

lemma Γpull_surjective (a : X.IsAffine) (u : Y ⟶ X) (h : Surjective u.reg) :
    Surjective (L.Γpull u) := (L.isBC_ΓpullReg a u).surjective h

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Families.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Cech

open CategoryTheory Function Space

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y : Space A} {Y' : Space B} {φ : A →+* B}

variable {ι κ ρ : Type} {T : ι → X.Subspace} {S : κ → X.Subspace}

def pre (T : ι → X.Subspace) (f : Y' ⟶ X.base φ) : ι → Y'.Subspace :=
  fun i => ((T i).base φ).pull f

def pull (T : ι → X.Subspace) (f : Y ⟶ X) : ι → Y.Subspace :=
  fun i => (T i).pull f

def base (T : ι → X.Subspace) (φ : A →+* B) : ι → (X.base φ).Subspace :=
  fun i => (T i).base φ

lemma basic_pre (h : BasicCover T) (f : Y' ⟶ X.base φ) : BasicCover (pre T f) :=
  (h.base φ).pull f

lemma basic_pull (h : BasicCover T) (f : Y ⟶ X) : BasicCover (pull T f) :=
  h.pull f

lemma basic_base (h : BasicCover T) (φ : A →+* B) : BasicCover (base T φ) :=
  h.base φ

lemma atlas_pre (h : Atlas T) {f : Y' ⟶ X.base φ} (hf : ChartAffine f) :
    Atlas (pre T f) := h.pre hf

lemma atlas_pull (h : Atlas T) {f : Y ⟶ X} (hf : ChartAffine' f) :
    Atlas (pull T f) := h.pull hf

def Refines (S : κ → X.Subspace) (T : ι → X.Subspace) (g : κ → ι) : Prop :=
  ∀ j, S j ≤ T (g j)

namespace Refines

lemma refl (T : ι → X.Subspace) : Refines T T id := fun _ => le_rfl

lemma comp {R : ρ → X.Subspace} {g : κ → ι} {f : ρ → κ}
    (h : Refines S T g) (k : Refines R S f) : Refines R T (g ∘ f) :=
  fun i => (k i).trans (h (f i))

lemma pre {g : κ → ι} (h : Refines S T g) (f : Y' ⟶ X.base φ) :
    Refines (pre S f) (pre T f) g :=
  fun j {R} x => @h j (R.restrict φ) (f x)

lemma pull {g : κ → ι} (h : Refines S T g) (f : Y ⟶ X) :
    Refines (pull S f) (pull T f) g :=
  fun j _ x => h j (f x)

lemma base {g : κ → ι} (h : Refines S T g) (φ : A →+* B) :
    Refines (base S φ) (base T φ) g :=
  fun j {R} => @h j (R.restrict φ)

lemma covers {g : κ → ι} (h : Refines S T g) (hS : Covers S) : Covers T :=
  hS.mono g h

lemma sub (T : ι → X.Subspace) (g : κ → ι) : Refines (T ∘ g) T g := fun _ => le_rfl

lemma inl (T : ι → X.Subspace) (S : κ → X.Subspace) : Refines T (Sum.elim T S) .inl :=
  fun _ => le_rfl

lemma inr (T : ι → X.Subspace) (S : κ → X.Subspace) : Refines S (Sum.elim T S) .inr :=
  fun _ => le_rfl

lemma elim {R : ρ → X.Subspace} {g : κ → ι} {f : ρ → ι}
    (h : Refines S T g) (k : Refines R T f) :
    Refines (Sum.elim S R) T (Sum.elim g f)
  | .inl i => h i
  | .inr j => k j

end Refines

lemma basic_sum (h : BasicCover T) (k : BasicCover S) :
    BasicCover (Sum.elim T S) := by
  have := h.finite; have := k.finite
  refine ⟨inferInstance, ?_, (Refines.inl T S).covers h.covers⟩
  rintro (i|j); exact h.basic i; exact k.basic j

lemma atlas_sum (h : Atlas T) (k : Atlas S) :
    Atlas (Sum.elim T S) := by
  refine ⟨basic_sum h.toBasicCover k.toBasicCover, ?_⟩
  rintro (i|j); exact h.affine i; exact k.affine j

variable {n m : ℕ}

def meet (T : ι → X.Subspace) (w : Word ι n) : X.Subspace where
  mem x := ∀ j, T (w j) x
  map_mem g _ h j := (T _).map_mem g (fun i => h i j)

@[simp] lemma meet_apply (w : Word ι n) {R} (x : X R) :
    meet T w x ↔ ∀ j, T (w j) x := .rfl

lemma meet_le (T : ι → X.Subspace) (w : Word ι n) (j) : meet T w ≤ T (w j) :=
  fun _ _ h => h j

lemma le_meet {U : X.Subspace} {w : Word ι n} (h : ∀ j, U ≤ T (w j)) : U ≤ meet T w :=
  fun _ x hx j => h j x hx

lemma meet_anti (T : ι → X.Subspace) {v : Word ι m} {w : Word ι n}
    (h : Set.range v ⊆ Set.range w) : meet T w ≤ meet T v := by
  refine le_meet fun j => ?_
  obtain ⟨k,hk⟩ := h ⟨j,rfl⟩
  rw [←hk]; exact meet_le ..

lemma Refines.meet_le {g : κ → ι} (h : Refines S T g) (w : Word κ n) :
    meet S w ≤ meet T (g ∘ w) :=
  le_meet fun j => (Cech.meet_le S w j).trans (h _)

lemma meet_comp (T : ι → X.Subspace) (g : κ → ι) (w : Word κ n) :
    meet T (g ∘ w) = meet (T ∘ g) w := rfl

lemma meet_pre (f : Y' ⟶ X.base φ) (w : Word ι n) :
    meet (pre T f) w = ((meet T w).base φ).pull f := rfl

lemma meet_pull (f : Y ⟶ X) (w : Word ι n) :
    meet (pull T f) w = (meet T w).pull f := rfl

lemma meet_base (φ : A →+* B) (w : Word ι n) :
    meet (base T φ) w = (meet T w).base φ := rfl

lemma meet_nil (w : Word ι 0) : meet T w = ⊤ := eq_top_iff.mpr (le_meet (fun j => j.elim0))

lemma meet_succ (w : Word ι (n+1)) : meet T w = T (w 0) ⊓ meet T (Fin.tail w) :=
  le_antisymm (le_inf (meet_le ..) (meet_anti T (range_tail w)))
    (le_meet (Fin.cases inf_le_left (fun j => inf_le_right.trans (meet_le _ _ j))))

lemma meet_cons (i : ι) (v : Word ι n) : meet T (cons i v) = T i ⊓ meet T v := by
  rw [meet_succ,cons,Fin.cons_zero,Fin.tail_cons]

lemma meet_one (w : Word ι 1) : meet T w = T (w 0) := by rw [meet_succ,meet_nil,inf_top_eq]

lemma basic_meet (h : ∀ i, (T i).Basic) (w : Word ι n) : (meet T w).Basic := by
  induction n with
  | zero => rw [meet_nil]; exact .top
  | succ n ih => rw [meet_succ]; exact (h _).inf (ih _)

end Conjectures.Bsd.SeedEcTower.AG.Cech

end

end

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Cech

open Space

variable {A : Type} [CommRing A]

private lemma exists_family (X : Space A) :
    ∃ (ι : Type) (T : ι → X.Subspace), Finite ι ∧ (X.Admissible → Atlas T) := by
  by_cases h : X.Admissible
  · obtain ⟨ι,T,hT⟩ := h.exists_atlas
    exact ⟨ι,T,hT.finite,fun _ => hT⟩
  · exact ⟨Empty, Empty.elim, inferInstance, fun hh => False.elim (h hh)⟩

def Idx (X : Space A) : Type := (exists_family X).choose

def fam (X : Space A) : Idx X → X.Subspace := (exists_family X).choose_spec.choose

instance (X : Space A) : Finite (Idx X) := (exists_family X).choose_spec.choose_spec.1

lemma atlas_fam (X : Space A) [h : X.Admissible] : Atlas (fam X) :=
  (exists_family X).choose_spec.choose_spec.2 h

lemma basic_fam (X : Space A) [X.Admissible] : BasicCover (fam X) := (atlas_fam X).toBasicCover

end Conjectures.Bsd.SeedEcTower.AG.Cech

end

end

end


/- Adapted from EC/H/Groups.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Cech

def cf (V : Bundle X m) (T : ι → X.Subspace) : Coeff A ι where
  val w := (V.pull (meet T w).ι).sects
  res {_ _ v w} h :=
    (V.pull (meet T v).ι).Γpull ((meet T w).incl (meet T v) (meet_anti T h))
  res_self _ := rfl
  res_res _ _ _ := rfl

def complex (V : Bundle X m) (T : ι → X.Subspace) : Cx A := (cf V T).cx

variable {T : ι → X.Subspace} {S : κ → X.Subspace} {g : κ → ι}

def cfRef (V : Bundle X m) (h : Refines S T g) : (cf V T).Hom (cf V S) g where
  val w := (V.pull (meet T (g ∘ w)).ι).Γpull ((meet S w).incl _ (h.meet_le w))
  natural _ _ := rfl

def cfPull (V : Bundle X m) (T : ι → X.Subspace) (u : Y ⟶ X) :
    (cf V T).Hom (cf (V.pull u) (pull T u)) id where
  val w := (V.pull (meet T w).ι).Γpull ((meet T w).pullHom u)
  natural _ _ := rfl

def cfBase (V : Bundle X m) (T : ι → X.Subspace) (φ : A →+* B) :
    (cf V T).Map (cf (V.base φ) (base T φ)) φ id where
  val w := (V.pull (meet T w).ι).Γbase φ
  natural _ _ := rfl

variable {V : Bundle X m} {W : Bundle X p} {f : Matrix p m X.Fn}

def cfMap (T : ι → X.Subspace) (hf : f ∈ V.hom W) :
    (cf V T).Hom (cf W T) id where
  val w := Bundle.Γmap (Bundle.comap_mem (meet T w).ι hf)
  natural {_ _ v w} h x := by
    let r := (meet T w).incl (meet T v) (meet_anti T h)
    exact Subtype.ext (Matrix.map_mul (f := r.comap) (L := f.map (meet T v).ι.comap) (M := x.val))

def zSection (V : Bundle X m) (T : ι → X.Subspace) :
    V.sects →ₗ[A] (complex V T).Z 0 where
  toFun s := ⟨fun w => V.Γpull (meet T w).ι s, by
    apply LinearMap.mem_ker.mpr
    funext w
    exact ((cf V T).δ_one _ w).trans (sub_eq_zero.mpr rfl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure HCModel (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) where
  Obj : Type 1
  [add : AddCommGroup Obj]
  [mod : Module A Obj]
  equiv : Obj ≃ₗ[A] (complex V T).H n

def hcModel (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) : HCModel V T n := Classical.choice ⟨{
  Obj := (complex V T).H n
  equiv := LinearEquiv.refl _ _
}⟩

def HC (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) := (hcModel V T n).Obj

variable {n : ℕ}

instance : AddCommGroup (HC V T n) := (hcModel V T n).add

instance : Module A (HC V T n) := (hcModel V T n).mod

def equiv (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) :
    HC V T n ≃ₗ[A] (complex V T).H n :=
  (hcModel V T n).equiv

def cl (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) :
    (complex V T).Z n →ₗ[A] HC V T n :=
  (equiv V T n).symm.toLinearMap.comp ((complex V T).cl n)

lemma equiv_cl (x : (complex V T).Z n) :
    equiv V T n (cl V T n x) = (complex V T).cl n x :=
  (equiv V T n).apply_symm_apply _

lemma cl_surj : Surjective (cl V T n) :=
  (equiv V T n).symm.surjective.comp ((complex V T).cl_surj n)

lemma cl_inj_zero : Injective (cl V T 0) :=
  (equiv V T 0).symm.injective.comp (complex V T).cl_zero_inj

section Transport

variable {Y' : Space B} {W' : Bundle Y' p} {R : κ → Y'.Subspace} {φ : A →+* B}

def trans (a : (complex V T).Map φ (complex W' R)) (n : ℕ) :
    HC V T n →ₛₗ[φ] HC W' R n :=
  (equiv W' R n).symm.toLinearMap.comp ((a.h n).comp (equiv V T n).toLinearMap)

lemma equiv_trans (a : (complex V T).Map φ (complex W' R)) (x : HC V T n) :
    equiv W' R n (trans a n x) = a.h n (equiv V T n x) :=
  (equiv W' R n).apply_symm_apply _

lemma trans_cl (a : (complex V T).Map φ (complex W' R)) (x : (complex V T).Z n) :
    trans a n (cl V T n x) = cl W' R n (a.z n x) :=
  (equiv W' R n).injective (by rw [equiv_trans, equiv_cl, equiv_cl, Cx.Map.h_cl])

lemma trans_bijective {a : (complex V T).Map φ (complex W' R)} :
    Bijective (trans a n) ↔ Bijective (a.h n) :=
  ((equiv W' R n).symm.bijective.of_comp_iff' _).trans
    ((equiv V T n).bijective.of_comp_iff _)

end Transport

def cxRef (V : Bundle X m) (h : Refines S T g) :
    (complex V T).Hom (complex V S) :=
  (cfRef V h).cx

structure RefModel (V : Bundle X m) (h : Refines S T g) (n : ℕ) where
  val : HC V T n →ₗ[A] HC V S n
  eqn : val = trans (cxRef V h) n

def useRef (V : Bundle X m) (h : Refines S T g) (n : ℕ) :
    RefModel V h n := Classical.choice ⟨⟨_,rfl⟩⟩

def cRef (V : Bundle X m) (h : Refines S T g) (n : ℕ) :
    HC V T n →ₗ[A] HC V S n :=
  (useRef V h n).val

lemma cRef_eq (V : Bundle X m) (h : Refines S T g) (n : ℕ) :
    cRef V h n = trans (cxRef V h) n :=
  (useRef V h n).eqn

def cxPull (V : Bundle X m) (T : ι → X.Subspace) (u : Y ⟶ X) :
    (complex V T).Hom (complex (V.pull u) (pull T u)) :=
  (cfPull V T u).cx

structure PullModel (V : Bundle X m) (T : ι → X.Subspace) (u : Y ⟶ X) (n : ℕ) where
  val : HC V T n →ₗ[A] HC (V.pull u) (pull T u) n
  eqn : val = trans (cxPull V T u) n

def usePull (V : Bundle X m) (T : ι → X.Subspace) (u : Y ⟶ X) (n : ℕ) :
    PullModel V T u n := Classical.choice ⟨⟨_,rfl⟩⟩

def cPull (V : Bundle X m) (T : ι → X.Subspace) (u : Y ⟶ X) (n : ℕ) :
    HC V T n →ₗ[A] HC (V.pull u) (pull T u) n :=
  (usePull V T u n).val

lemma cPull_eq (V : Bundle X m) (T : ι → X.Subspace) (u : Y ⟶ X) (n : ℕ) :
    cPull V T u n = trans (cxPull V T u) n :=
  (usePull V T u n).eqn

def cxBase (V : Bundle X m) (T : ι → X.Subspace) (φ : A →+* B) :
    (complex V T).Map φ (complex (V.base φ) (base T φ)) :=
  (cfBase V T φ).cx

structure BaseModel (V : Bundle X m) (T : ι → X.Subspace) (φ : A →+* B) (n : ℕ) where
  val : HC V T n →ₛₗ[φ] HC (V.base φ) (base T φ) n
  eqn : val = trans (cxBase V T φ) n

def useBase (V : Bundle X m) (T : ι → X.Subspace) (φ : A →+* B) (n : ℕ) :
    BaseModel V T φ n := Classical.choice ⟨⟨_,rfl⟩⟩

def cBase (V : Bundle X m) (T : ι → X.Subspace) (φ : A →+* B) (n : ℕ) :
    HC V T n →ₛₗ[φ] HC (V.base φ) (base T φ) n :=
  (useBase V T φ n).val

lemma cBase_eq (V : Bundle X m) (T : ι → X.Subspace) (φ : A →+* B) (n : ℕ) :
    cBase V T φ n = trans (cxBase V T φ) n :=
  (useBase V T φ n).eqn

def cxMap (T : ι → X.Subspace) (hf : f ∈ V.hom W) :
    (complex V T).Hom (complex W T) :=
  (cfMap T hf).cx

structure MapModel (T : ι → X.Subspace) (hf : f ∈ V.hom W) (n : ℕ) where
  val : HC V T n →ₗ[A] HC W T n
  eqn : val = trans (cxMap T hf) n

def useMap (T : ι → X.Subspace) (hf : f ∈ V.hom W) (n : ℕ) :
    MapModel T hf n := Classical.choice ⟨⟨_,rfl⟩⟩

def cMap (T : ι → X.Subspace) (hf : f ∈ V.hom W) (n : ℕ) :
    HC V T n →ₗ[A] HC W T n :=
  (useMap T hf n).val

lemma cMap_eq (T : ι → X.Subspace) (hf : f ∈ V.hom W) (n : ℕ) :
    cMap T hf n = trans (cxMap T hf) n :=
  (useMap T hf n).eqn

structure SectionModel (V : Bundle X m) (T : ι → X.Subspace) where
  val : V.sects →ₗ[A] HC V T 0
  eqn (s) : val s = cl V T 0 (zSection V T s)

def useSection (V : Bundle X m) (T : ι → X.Subspace) : SectionModel V T :=
  ⟨(cl V T 0).comp (zSection V T), fun _ => rfl⟩

def cSection (V : Bundle X m) (T : ι → X.Subspace) :
    V.sects →ₗ[A] HC V T 0 := (useSection V T).val

lemma cSection_eq (s : V.sects) :
    cSection V T s = cl V T 0 (zSection V T s) :=
  (useSection V T).eqn _

end Cech

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Web.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Function

namespace IsBC

variable {A B : Type*} [CommRing A] [CommRing B]

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

variable {φ : A →+* B} {f : M →ₛₗ[φ] N}

lemma finite_target (h : IsBC f) [Module.Finite A M] : Module.Finite B N :=
  let := φ.toAlgebra
  Module.Finite.equiv h.equiv

lemma projective_target (h : IsBC f) [Module.Projective A M] : Module.Projective B N :=
  let := φ.toAlgebra
  Module.Projective.of_equiv h.equiv

lemma subsingleton_target (h : IsBC f) (hM : Subsingleton M) : Subsingleton N :=
  let := φ.toAlgebra
  h.equiv.surjective.subsingleton

lemma trivial_bc (hM : Subsingleton M) (hN : Subsingleton N) : IsBC f := by
  let := φ.toAlgebra
  exact iff_linearize.mpr ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

end IsBC

structure Web (A : Type) [CommRing A] where
  fiber : ∀ {B : Type} [CommRing B], (A →+* B) → Type 1
  [add : ∀ {B : Type} [CommRing B] (φ : A →+* B), AddCommGroup (fiber φ)]
  [mod : ∀ {B : Type} [CommRing B] (φ : A →+* B), Module B (fiber φ)]
  send : ∀ {B : Type} [CommRing B] (φ : A →+* B), fiber (.id A) →ₛₗ[φ] fiber φ
  send_id (x) : send (.id A) x = x

instance webAdditive {A B : Type} [CommRing A] [CommRing B] (W : Web A) (φ : A →+* B) :
    AddCommGroup (W.fiber φ) := W.add φ
instance webSpace {A B : Type} [CommRing A] [CommRing B] (W : Web A) (φ : A →+* B) :
    Module B (W.fiber φ) := W.mod φ
namespace Web

variable {A B : Type} [CommRing A] [CommRing B]

variable (U V : Web A)

abbrev root := U.fiber (.id A)

structure Good : Prop where
  finite : Module.Finite A U.root
  projective : Module.Projective A U.root
  bc {B : Type} [CommRing B] (φ : A →+* B) : IsBC (U.send φ)

def ZeroAll : Prop := ∀ {B : Type} [CommRing B] (φ : A →+* B), Subsingleton (U.fiber φ)

structure Hom where
  app : ∀ {B : Type} [CommRing B] (φ : A →+* B), U.fiber φ →ₗ[B] V.fiber φ
  comm {B : Type} [CommRing B] (φ : A →+* B) (x) : app φ (U.send φ x) = V.send φ (app (.id A) x)

instance : Zero (Hom U V) := ⟨⟨fun _ => 0, fun _ _ => (map_zero _).symm⟩⟩

variable {U V} {W : Web A}

abbrev Hom.root (f : Hom U V) : U.root →ₗ[A] V.root := f.app (.id A)

def Hom.comp (g : Hom V W) (f : Hom U V) : Hom U W where
  app φ := (g.app φ).comp (f.app φ)
  comm φ x := by rw [LinearMap.comp_apply, f.comm, g.comm]; rfl

lemma Good.zeroAll (h : U.Good) (hU : Subsingleton U.root) : U.ZeroAll :=
  fun φ => (h.bc φ).subsingleton_target hU

lemma ZeroAll.good (h : U.ZeroAll) : U.Good :=
  have := h (.id A)
  ⟨inferInstance, inferInstance, fun φ => IsBC.trivial_bc this (h φ)⟩

lemma Good.transfer (h : U.Good) (f : Hom U V)
    (hf : ∀ {B : Type} [CommRing B] (φ : A →+* B), Bijective (f.app φ)) : V.Good :=
  have := h.finite
  have := h.projective
  let e := LinearEquiv.ofBijective _ (hf (.id A))
  ⟨Module.Finite.equiv e, Module.Projective.of_equiv e,
    fun φ => (h.bc φ).square _ _ (f.comm φ) (hf _) (hf φ)⟩

lemma Good.retract (h : U.Good) (i : Hom V U) (r : Hom U V)
    (k : ∀ {B : Type} [CommRing B] (φ : A →+* B), LeftInverse (r.app φ) (i.app φ)) : V.Good :=
  have := h.finite
  have := h.projective
  ⟨Module.Finite.of_surjective r.root (k _).surjective,
    Module.Projective.of_split i.root r.root (LinearMap.ext (k _)),
    fun φ => (h.bc φ).retract _ _ _ _ (k _) (k _) (i.comm φ) (r.comm φ)⟩

lemma Good.extend (h : U.Good) (f : U.root →ₗ[A] V.root) :
    ∃ g : Hom U V, g.root = f := by
  let g {B} [CommRing B] (φ : A →+* B) := (h.bc φ).lift ((V.send φ).comp f)
  have c {B} [CommRing B] (φ : A →+* B) (x) : g φ (U.send φ x) = V.send φ (f x) :=
    (h.bc φ).lift_apply _ _
  have e : g (.id A) = f := LinearMap.ext fun x => by simpa only [send_id] using c (.id A) x
  exact ⟨⟨g, fun φ x => by rw [c, e]⟩,e⟩

lemma Good.extend_eq (h : U.Good) {f g : Hom U V} (e : f.root = g.root) (φ : A →+* B) :
    f.app φ = g.app φ :=
  (h.bc φ).ext fun x => by rw [f.comm, g.comm, show f.app _ = _ from e]

def Hom.inverse (f : Hom U V)
    (hf : ∀ {B} [CommRing B] (φ : A →+* B), Bijective (f.app φ)) : Hom V U where
  app φ := (LinearEquiv.ofBijective _ (hf φ)).symm.toLinearMap
  comm φ x := by
    apply (hf φ).1
    rw [f.comm]
    exact ((LinearEquiv.ofBijective _ (hf φ)).apply_symm_apply _).trans
      (congrArg (V.send φ) ((LinearEquiv.ofBijective _ (hf _)).apply_symm_apply _).symm)

lemma good_iff (f : Hom U V)
    (hf : ∀ {B} [CommRing B] (φ : A →+* B), Bijective (f.app φ)) :
    U.Good ↔ V.Good :=
  ⟨fun h => h.transfer f hf, fun h => h.transfer (f.inverse hf)
    (fun φ => (LinearEquiv.ofBijective _ (hf φ)).symm.bijective)⟩

variable {ι : Type}

def pi (F : ι → Web A) : Web A where
  fiber φ := ∀ i, (F i).fiber φ
  send φ := IsBC.piMap (fun i => (F i).send φ)
  send_id x := funext fun i => (F i).send_id (x i)

lemma good_pi [Finite ι] {F : ι → Web A} (h : ∀ i, (F i).Good) : (pi F).Good := by
  cases nonempty_fintype ι
  have := fun i => (h i).finite
  have := fun i => (h i).projective
  exact ⟨inferInstanceAs (Module.Finite A (∀ i, (F i).root)),
    Module.Projective.of_equiv (DirectSum.linearEquivFunOnFintype A _ (fun i => (F i).root)),
    fun φ => IsBC.pi fun i => (h i).bc φ⟩

def toPi {F : ι → Web A} (f : ∀ i, Hom U (F i)) : Hom U (pi F) where
  app φ := LinearMap.pi fun i => (f i).app φ
  comm φ x := funext fun i => (f i).comm φ x

def fromPi [Fintype ι] {F : ι → Web A} (f : ∀ i, Hom (F i) U) : Hom (pi F) U where
  app φ :=
    { toFun := fun x => ∑ i, (f i).app φ (x i)
      map_add' := by
        intro x y
        change (∑ i, (f i).app φ (x i + y i)) = _
        simp only [map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        change (∑ i, (f i).app φ (r • x i)) = r • _
        simp only [map_smul,Finset.smul_sum] }
  comm φ x := by
    change (∑ i, (f i).app φ ((F i).send φ (x i))) = U.send φ (∑ i, _)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (f i).comm φ (x i)

end Web

open TensorProduct

namespace IsBC

variable {A B : Type*} [CommRing A] [CommRing B]

variable {M N P Q : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]

variable {φ : A →+* B}

def tensorSL (f : M →ₛₗ[φ] P) (g : N →ₛₗ[φ] Q) : M ⊗[A] N →ₛₗ[φ] P ⊗[B] Q :=
  let := φ.toAlgebra
  (map (linearize f) (linearize g)).comp
    ((AlgebraTensorModule.distribBaseChange A B M N).toLinearMap.comp (tensor A B _))

lemma tensorSL_tmul (f : M →ₛₗ[φ] P) (g : N →ₛₗ[φ] Q) (x : M) (y : N) :
    tensorSL f g (x ⊗ₜ y) = f x ⊗ₜ g y := by
  let := φ.toAlgebra
  simp only [tensorSL, LinearMap.comp_apply, tensor_apply, LinearEquiv.coe_coe,
    AlgebraTensorModule.distribBaseChange_tmul, map_tmul, linearize_tmul, one_smul]

lemma tensorSL_bc {f : M →ₛₗ[φ] P} {g : N →ₛₗ[φ] Q} (hf : IsBC f) (hg : IsBC g) :
    IsBC (tensorSL f g) := by
  let := φ.toAlgebra
  exact of_equiv ((AlgebraTensorModule.distribBaseChange A B M N).trans
    (TensorProduct.congr hf.equiv hg.equiv)) (fun _ => rfl)

end IsBC

namespace Web

variable {A : Type} [CommRing A]

def tensor (U V : Web A) : Web A where
  fiber {B} _ φ := U.fiber φ ⊗[B] V.fiber φ
  send φ := IsBC.tensorSL (U.send φ) (V.send φ)
  send_id x := by
    induction x using TensorProduct.inductionWithZero with
    | zero => exact map_zero _
    | add _ _ h k => rw [map_add,h,k]
    | tmul => rw [IsBC.tensorSL_tmul,U.send_id,V.send_id]

lemma Good.tensor {U V : Web A} (h : U.Good) (k : V.Good) : (U.tensor V).Good :=
  have := h.finite
  have := h.projective
  have := k.finite
  have := k.projective
  ⟨inferInstanceAs (Module.Finite A (U.root ⊗[A] V.root)),
    inferInstanceAs (Module.Projective A (U.root ⊗[A] V.root)),
    fun φ => (h.bc φ).tensorSL_bc (k.bc φ)⟩

end Web

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Generate.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

open Bundle Filter

variable {L : Line X}

lemma Bundle.eventually_extend (b : X.Bounded) {s : X.Fn} (hs : s ∈ L.sects)
    (V : Bundle X m) (W : Bundle X p) {f : Matrix p m (L.D hs).space.Fn}
    (hf : f ∈ (V.pull (L.D hs).ι).hom (W.pull (L.D hs).ι)) :
    ∀ᶠ n : ℕ in atTop, ∃ g ∈ V.hom (W.twist (n • L)),
      g.map (L.D hs).ι.comap = (L.D hs).ι.comap (s ^ n) • f := by
  obtain ⟨N, g, hg, eq⟩ := exists_extend b hs V W hf
  refine (eventually_ge_atTop N).mono fun n hn => ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨s ^ k • g, ?_, ?_⟩
  · rw [add_smul, ← twist_twist]
    exact smul_mem (Line.pow_mem hs k) hg
  · rw [Mat.map_smul, eq, smul_smul, mul_comm, ← map_mul, ← pow_add]

private lemma gen_one [X.Admissible] {s : X.Fn} (hs : s ∈ L.sects)
    (ha : (L.D hs).space.IsAffine) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom (V.twist (n • L)),
      Mat.SplitEpi (f.map (L.D hs).ι.comap) := by
  obtain ⟨d, f, hf, r, -, e⟩ := (V.pull (L.D hs).ι).retract ha
  refine (eventually_extend (Admissible.bounded X) hs (free X (Fin d)) V (f := f)
    (by rw [pull_free]; exact hf)).mono fun n hn => ?_
  obtain ⟨g,hg,eq⟩ := hn
  refine ⟨d,g,hg,?_⟩
  rw [eq, map_pow]
  have h : IsUnit ((L.D hs).ι.comap s) := (Fn.isUnit_iff _).mpr fun x => x.property
  obtain ⟨u, hu⟩ := h.pow n
  rw [← hu]
  refine ⟨(↑u⁻¹ : (L.D hs).space.Fn) • r, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, e]

private lemma eventually_mod {P : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ i, ∀ᶠ n in atTop, P (i + n*d)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i : Fin d => h i.val)
  refine (eventually_ge_atTop (N*d)).mono fun n hn => ?_
  simpa only [Nat.mul_comm (n/d) d, Nat.mod_add_div] using
    hN (n/d) ((Nat.le_div_iff_mul_le hd).mpr hn) ⟨n % d,Nat.mod_lt n hd⟩

private lemma gen_open [X.Admissible] {U : X.Subspace} (ho : L.Opens U)
    (ha : U.space.IsAffine) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom (V.twist (n • L)),
      Mat.SplitEpi (f.map U.ι.comap) := by
  obtain ⟨d,hd,s,hs,rfl⟩ := ho
  apply eventually_mod hd
  intro i
  simpa only [add_smul, mul_smul, twist_twist] using gen_one hs ha (V.twist (i • L))

private lemma gen_fin {V : Bundle X m} {f : Matrix m p X.Fn}
    (hf : f ∈ (free X p).hom V) (he : Mat.SplitEpi f) :
    ∃ d : ℕ, ∃ g ∈ (free X (Fin d)).hom V, Mat.SplitEpi g := by
  let e := Fintype.equivFin p
  refine ⟨_, f * Mat.perm X.Fn e.symm, Bundle.mul_mem hf ?_, he.mul ⟨_, Mat.perm_symm_mul e⟩⟩
  simpa only [reindex_free] using perm_symm_mem (free X p) e

private lemma gen_cover {T : ι → X.Subspace} [Finite ι] (hc : Covers T) (V : Bundle X m)
    (h : ∀ i, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom V, Mat.SplitEpi (f.map (T i).ι.comap)) :
    ∃ d : ℕ, ∃ g ∈ (free X (Fin d)).hom V, Mat.SplitEpi g := by
  classical
  cases nonempty_fintype ι
  choose d f hf he using h
  refine gen_fin (f := Mat.scols f) ?_ (Mat.splitEpi_fn.mpr ?_)
  · rw [← sigma_free]
    exact scols_mem hf
  · intro R x
    obtain ⟨i,hx⟩ := hc x
    let y : (T i).space R := ⟨x,hx⟩
    apply Mat.SplitEpi.of_mul (f := Mat.scol (m := fun j => Fin (d j)) 1 i)
    rw [← Mat.scol_mul, Matrix.mul_one]
    exact (he i).map (Fn.eval y)

namespace Line.AmpleCover

lemma eventually_generated (h : L.AmpleCover) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ (free X (Fin d)).hom (V.twist (n • L)), Mat.SplitEpi f := by
  have := h.admissible
  obtain ⟨ι,T,a,hT⟩ := h
  have := a.finite
  exact (eventually_all.mpr fun i => gen_open (hT i) (a.affine i) V).mono
    fun _ => gen_cover a.covers _

lemma eventually_epi (h : L.AmpleCover) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ ((free X (Fin d)).twist (-(n • L))).hom V, Mat.SplitEpi f := by
  simpa only [twist_left, neg_neg] using h.eventually_generated V

lemma eventually_mono (h : L.AmpleCover) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, ∃ f ∈ V.hom ((free X (Fin d)).twist (n • L)), Mat.SplitMono f := by
  refine (h.eventually_epi V.dual).mono fun n hn => ?_
  obtain ⟨d,f,hf,he⟩ := hn
  refine ⟨d,_,mem_dual.mp ?_,he.transpose⟩
  rw [dual_twist, dual_free]
  exact hf

end Line.AmpleCover

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Defs.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Bundle

abbrev H (V : Bundle X m) (n : ℕ) := Cech.HC V (Cech.fam X) n

end Bundle

namespace Cech

structure Comparison (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) where
  val : HC V T n →ₗ[A] V.H n
  spec : Bijective (cRef V (.inl T (fam X)) n) →
    ∀ x, val (cRef V (.inl T (fam X)) n x) = cRef V (.inr T (fam X)) n x

open Classical in
def comparison (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) : Comparison V T n :=
  if h : Bijective (cRef V (.inl T (fam X)) n)
  then
    let e := LinearEquiv.ofBijective _ h
    ⟨(cRef V (.inr T (fam X)) n).comp e.symm.toLinearMap,
      fun _ x => congrArg (cRef V (.inr T (fam X)) n) (e.symm_apply_apply x)⟩
  else ⟨0,fun k => (h k).elim⟩

def toH (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) : HC V T n →ₗ[A] V.H n :=
  (comparison V T n).val

end Cech

namespace Bundle

def Hmap {V : Bundle X m} {W : Bundle X p} {f : Matrix p m X.Fn}
    (hf : f ∈ V.hom W) (n : ℕ) : V.H n →ₗ[A] W.H n :=
  Cech.cMap _ hf n

variable (V : Bundle X m)

def toH0 : V.sects →ₗ[A] V.H 0 := Cech.cSection _ _

structure PullModel (u : Y ⟶ X) (n : ℕ) where
  val : V.H n →ₗ[A] (V.pull u).H n
  eqn (x) : val x = Cech.toH _ _ _ (Cech.cPull _ _ u n x)

def pullModel (u : Y ⟶ X) (n : ℕ) : PullModel V u n := Classical.choice ⟨⟨(Cech.toH _ _ _).comp (Cech.cPull _ _ u n),fun _ => rfl⟩⟩

def Hpull (u : Y ⟶ X) (n : ℕ) : V.H n →ₗ[A] (V.pull u).H n :=
  (pullModel V u n).val

structure BaseModel (φ : A →+* B) (n : ℕ) where
  val : V.H n →ₛₗ[φ] (V.base φ).H n
  eqn (x) : val x = Cech.toH _ _ _ (Cech.cBase _ _ φ n x)

def baseModel (φ : A →+* B) (n : ℕ) : BaseModel V φ n := Classical.choice ⟨⟨(Cech.toH _ _ _).comp (Cech.cBase _ _ φ n),fun _ => rfl⟩⟩

def Hbase (φ : A →+* B) (n : ℕ) : V.H n →ₛₗ[φ] (V.base φ).H n :=
  (baseModel V φ n).val

def Concentrated (i : ℕ) : Prop := ∀ n, n ≠ i → Subsingleton (V.H n)

abbrev Acyclic : Prop := V.Concentrated 0

def Vanishes : Prop := ∀ n, Subsingleton (V.H n)

structure GoodBaseChange : Prop where
  finite n : Module.Finite A (V.H n)
  projective n : Module.Projective A (V.H n)
  bc {B : Type} [CommRing B] (φ : A →+* B) (n : ℕ) : IsBC (V.Hbase φ n)

end Bundle

namespace Line

variable (L : Line X)

abbrev H (n : ℕ) := L.bundle.H n

def toH0 : L.sects →ₗ[A] L.H 0 :=
  L.bundle.toH0.comp L.sectsEquiv.toLinearMap

def Hpull (u : Y ⟶ X) (n : ℕ) : L.H n →ₗ[A] (L.pull u).H n :=
  L.bundle.Hpull u n

def Hbase (φ : A →+* B) (n : ℕ) : L.H n →ₛₗ[φ] (L.base φ).H n :=
  L.bundle.Hbase φ n

abbrev Concentrated (i : ℕ) : Prop := L.bundle.Concentrated i

abbrev Acyclic : Prop := L.bundle.Acyclic

abbrev Vanishes : Prop := L.bundle.Vanishes

abbrev GoodBaseChange : Prop := L.bundle.GoodBaseChange

structure Polar : Prop where
  ample : L.AmpleCover
  positive : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n • L).Acyclic ∧ (n • L).GoodBaseChange

variable {L} {M : Line X} {s : X.Fn}

lemma bundle_hom (hs : s ∈ (M-L).sects) :
    Matrix.of (fun _ _ => s) ∈ L.bundle.hom M.bundle :=
  (mem_bundle_hom L M).mpr hs

def Hmap (hs : s ∈ (M-L).sects) (n : ℕ) : L.H n →ₗ[A] M.H n :=
  Bundle.Hmap (bundle_hom hs) n

end Line

class Space.Projective (X : Space A) : Prop where
  exists_polar : ∃ L : Line X, L.Polar

lemma Line.Polar.projective {L : Line X} (h : L.Polar) : X.Projective := ⟨L,h⟩

instance (priority := 100) Space.Projective.admissible [h : X.Projective] : X.Admissible := by
  obtain ⟨_,hp⟩ := h.exists_polar
  exact hp.ample.admissible

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Raw.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Cech

variable {T : ι → X.Subspace} {S : κ → X.Subspace}

variable {V : Bundle X m} {W : Bundle X p} {n : ℕ}

abbrev Raw (T : ι → X.Subspace) (m : Type) (n : ℕ) :=
  ∀ w : Word ι (n+1), ∀ ⦃R⦄ (x : X R), meet T w x → Matrix m Unit R

def read (d : (complex V T).obj n) : Raw T m n :=
  fun w _ x h => (d w).val.map (Fn.eval (X := (meet T w).space) ⟨x,h⟩)

lemma cochain_ext {d e : (complex V T).obj n}
    (h : ∀ w, ∀ {R} (x : X R) hx, read d w x hx = read e w x hx) :
    d = e :=
  funext fun w => Subtype.ext (Mat.fn_ext fun z => h w z.1 z.2)

lemma read_injective : Injective (read (V := V) (T := T) (n := n)) :=
  fun _ _ h => cochain_ext fun _ _ _ _ => by rw [h]

section

variable (d : (complex V T).obj n)

lemma read_ref {g : κ → ι} (h : Refines S T g)
    (w : Word κ (n+1)) {R} (x : X R) (hx : meet S w x) :
    read ((cxRef V h).f n d) w x hx = read d (g ∘ w) x (h.meet_le w x hx) := rfl

variable (w : Word ι (n+1))

lemma read_pull (u : Y ⟶ X) {R} (y : Y R) (hy : meet (pull T u) w y) :
    read ((cxPull V T u).f n d) w y hy = read d w (u y) hy := rfl

lemma read_base (φ : A →+* B) {R} (x : X.base φ R) (hx : meet (base T φ) w x) :
    read ((cxBase V T φ).f n d) w x hx = read d w (R := R.restrict φ) x hx := rfl

variable {R} (x : X R) (hx : meet T w x)

lemma read_map {a : Matrix p m X.Fn} (ha : a ∈ V.hom W) :
    read ((cxMap T ha).f n d) w x hx = a.map (Fn.eval x) * read d w x hx :=
  Matrix.map_mul (f := Fn.eval (X := (meet T w).space) ⟨x,hx⟩)
    (L := a.map (meet T w).ι.comap) (M := (d w).val)

lemma read_zero : read (0 : (complex V T).obj n) w x hx = 0 := rfl

lemma read_add (e : (complex V T).obj n) :
    read (d+e) w x hx = read d w x hx + read e w x hx := rfl

lemma read_neg : read (-d) w x hx = - read d w x hx := rfl

lemma read_sub (e : (complex V T).obj n) :
    read (d-e) w x hx = read d w x hx - read e w x hx := rfl

lemma read_smul (a : A) : read (a • d) w x hx = a • read d w x hx := rfl

end

lemma ref_cl {g : κ → ι} (h : Refines S T g) (z : (complex V T).Z n) :
    cRef V h n (cl V T n z) = cl _ _ _ ((cxRef V h).z n z) := by
  rw [cRef_eq, trans_cl]

lemma pull_cl (u : Y ⟶ X) (z : (complex V T).Z n) :
    cPull V T u n (cl V T n z) = cl _ _ _ ((cxPull V T u).z n z) := by
  rw [cPull_eq, trans_cl]

lemma base_cl (φ : A →+* B) (z : (complex V T).Z n) :
    cBase V T φ n (cl V T n z) = cl _ _ _ ((cxBase V T φ).z n z) := by
  rw [cBase_eq, trans_cl]

lemma map_cl {a : Matrix p m X.Fn} (ha : a ∈ V.hom W) (z : (complex V T).Z n) :
    cMap T ha n (cl V T n z) = cl _ _ _ ((cxMap T ha).z n z) := by
  rw [cMap_eq, trans_cl]

def Rep (x : HC V T n) (d : Raw T m n) : Prop :=
  ∃ z, cl V T n z = x ∧ read z.val = d

lemma exists_rep (x : HC V T n) : ∃ d, Rep x d := by
  obtain ⟨z,rfl⟩ := cl_surj x
  exact ⟨_,z,rfl,rfl⟩

namespace Rep

variable {x y : HC V T n} {d e : Raw T m n}

lemma unique (hx : Rep x d) (hy : Rep y d) : x = y := by
  obtain ⟨_,rfl,rfl⟩ := hx; obtain ⟨_,rfl,h⟩ := hy
  exact congrArg _ (Subtype.ext (read_injective h.symm))

lemma ext (hx : Rep x d) (hy : Rep y e)
    (h : ∀ w, ∀ ⦃R⦄ (z : X R) hz, d w z hz = e w z hz) : x = y :=
  have he : d = e := by funext w R z hz; exact h w z hz
  hx.unique (he ▸ hy)

lemma cl (z : (complex V T).Z n) : Rep (cl _ _ _ z) (read z.val) := ⟨z,rfl,rfl⟩

lemma cSection (T : ι → X.Subspace) (s : V.sects) :
    Rep (cSection V T s) (fun _ _ x _ => s.val.map (Fn.eval x)) :=
  ⟨zSection V T s,(cSection_eq _).symm,rfl⟩

lemma zero : Rep (0 : HC V T n) (fun _ _ _ _ => 0) := ⟨0,map_zero _,rfl⟩

lemma add (hx : Rep x d) (hy : Rep y e) :
    Rep (x+y) (fun w _ z hz => d w z hz + e w z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx; obtain ⟨zy,rfl,rfl⟩ := hy
  exact ⟨zx + zy,map_add ..,rfl⟩

lemma smul (hx : Rep x d) (a : A) :
    Rep (a • x) (fun w _ z hz => a • d w z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨a • zx,map_smul ..,rfl⟩

lemma ref (hx : Rep x d) {g : κ → ι} (h : Refines S T g) :
    Rep (cRef V h n x) (fun w _ z hz => d (g ∘ w) z (h.meet_le w z hz)) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨_,(ref_cl _ _).symm,rfl⟩

lemma pull (hx : Rep x d) (u : Y ⟶ X) :
    Rep (cPull V T u n x) (fun w _ z hz => d w (u z) hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨_,(pull_cl _ _).symm,rfl⟩

lemma base (hx : Rep x d) (φ : A →+* B) :
    Rep (cBase V T φ n x) (fun w R z hz => d w (R := R.restrict φ) z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨_,(base_cl _ _).symm,rfl⟩

lemma map (hx : Rep x d) {a : Matrix p m X.Fn} (ha : a ∈ V.hom W) :
    Rep (cMap T ha n x) (fun w _ z hz => a.map (Fn.eval z) * d w z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  refine ⟨_,(map_cl _ _).symm,?_⟩
  funext w R z hz
  exact read_map zx.1 w z hz ha

end Rep

section Functor

variable {g : κ → ι} (h : Refines S T g)

lemma ref_section (s : V.sects) :
    cRef V h 0 (cSection V T s) = cSection V S s :=
  ((Rep.cSection T s).ref h).unique (Rep.cSection S s)

lemma pull_section (u : Y ⟶ X) (s : V.sects) :
    cPull V T u 0 (cSection V T s) = cSection _ _ (V.Γpull u s) :=
  ((Rep.cSection T s).pull u).unique (Rep.cSection _ _)

lemma base_section (φ : A →+* B) (s : V.sects) :
    cBase V T φ 0 (cSection V T s) = cSection _ _ (V.Γbase φ s) :=
  ((Rep.cSection T s).base φ).unique (Rep.cSection _ _)

variable {a : Matrix p m X.Fn} (ha : a ∈ V.hom W)

lemma map_section (s : V.sects) :
    cMap T ha 0 (cSection V T s) = cSection _ _ (Bundle.Γmap ha s) :=
  ((Rep.cSection T s).map ha).ext (Rep.cSection _ _) fun _ _ z _ =>
    (Matrix.map_mul (f := Fn.eval z) (L := a) (M := s.val)).symm

lemma ref_id (x : HC V T n) : cRef V (.refl T) n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.ref _).unique hx

lemma ref_ref {ρ : Type} {R : ρ → X.Subspace} {f : ρ → κ} (k : Refines R S f) (x : HC V T n) :
    cRef V k n (cRef V h n x) = cRef V (h.comp k) n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).ref k).unique (hx.ref _)

lemma pull_ref (u : Y ⟶ X) (x : HC V T n) :
    cPull V S u n (cRef V h n x) = cRef _ (h.pull u) n (cPull V T u n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).pull u).unique ((hx.pull u).ref _)

lemma base_ref (φ : A →+* B) (x : HC V T n) :
    cBase V S φ n (cRef V h n x) = cRef _ (h.base φ) n (cBase V T φ n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).base φ).unique ((hx.base φ).ref _)

lemma map_ref (x : HC V T n) :
    cMap S ha n (cRef V h n x) = cRef W h n (cMap T ha n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).map ha).unique ((hx.map ha).ref _)

lemma pull_id (x : HC V T n) : cPull V T (𝟙 X) n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.pull _).unique hx

lemma pull_pull (u : Y ⟶ X) (v : Z ⟶ Y) (x : HC V T n) :
    cPull _ _ v n (cPull V T u n x) = cPull V T (v ≫ u) n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.pull u).pull v).unique (hx.pull (v ≫ u))

lemma base_id (x : HC V T n) : cBase V T (.id A) n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.base (.id A)).unique hx

lemma base_base (φ : A →+* B) (ψ : B →+* C) (x : HC V T n) :
    cBase _ _ ψ n (cBase V T φ n x) = cBase V T (ψ.comp φ) n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.base φ).base ψ).unique (hx.base (ψ.comp φ))

lemma base_pull (φ : A →+* B) (u : Y ⟶ X) (x : HC V T n) :
    cBase _ _ φ n (cPull V T u n x) = cPull _ _ (u.base φ) n (cBase V T φ n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.pull u).base φ).unique ((hx.base φ).pull (u.base φ))

lemma pull_map (u : Y ⟶ X) (x : HC V T n) :
    cPull W T u n (cMap T ha n x) =
      cMap _ (Bundle.comap_mem u ha) n (cPull V T u n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.map ha).pull u).unique ((hx.pull u).map (Bundle.comap_mem u ha))

lemma base_map (φ : A →+* B) (x : HC V T n) :
    cBase W T φ n (cMap T ha n x) =
      cMap _ (Bundle.extend_mem φ ha) n (cBase V T φ n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.map ha).base φ).unique ((hx.base φ).map (Bundle.extend_mem φ ha))

lemma cMap_one (x : HC V T n) : cMap T V.one_mem n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext hx (fun _ _ _ _ => by rw [Mat.map_one,Matrix.one_mul])

lemma cMap_mul {U : Bundle X q} {b : Matrix q p X.Fn} (hb : b ∈ W.hom U)
    (x : HC V T n) :
    cMap T (Bundle.mul_mem hb ha) n x = cMap T hb n (cMap T ha n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext ((hx.map ha).map hb)
    (fun _ _ _ _ => by rw [Matrix.map_mul, Matrix.mul_assoc])

lemma cMap_add {b : Matrix p m X.Fn} (hb : b ∈ V.hom W) (x : HC V T n) :
    cMap T ((V.hom W).add_mem ha hb) n x = cMap T ha n x + cMap T hb n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext ((hx.map ha).add (hx.map hb))
    (fun _ _ _ _ => by rw [Mat.map_add, Matrix.add_mul])

lemma cMap_smul (r : A) (x : HC V T n) :
    cMap T ((V.hom W).smul_of_tower_mem r ha) n x = r • cMap T ha n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext ((hx.map ha).smul r) (fun _ _ z _ => by
    rw [show (r • a).map (Fn.eval z) = r • a.map (Fn.eval z) from rfl, Matrix.smul_mul])

end Functor

end Cech

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
