import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Families

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/H/Boundary.lean -/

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

namespace Space

structure DivisorFamily (s : X.Fn) {Z : ι → Space A}
    (u : ∀ i, Z i ⟶ X) : Prop where
  finite : Finite ι
  cartier : X.Cartier s
  injective (R) : Injective (fun z : Σ i, Z i R => u z.1 z.2)
  image {R} (x : X R) : s x = 0 ↔ ∃ i y, u i y = x

structure Divisor (s : X.Fn) (u : Y ⟶ X) : Prop where
  cartier : X.Cartier s
  injective (R) : Injective (u (R := R))
  image {R} (x : X R) : s x = 0 ↔ ∃ y, u y = x

lemma Divisor.family {s : X.Fn} {u : Y ⟶ X} (h : Divisor s u) :
    DivisorFamily s (Z := fun _ : Unit => Y) (fun _ => u) where
  finite := inferInstance
  cartier := h.cartier
  injective R := by
    rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩ e
    obtain rfl : x = y := h.injective R e
    rfl
  image x := (h.image x).trans ⟨fun k => ⟨(),k⟩,fun ⟨_,k⟩ => k⟩

lemma Cartier.divisor {s : X.Fn} (h : X.Cartier s) {L : Line X} (hs : s ∈ L.sects) :
    Divisor s (L.V hs).ι where
  cartier := h
  injective _ := Subtype.val_injective
  image x := ⟨fun k => ⟨⟨x,k⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

end Space

namespace Bundle

open Cech

variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}

section OneMap

variable {Q : Bundle Y q} {b : Matrix q p Y.Fn}

def ΓpreOn (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom Q) (U : X.Subspace) :
    (P.pull U.ι).sects →ₗ[A] (Q.pull (U.pull u).ι).sects :=
  (Γmap (comap_mem (U.pull u).ι hb)).comp
    ((P.pull U.ι).Γpull (U.pullHom u))

def cxPre (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom Q) (T : ι → X.Subspace) :
    (complex P T).Hom (complex Q (Cech.pull T u)) :=
  (cxPull P T u).seq (cxMap _ hb)

end OneMap

def ΓmapOn (ha : a ∈ V.hom P) (U : X.Subspace) :
    (V.pull U.ι).sects →ₗ[A] (P.pull U.ι).sects :=
  Γmap (comap_mem U.ι ha)

section Family

variable {W : ι → Space A} {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}

variable (ha : a ∈ V.hom P) (u : ∀ i, W i ⟶ X)
  (hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i))

include hb in

def ΓpreFamilyOn (U : X.Subspace) :
    (P.pull U.ι).sects →ₗ[A] (∀ i, ((Q i).pull (U.pull (u i)).ι).sects) :=
  LinearMap.pi fun i => ΓpreOn (u i) (hb i) U

structure ChartSESFamily : Prop where
  affine i : ChartAffine' (u i)
  injective {U : X.Subspace} : U.IsChart → Injective (ΓmapOn ha U)
  exact {U : X.Subspace} : U.IsChart → Function.Exact (ΓmapOn ha U) (ΓpreFamilyOn u hb U)
  surjective {U : X.Subspace} : U.IsChart → Surjective (ΓpreFamilyOn u hb U)

def HpreFamily (n : ℕ) : P.H n →ₗ[A] (∀ i, (Q i).H n) :=
  LinearMap.pi fun i => (Hmap (hb i) n).comp (P.Hpull (u i) n)

def BoundaryOn (T : κ → X.Subspace) {n : ℕ}
    (x : ∀ i, (Q i).H n) (y : V.H (n+1)) : Prop :=
  ∃ (c : (complex V T).Z (n+1)) (d : (complex P T).obj n)
    (z : ∀ i, (complex (Q i) (Cech.pull T (u i))).Z n),
    (∀ i, (cxPre (u i) (hb i) T).f n d = (z i).1) ∧
    (cxMap T ha).f _ c.1 = (complex P T).d n d ∧
    (∀ i, toH _ _ _ (cl _ _ _ (z i)) = x i) ∧
    toH _ _ _ (cl _ _ _ c) = y

def BoundaryFamily {n : ℕ} (x : ∀ i, (Q i).H n) (y : V.H (n+1)) : Prop :=
  ∃ (κ : Type) (T : κ → X.Subspace), BasicCover T ∧ BoundaryOn ha u hb T x y

def RepresentsBoundary (n : ℕ) (l : (∀ i, (Q i).H n) →ₗ[A] V.H (n+1)) : Prop :=
  ∀ x y, BoundaryFamily ha u hb x y ↔ l x = y

structure BoundaryModel (n : ℕ) where
  val : (∀ i, (Q i).H n) →ₗ[A] V.H (n+1)
  rep : (∃ l, RepresentsBoundary ha u hb n l) → RepresentsBoundary ha u hb n val

open Classical in
def boundaryModel (n : ℕ) : BoundaryModel ha u hb n :=
  if h : ∃ l, RepresentsBoundary ha u hb n l then ⟨h.choose,fun _ => h.choose_spec⟩
  else ⟨0,fun k => (h k).elim⟩

def boundaryFamily (n : ℕ) : (∀ i, (Q i).H n) →ₗ[A] V.H (n+1) :=
  (boundaryModel ha u hb n).val

end Family

section Single

variable {Q : Bundle Y q} {b : Matrix q p Y.Fn}

variable (ha : a ∈ V.hom P) (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom Q)

structure ChartSES : Prop where
  affine : ChartAffine' u
  injective {U : X.Subspace} : U.IsChart → Injective (ΓmapOn ha U)
  exact {U : X.Subspace} : U.IsChart → Function.Exact (ΓmapOn ha U) (ΓpreOn u hb U)
  surjective {U : X.Subspace} : U.IsChart → Surjective (ΓpreOn u hb U)

def boundary (n : ℕ) : Q.H n →ₗ[A] V.H (n+1) :=
  (boundaryFamily ha (W := fun _ : Unit => Y) (Q := fun _ => Q)
    (b := fun _ => b) (fun _ => u) (fun _ => hb) n).comp
      (LinearMap.pi (fun _ => LinearMap.id))

end Single

def delta (ha : a ∈ V.hom P) {Q : Bundle X q} {b : Matrix q p X.Fn}
    (hb : b ∈ P.hom Q) (n : ℕ) : Q.H n →ₗ[A] V.H (n+1) :=
  boundary ha (𝟙 X) hb n

def boundaryPull (ha : a ∈ V.hom P) (u : Y ⟶ X) (n : ℕ) :
    (P.pull u).H n →ₗ[A] V.H (n+1) :=
  boundary ha u (one_mem _) n

def boundaryPullFamily (ha : a ∈ V.hom P) {W : ι → Space A}
    (u : ∀ i, W i ⟶ X) (n : ℕ) :
    (∀ i, (P.pull (u i)).H n) →ₗ[A] V.H (n+1) :=
  boundaryFamily ha u (b := fun _ => 1) (fun _ => one_mem _) n

end Bundle

namespace Line

variable {L M : Line X} {s : X.Fn}

def boundary (hs : s ∈ (M-L).sects) (u : Y ⟶ X) (n : ℕ) :
    (M.pull u).H n →ₗ[A] L.H (n+1) :=
  Bundle.boundaryPull (bundle_hom hs) u n

def boundaryFamily (hs : s ∈ (M-L).sects) {W : ι → Space A}
    (u : ∀ i, W i ⟶ X) (n : ℕ) :
    (∀ i, (M.pull (u i)).H n) →ₗ[A] L.H (n+1) :=
  Bundle.boundaryPullFamily (bundle_hom hs) u n

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Contract.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Web

open Function

section Determinant

open Polynomial

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

lemma one_mem_of_fibers [Module.Finite A V]
    (H : Submodule A (Module.End A V))
    (closed : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    (h : ∀ m : Ideal A, m.IsMaximal →
      ∃ k ∈ H, LinearMap.range (1 - k) ≤ m • (⊤ : Submodule A V)) :
    (1 : Module.End A V) ∈ H := by
  by_contra miss
  let I : Ideal A := H.comap (LinearMap.toSpanSingleton A _ 1)
  have proper : I ≠ ⊤ := fun he =>
    miss (one_smul A (1 : Module.End A V) ▸ (show (1:A) • 1 ∈ H from (show 1 ∈ I by rw [he]; trivial)))
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal I proper
  obtain ⟨k,hk,small⟩ := h m hm
  obtain ⟨p,mon,-,coeff,eq⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
      A (1 - k) m small
  have he (n : ℕ) : 1 - (1-k)^n ∈ H := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      convert H.add_mem ih (H.sub_mem hk (closed _ ih _ hk)) using 1
      rw [sub_mul, mul_sub, one_mul, mul_one]
      abel
  rw [aeval_eq_sum_range] at eq
  have annih : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) ∈ m := by
    apply le
    change (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) • (1 : Module.End A V) ∈ H
    rw [← sub_zero ((∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) • (1 : Module.End A V)), ← eq, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact H.sum_mem fun i _ => by rw [← smul_sub]; exact H.smul_mem _ (he i)
  have low : (∑ i ∈ Finset.range p.natDegree, p.coeff i) ∈ m :=
    m.sum_mem fun i hi => Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)) (coeff i)
  rw [Finset.sum_range_succ, mon.coeff_natDegree] at annih
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.sub_mem annih low))

end Determinant

section Field

variable {F U V W : Type*} [Field F] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module F U] [Module F V] [Module F W]

private lemma quasiInv_field (f : U →ₗ[F] V) : ∃ a : V →ₗ[F] U, ∀ x, f (a (f x)) = f x := by
  obtain ⟨b,hb⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  obtain ⟨a,ha⟩ := b.exists_extend
  subst b
  exact ⟨a, fun x => congrArg Subtype.val (DFunLike.congr_fun hb (f.rangeRestrict x))⟩

private lemma split_field (f : U →ₗ[F] V) (g : V →ₗ[F] W) (h : Exact f g) :
    ∃ (a : V →ₗ[F] U) (b : W →ₗ[F] V), ∀ x, f (a x) + b (g x) = x := by
  obtain ⟨a,ha⟩ := quasiInv_field f
  obtain ⟨b,hb⟩ := quasiInv_field g
  refine ⟨a.comp (LinearMap.id - b.comp g), b, fun x => ?_⟩
  obtain ⟨y,hy⟩ := (h (x - b (g x))).mp (by rw [map_sub,hb,sub_self])
  rw [← eq_sub_iff_add_eq, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, ← hy]
  exact ha y

end Field

variable {A B : Type} [CommRing A] [CommRing B] {U V W Z : Web A}

private lemma lift_root (hu : U.Good) (hv : V.Good) (φ : A →+* B) (h : Surjective φ)
    (f : U.fiber φ →ₗ[B] V.fiber φ) :
    ∃ a : U.root →ₗ[A] V.root, ∀ x, V.send φ (a x) = f (U.send φ x) := by
  let := Module.compHom (V.fiber φ) φ
  have := hu.projective
  let t := f.comp (U.send φ)
  obtain ⟨a,ha⟩ := Module.projective_lifting_property
    ({ V.send φ with map_smul' := (V.send φ).map_smul' } : V.root →ₗ[A] V.fiber φ)
    ({ t with map_smul' := t.map_smul' } : U.root →ₗ[A] V.fiber φ)
    ((hv.bc φ).surjective h)
  exact ⟨a, DFunLike.congr_fun ha⟩

private lemma mem_smul_of_zero (hv : V.Good) (m : Ideal A) {x : V.root}
    (h : V.send (algebraMap A (A ⧸ m)) x = 0) :
    x ∈ m • (⊤ : Submodule A V.root) := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_eq_zero_iff _ (LinearEquiv.injective _)]
  exact (hv.bc (algebraMap A (A ⧸ m))).equiv.injective (by rw [map_zero, IsBC.equiv_tmul, one_smul, h])

private lemma split_root (hu : U.Good) (hv : V.Good) (hw : W.Good)
    (f : Hom U V) (g : Hom V W)
    (zero : ∀ x, g.root (f.root x) = 0)
    (fiberwise : ∀ {F : Type} [Field F] (φ : A →+* F), Exact (f.app φ) (g.app φ)) :
    ∃ (a : V.root →ₗ[A] U.root) (b : W.root →ₗ[A] V.root),
      f.root.comp a + b.comp g.root = LinearMap.id := by
  have := hv.finite
  let H : Submodule A (Module.End A V.root) :=
    { carrier := {k | ∃ (a : V.root →ₗ[A] U.root) (b : W.root →ₗ[A] V.root),
        f.root.comp a + b.comp g.root = k}
      zero_mem' := ⟨0,0,by simp⟩, add_mem' := by
        rintro _ _ ⟨a,b,rfl⟩ ⟨a',b',rfl⟩
        exact ⟨a+a',b+b',by rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm]⟩
      smul_mem' := by
        rintro r _ ⟨a,b,rfl⟩
        exact ⟨r • a,r • b,by rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_add]⟩ }
  apply one_mem_of_fibers H
  · rintro _ ⟨a,b,rfl⟩ _ ⟨a',b',rfl⟩
    refine ⟨a.comp (f.root.comp a' + b'.comp g.root), b.comp (g.root.comp b'), ?_⟩
    ext x
    change f.root (a _) + b (g.root _) = f.root (a _) + b (g.root (f.root _ + _))
    rw [map_add g.root, zero, zero_add]; rfl
  · intro m hm
    let := Ideal.Quotient.field m
    let φ := algebraMap A (A ⧸ m)
    have surj : Surjective φ := Ideal.Quotient.mk_surjective
    obtain ⟨r,s,e⟩ := split_field _ _ (fiberwise φ)
    obtain ⟨a,ha⟩ := lift_root hv hu φ surj r
    obtain ⟨b,hb⟩ := lift_root hw hv φ surj s
    refine ⟨_,⟨a,b,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    apply mem_smul_of_zero hv m
    change V.send φ (x - (f.app (.id A) (a x) + b (g.app (.id A) x))) = 0
    rw [map_sub, map_add, ← f.comm, ha, hb, ← g.comm, e, sub_self]

def Regular (f : Hom U V) : Prop :=
  ∃ a : Hom V U, ∀ {B} [CommRing B] (φ : A →+* B) (x),
    f.app φ (a.app φ (f.app φ x)) = f.app φ x

def ExactAll (f : Hom U V) (g : Hom V W) : Prop :=
  ∀ {B} [CommRing B] (φ : A →+* B), Exact (f.app φ) (g.app φ)

lemma contract (hu : U.Good) (hv : V.Good) (hw : W.Good)
    (f : Hom U V) (g : Hom V W)
    (zero : ∀ {B} [CommRing B] (φ : A →+* B) (x), g.app φ (f.app φ x) = 0)
    (fiberwise : ∀ {F} [Field F] (φ : A →+* F), Exact (f.app φ) (g.app φ)) :
    ExactAll f g ∧ Regular f ∧ Regular g := by
  obtain ⟨a', b', e⟩ := split_root hu hv hw f g (zero _) fiberwise
  obtain ⟨a,rfl⟩ := hv.extend (V := U) a'
  obtain ⟨b,rfl⟩ := hw.extend (V := V) b'
  have eq {B} [CommRing B] (φ : A →+* B) (x) :
      f.app φ (a.app φ x) + b.app φ (g.app φ x) = x := by
    have : (f.app φ).comp (a.app φ) + (b.app φ).comp (g.app φ) = LinearMap.id := by
      apply (hv.bc φ).ext
      intro y
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        a.comm, g.comm, f.comm, b.comm, ← map_add]
      exact congrArg (V.send φ) (DFunLike.congr_fun e y)
    exact DFunLike.congr_fun this x
  have ker {B} [CommRing B] (φ : A →+* B) (x) (h : g.app φ x = 0) :
      f.app φ (a.app φ x) = x := by simpa only [h, map_zero, add_zero] using eq φ x
  refine ⟨?_,⟨a,fun φ x => ker _ _ (zero φ x)⟩,⟨b,?_⟩⟩
  · intro B _ φ x
    exact ⟨fun h => ⟨_,ker _ _ h⟩, by rintro ⟨y,rfl⟩; exact zero _ _⟩
  · intro B _ φ x
    simpa only [map_add, zero, zero_add] using congrArg (g.app φ) (eq φ x)

lemma injective_of_fibers (hu : U.Good) (hv : V.Good) (f : Hom U V)
    (fiberwise : ∀ {F} [Field F] (φ : A →+* F), Injective (f.app φ)) :
    (∀ {B} [CommRing B] (φ : A →+* B), Injective (f.app φ)) ∧ Regular f := by
  obtain ⟨h,-,r⟩ := contract hu hu hv 0 f (fun _ _ => map_zero _)
    (fun φ x => ⟨fun hx => ⟨0, fiberwise φ ((map_zero _).trans hx.symm)⟩, by
      rintro ⟨y,rfl⟩; exact map_zero _⟩)
  refine ⟨fun φ => (injective_iff_map_eq_zero _).mpr fun x hx => ?_, r⟩
  obtain ⟨_,rfl⟩ := (h φ x).mp hx
  rfl

variable {f : Hom U V} {g : Hom V W}

lemma Regular.good_ker (r : Regular g) (hv : V.Good) (f : Hom U V)
    (inj : ∀ {B} [CommRing B] (φ : A →+* B), Injective (f.app φ)) (ex : ExactAll f g) :
    U.Good := by
  obtain ⟨b,hb⟩ := r
  have h {B} [CommRing B] (φ : A →+* B) (y : V.fiber φ) :
      ∃ x, f.app φ x = y - b.app φ (g.app φ y) :=
    (ex φ _).mp (by rw [map_sub, hb, sub_self])
  choose k hk using @h
  let a : Hom V U :=
    { app := fun φ =>
        { toFun := k φ
          map_add' := fun x y => inj φ (by
            simp only [map_add,hk]
            abel)
          map_smul' := fun c y => inj φ (by rw [hk,map_smul,map_smul,map_smul,hk]; exact (smul_sub ..).symm) }
      comm := fun φ y => inj φ (by
        change f.app φ (k _ _) = f.app φ (U.send φ (k _ _))
        rw [f.comm,hk,hk,g.comm,b.comm,map_sub]) }
  refine hv.retract f a (fun φ x => inj φ ?_)
  change f.app φ (k _ _) = _
  rw [hk, (ex φ _).mpr ⟨x,rfl⟩, map_zero, sub_zero]

lemma Regular.good_coker (r : Regular f) (hv : V.Good) (g : Hom V W)
    (surj : ∀ {B} [CommRing B] (φ : A →+* B), Surjective (g.app φ)) (ex : ExactAll f g) :
    W.Good := by
  obtain ⟨a,ha⟩ := r
  have h := @surj
  choose k hk using @h
  let b {B} [CommRing B] (φ : A →+* B) (z) := k φ z - f.app φ (a.app φ (k φ z))
  have e {B} [CommRing B] (φ : A →+* B) (y) :
      b φ (g.app φ y) = y - f.app φ (a.app φ y) := by
    obtain ⟨x,hx⟩ := (ex φ (k φ (g.app φ y) - y)).mp (by rw [map_sub,hk,sub_self])
    dsimp only [b]
    rw [← sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← map_sub, ← hx, ha]
  let s : Hom W V :=
    { app := fun φ =>
        { toFun := b φ
          map_add' := by
            intro w z
            obtain ⟨x,rfl⟩ := surj φ w
            obtain ⟨y,rfl⟩ := surj φ z
            rw [← map_add, e, e, e, map_add, map_add]
            abel
          map_smul' := by
            intro c w
            obtain ⟨x,rfl⟩ := surj φ w
            rw [← map_smul, e, e, map_smul, map_smul]
            exact (smul_sub ..).symm }
      comm := fun φ z => by
        obtain ⟨y,rfl⟩ := surj _ z
        change b _ _ = V.send φ (b _ _)
        rw [← g.comm, e, e, a.comm, f.comm, map_sub] }
  refine hv.retract s g (fun φ z => ?_)
  change g.app φ (_ - f.app φ _) = _
  rw [map_sub, hk, (ex φ _).mpr ⟨_,rfl⟩, sub_zero]

end Conjectures.Bsd.SeedEcTower.AG.Web

end

end

end


/- Adapted from EC/H/Higher.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

class Cohigher : Prop where

  flat {A B : Type} [CommRing A] [CommRing B] {X : Space A} [X.Admissible]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) (n : ℕ)
      [Algebra A B] [Module.Flat A B] :
      IsBC (V.Hbase (algebraMap A B) n)

  field {F : Type} [Field F] {X : Space F} [X.Projective]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) :
      V.GoodBaseChange

  of_fibers {A : Type} [CommRing A] {X : Space A} [X.Projective]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) (q : ℕ)
      (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
        (V.base φ).Concentrated q) :
      V.Concentrated q ∧ V.GoodBaseChange

  subsingleton_of_fibers {A : Type} [CommRing A] {X : Space A} [X.Projective]
      {m : Type} [Fintype m] [DecidableEq m] (V : Bundle X m) (n : ℕ)
      (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
        Subsingleton ((V.base φ).H n)) :
      Subsingleton (V.H n)
  polarized_outerProduct {A : Type} [CommRing A] {X Y : Space A}
      {L : Line X} {M : Line Y} (h : L.Polar) (k : M.Polar) :
      (L.pull (fst X Y) + M.pull (snd X Y)).Polar
  polarized_pi {A : Type} [CommRing A] {ι : Type} [Fintype ι]
      {X : ι → Space A} (L : ∀ i, Line (X i))
      (h : ∀ i, (L i).Polar) :
      (∑ i, (L i).pull (proj X i)).Polar

  concentrated_outerProduct {F : Type} [Field F] {X Y : Space F}
      [X.Projective] [Y.Projective] {L : Line X} {M : Line Y}
      {i j : ℕ} (h : L.Concentrated i) (k : M.Concentrated j) :
      (L.pull (fst X Y) + M.pull (snd X Y)).Concentrated (i+j)
  concentrated_pi {F : Type} [Field F] {ι : Type} [Fintype ι]
      {X : ι → Space F} [∀ i, (X i).Projective]
      (L : ∀ i, Line (X i)) (q : ι → ℕ)
      (h : ∀ i, (L i).Concentrated (q i)) :
      (∑ i, (L i).pull (proj X i)).Concentrated (∑ i, q i)
  vanishes_outerProduct {F : Type} [Field F] {X Y : Space F}
      [X.Projective] [Y.Projective] (L : Line X) (M : Line Y)
      (h : L.Vanishes ∨ M.Vanishes) :
      (L.pull (fst X Y) + M.pull (snd X Y)).Vanishes
  vanishes_pi {F : Type} [Field F] {ι : Type} [Fintype ι]
      {X : ι → Space F} [∀ i, (X i).Projective]
      (L : ∀ i, Line (X i)) (j : ι)
      (h : (L j).Vanishes) :
      (∑ i, (L i).pull (proj X i)).Vanishes

variable [Cohigher]

variable {A : Type} [CommRing A]

instance Space.Projective.prod (X Y : Space A) [h : X.Projective] [k : Y.Projective] :
    (X.prod Y).Projective := by
  obtain ⟨L,hl⟩ := h.exists_polar
  obtain ⟨M,hm⟩ := k.exists_polar
  exact (Cohigher.polarized_outerProduct hl hm).projective

instance Space.Projective.pi {ι : Type} [Finite ι]
    (F : ι → Space A) [h : ∀ i, (F i).Projective] :
    (Space.pi F).Projective := by
  cases nonempty_fintype ι
  choose L hl using fun i => (h i).exists_polar
  exact (Cohigher.polarized_pi L hl).projective

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Kill.lean -/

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

variable (V : Bundle X m) {L : Line X} {s : X.Fn}

lemma mulTwist (hs : s ∈ L.sects) : s • 1 ∈ V.hom (V.twist L) :=
  Bundle.smul_mem hs V.one_mem

lemma mulTwistPow (hs : s ∈ L.sects) (k : ℕ) : s^k • 1 ∈ V.hom (V.twist (k • L)) :=
  V.mulTwist (Line.pow_mem hs k)

lemma mulReg (r : X.Reg) : r.val • 1 ∈ V.hom V :=
  (V.hom V).smul_mem r V.one_mem

end Bundle

namespace Cech

variable {V : Bundle X m} {W : Bundle X p} {U : Bundle X q}

variable {a : Matrix p m X.Fn}

variable {T : ι → X.Subspace} {n : ℕ} {x : HC V T n}

def Kills (x : HC V T n) (W : Bundle X p) (a : Matrix p m X.Fn) : Prop :=
  ∃ ha : a ∈ V.hom W, cMap T ha n x = 0

namespace Kills

lemma mem (h : Kills x W a) : a ∈ V.hom W := h.fst

lemma eq_zero (h : Kills x W a) (ha : a ∈ V.hom W) : cMap T ha n x = 0 := h.snd

lemma of_cMap {b : Matrix q p X.Fn} (ha : a ∈ V.hom W)
    (h : Kills (cMap T ha n x) U b) : Kills x U (b*a) :=
  ⟨Bundle.mul_mem h.mem ha, (cMap_mul ha h.mem x).trans (h.eq_zero _)⟩

lemma mul {b : Matrix q p X.Fn} (h : Kills x W a) (hb : b ∈ W.hom U) : Kills x U (b*a) :=
  of_cMap h.mem ⟨hb, by rw [h.eq_zero, map_zero]⟩

lemma add {b : Matrix p m X.Fn} (h : Kills x W a) (k : Kills x W b) : Kills x W (a+b) :=
  ⟨(V.hom W).add_mem h.mem k.mem, by rw [cMap_add h.mem k.mem,h.eq_zero,k.eq_zero,zero_add]⟩

lemma zero (x : HC V T n) (W : Bundle X p) : Kills x W 0 := by
  refine ⟨(V.hom W).zero_mem,?_⟩
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext .zero fun _ _ _ _ => by rw [Mat.map_zero,Matrix.zero_mul]

lemma of_one (h : Kills x V 1) : x = 0 :=
  (cMap_one x).symm.trans (h.eq_zero _)

lemma of_rep (ha : a ∈ V.hom W) (z : (complex V T).Z n) (hz : cl V T n z = x)
    (h : (cxMap T ha).f n z.val = 0) : Kills x W a := by
  have hh : (cxMap T ha).z n z = 0 := Subtype.ext h
  exact ⟨ha,by rw [←hz,map_cl,hh,map_zero]⟩

end Kills

def killIdeal (x : HC V T n) : Ideal X.Reg := by
  refine { carrier := {r | Kills x V (r.val • 1)}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro r s hr hs
    change Kills x V ((r.val+s.val) • 1)
    rw [add_smul]
    exact .add hr hs
  ·
    change Kills x V ((0:X.Fn) • 1)
    rw [zero_smul]
    exact .zero ..
  · intro r s hs
    change Kills x V ((r.val*s.val) • 1)
    have h := Kills.mul (show Kills x V (s.val • 1) from hs) (V.mulReg r)
    rwa [Matrix.smul_mul,Matrix.one_mul,smul_smul] at h

lemma of_killIdeal (h : killIdeal x = ⊤) : x = 0 := by
  have h1 : 1 ∈ killIdeal x := h.symm ▸ (show (1 : X.Reg) ∈ (⊤ : Ideal X.Reg) from trivial)
  change Kills x V ((1:X.Fn) • 1) at h1
  rw [one_smul] at h1
  exact h1.of_one

variable {L : Line X} {s t : X.Fn}

lemma Kills.dual (h : Kills x (V.twist L) (s • 1)) (ht : t ∈ (-L).sects) :
    Kills x V ((s*t) • 1) := by
  have k := h.mul ((V.twist L).mulTwist ht)
  rwa [Bundle.twist_twist,add_neg_cancel,Bundle.twist_zero,
    Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_comm t s] at k

lemma Kills.pow_step {k j : ℕ} (hs : s ∈ L.sects)
    (h : Kills (cMap T (V.mulTwistPow hs k) n x)
      ((V.twist (k • L)).twist (j • L)) (s^j • 1)) :
    Kills x (V.twist ((k+j) • L)) (s^(k+j) • 1) := by
  have hh := Kills.of_cMap _ h
  rwa [Bundle.twist_twist,← add_smul,
    Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_comm,←pow_add] at hh

lemma cl_eq_zero_iff (z : (complex V T).Z n) :
    cl V T n z = 0 ↔ (complex V T).cl n z = 0 := by
  rw [← (equiv V T n).injective.eq_iff, equiv_cl, map_zero]

lemma cl_zero_iff (z : (complex V T).Z 0) :
    cl V T 0 z = 0 ↔ z.val = 0 := by rw [cl_eq_zero_iff,Cx.cl_zero_iff]

lemma cl_succ_zero_iff (z : (complex V T).Z (n+1)) :
    cl V T (n+1) z = 0 ↔ ∃ y, (complex V T).d n y = z.val :=
  cl_eq_zero_iff z |>.trans ((complex V T).cl_succ_zero_iff z)

lemma cl_diff (d : (complex V T).obj n) :
    cl V T (n+1) ⟨(complex V T).d n d, (complex V T).dd d⟩ = 0 :=
  (cl_succ_zero_iff _).mpr ⟨d,rfl⟩

lemma cxPull_cxMap (u : Y ⟶ X) (ha : a ∈ V.hom W) (d : (complex V T).obj n) :
    (cxPull W T u).f n ((cxMap T ha).f n d) =
      (cxMap _ (Bundle.comap_mem u ha)).f n ((cxPull V T u).f n d) :=
  cochain_ext fun _ _ _ _ => by erw [read_pull,read_map,read_map,read_pull]; rfl

lemma adjust (u : Y ⟶ X) (z : (complex V T).Z (n+1)) {d}
    (hd : (complex (V.pull u) (pull T u)).d n d = (cxPull V T u).f (n+1) z.val)
    (ha : a ∈ V.hom W) (c : (complex W T).obj n)
    (hc : (cxPull W T u).f n c = (cxMap _ (Bundle.comap_mem u ha)).f n d) :
    ∃ w, cl W T (n+1) w = cMap T ha (n+1) (cl V T (n+1) z) ∧
      (cxPull W T u).f (n+1) w.val = 0 := by
  refine ⟨(cxMap T ha).z _ z - ⟨(complex W T).d n c, (complex W T).dd c⟩,
    by rw [map_cl,map_sub,cl_diff,sub_zero],?_⟩
  change (cxPull W T u).f _ ((cxMap T ha).f _ z.val - (complex W T).d n c) = 0
  rw [map_sub,← Cx.Map.commute,hc,Cx.Map.commute,hd,cxPull_cxMap,sub_self]

end Cech

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Map.lean -/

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

variable {V : Bundle X m} {W : Bundle X p} {U : Bundle X q}

variable {a a' : Matrix p m X.Fn} {b : Matrix q p X.Fn} {n : ℕ}

lemma Hmap_toH0 (ha : a ∈ V.hom W) (s : V.sects) :
    Hmap ha 0 (V.toH0 s) = W.toH0 (Γmap ha s) :=
  Cech.map_section ha s

lemma Hmap_congr (ha : a ∈ V.hom W) (ha' : a' ∈ V.hom W) (e : a = a') :
    Hmap ha n = Hmap ha' n := by subst a'; rfl

lemma Hmap_one (x : V.H n) : Hmap V.one_mem n x = x :=
  Cech.cMap_one x

lemma Hmap_mul (hb : b ∈ W.hom U) (ha : a ∈ V.hom W) (x : V.H n) :
    Hmap (mul_mem hb ha) n x = Hmap hb n (Hmap ha n x) :=
  Cech.cMap_mul ha hb x

lemma Hmap_add (ha : a ∈ V.hom W) (ha' : a' ∈ V.hom W) (x : V.H n) :
    Hmap ((V.hom W).add_mem ha ha') n x = Hmap ha n x + Hmap ha' n x :=
  Cech.cMap_add ha ha' x

lemma Hmap_smul (ha : a ∈ V.hom W) (r : A) (x : V.H n) :
    Hmap ((V.hom W).smul_of_tower_mem r ha) n x = r • Hmap ha n x :=
  Cech.cMap_smul ha r x

def Hhom (V : Bundle X m) (W : Bundle X p) (n : ℕ) :
    V.hom W →ₗ[A] V.H n →ₗ[A] W.H n where
  toFun f := Hmap f.2 n
  map_add' f g := LinearMap.ext (Hmap_add f.2 g.2)
  map_smul' r f := LinearMap.ext (Hmap_smul f.2 r)

lemma Hhom_apply (f : V.hom W) : Hhom V W n f = Hmap f.2 n := rfl

lemma Hmap_zero (x : V.H n) :
    Hmap (V.hom W).zero_mem n x = 0 :=
  DFunLike.congr_fun (map_zero (Hhom V W n)) x

lemma Hmap_sum [Fintype ι] {f : ι → Matrix p m X.Fn}
    (h : ∀ i, f i ∈ V.hom W) (ha : a ∈ V.hom W)
    (e : ∑ i, f i = a) (x : V.H n) :
    ∑ i, Hmap (h i) n x = Hmap ha n x := by
  let g : ι → V.hom W := fun i => ⟨_,h i⟩
  have : ∑ i, g i = ⟨a,ha⟩ := Subtype.ext ((map_sum (V.hom W).subtype g _).trans e)
  have hy : (Hhom V W n).flip x (∑ i, g i) = (Hhom V W n).flip x ⟨a,ha⟩ :=
    congrArg ((Hhom V W n).flip x) this
  rw [map_sum] at hy
  exact hy

lemma Hmap_leftInverse (ha : a ∈ V.hom W) {c : Matrix m p X.Fn}
    (hc : c ∈ W.hom V) (e : c * a = 1) (n : ℕ) :
    LeftInverse (Hmap hc n) (Hmap ha n) := by
  intro x
  rw [←Hmap_mul, Hmap_congr _ V.one_mem e, Hmap_one]

lemma Hmap_bijective (ha : a ∈ V.hom W) {c : Matrix m p X.Fn}
    (h : c * a = 1) (k : a * c = 1) (n : ℕ) :
    Bijective (Hmap ha n) :=
  let hc := inv_mem ha h k
  ⟨(Hmap_leftInverse ha hc h n).injective, (Hmap_leftInverse hc ha k n).surjective⟩

lemma Hmap_bijective_unit {V' : Bundle X m} {f : Matrix m m X.Fn}
    (hf : f ∈ V.hom V') (u : IsUnit f) (n : ℕ) :
    Bijective (Hmap hf n) :=
  Hmap_bijective hf u.unit.inv_val u.unit.val_inv n

def Hcongr {V' : Bundle X m} (e : V = V') (n : ℕ) : V.H n ≃ₗ[A] V'.H n :=
  e ▸ LinearEquiv.refl _ _

@[simp] lemma Hcongr_rfl : Hcongr (V := V) rfl n = LinearEquiv.refl _ _ := rfl

lemma Hcongr_apply {V' : Bundle X m} (e : V = V') (x : V.H n) :
    Hcongr e n x = Hmap (show 1 ∈ V.hom V' from by subst V'; exact V.one_mem) n x := by
  subst V'; exact (Hmap_one _).symm

end Bundle

namespace Line

variable {L M N : Line X} {s t : X.Fn} {n : ℕ}

lemma Hmap_congr (hs : s ∈ (M-L).sects) (ht : t ∈ (M-L).sects) (e : s = t) :
    Hmap hs n = Hmap ht n := by subst t; rfl

lemma one_mem_sub (L : Line X) : 1 ∈ (L-L).sects := by rw [sub_self]; exact one_mem

lemma mul_mem_comp (ht : t ∈ (N-M).sects) (hs : s ∈ (M-L).sects) :
    t * s ∈ (N-L).sects := by
  simpa only [sub_add_sub_cancel] using mul_mem ht hs

lemma Hmap_one (x : L.H n) : Hmap L.one_mem_sub n x = x := Bundle.Hmap_one x

lemma Hmap_mul (ht : t ∈ (N-M).sects) (hs : s ∈ (M-L).sects) (x : L.H n) :
    Hmap (mul_mem_comp ht hs) n x = Hmap ht n (Hmap hs n x) := by
  unfold Hmap
  rw [←Bundle.Hmap_mul, Bundle.Hmap_congr _
    (Bundle.mul_mem (bundle_hom ht) (bundle_hom hs)) (by ext; simp [Matrix.mul_apply])]

lemma Hmap_add (hs : s ∈ (M-L).sects) (ht : t ∈ (M-L).sects) (x : L.H n) :
    Hmap ((M-L).sects.add_mem hs ht) n x = Hmap hs n x + Hmap ht n x :=
  Bundle.Hmap_add (bundle_hom hs) (bundle_hom ht) x

lemma Hmap_smul (hs : s ∈ (M-L).sects) (r : A) (x : L.H n) :
    Hmap ((M-L).sects.smul_of_tower_mem r hs) n x = r • Hmap hs n x :=
  Bundle.Hmap_smul (bundle_hom hs) r x

def Hhom (L M : Line X) (n : ℕ) :
    (M-L).sects →ₗ[A] L.H n →ₗ[A] M.H n where
  toFun s := Hmap s.2 n
  map_add' s t := LinearMap.ext (Hmap_add s.2 t.2)
  map_smul' r s := LinearMap.ext (Hmap_smul s.2 r)

lemma Hhom_apply (s : (M-L).sects) : Hhom L M n s = Hmap s.2 n := rfl

lemma Hmap_zero (M : Line X) (x : L.H n) : Hmap (M-L).sects.zero_mem n x = 0 :=
  DFunLike.congr_fun (map_zero (Hhom L M n)) x

lemma Hmap_toH0 (hs : s ∈ (M-L).sects) (t : L.sects) :
    Hmap hs 0 (L.toH0 t) = M.toH0 (Γmap hs t) := by
  unfold Hmap toH0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Bundle.Hmap_toH0]
  apply congrArg M.bundle.toH0
  apply Subtype.ext
  simp only [Bundle.Γmap_val, LinearEquiv.coe_coe, sectsEquiv_val, Γmap_val]
  exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

lemma Hmap_leftInverse (hs : s ∈ (M-L).sects) (ht : t ∈ (L-M).sects)
    (e : t * s = 1) (n : ℕ) :
    LeftInverse (Hmap ht n) (Hmap hs n) := by
  intro x
  rw [← Hmap_mul, Hmap_congr _ L.one_mem_sub e, Hmap_one]

lemma Hmap_bijective (hs : s ∈ (M-L).sects) (hu : IsUnit s) (n : ℕ) :
    Bijective (Hmap hs n) := by
  have ht : (hu.unit⁻¹ : X.Fnˣ).val ∈ (L-M).sects := by
    rw [←neg_sub M L]; exact inv_mem hs
  exact ⟨(Hmap_leftInverse hs ht hu.unit.inv_val n).injective,
    (Hmap_leftInverse ht hs hu.unit.val_inv n).surjective⟩

def Hequiv (hs : s ∈ (M-L).sects) (u : IsUnit s) (n : ℕ) :
    L.H n ≃ₗ[A] M.H n :=
  LinearEquiv.ofBijective _ (Hmap_bijective hs u n)

lemma Hequiv_apply (hs : s ∈ (M-L).sects) (u : IsUnit s) (x : L.H n) :
    Hequiv hs u n x = Hmap hs n x := rfl

lemma nonempty_H_equiv (h : L.pic = M.pic) (n : ℕ) :
    Nonempty (L.H n ≃ₗ[A] M.H n) := by
  obtain ⟨_,hs,u⟩ := pic_eq.mp h
  exact ⟨Hequiv hs u n⟩

def Hcongr (h : L = M) (n : ℕ) : L.H n ≃ₗ[A] M.H n :=
  Bundle.Hcongr (congrArg bundle h) n

@[simp] lemma Hcongr_rfl : Hcongr (L := L) rfl n = LinearEquiv.refl _ _ := rfl

lemma Hcongr_apply (e : L = M) (x : L.H n) :
    Hcongr e n x = Hmap (show 1 ∈ (M-L).sects from by subst M; exact L.one_mem_sub) n x := by
  subst M; exact (Hmap_one _).symm

lemma Concentrated.of_pic {i : ℕ} (h : L.Concentrated i) (e : L.pic = M.pic) :
    M.Concentrated i :=
  fun n hn => let := h n hn; (nonempty_H_equiv e n).some.surjective.subsingleton

lemma Vanishes.of_pic (h : L.Vanishes) (e : L.pic = M.pic) : M.Vanishes :=
  fun n => let := h n; (nonempty_H_equiv e n).some.surjective.subsingleton

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Divisor.lean -/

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

variable {L : Line X} {s : X.Fn}

variable {W : ι → Space A} {u : ∀ i, W i ⟶ X}

namespace Space

private lemma glueFamily [Finite ι]
    (hu : ∀ R, Bijective (fun z : Σ i, W i R => u z.1 z.2)) (t : ∀ i, (W i).Reg) :
    ∃ f : X.Reg, ∀ i, (u i).reg f = t i := by
  let e R := Equiv.ofBijective _ (hu R)
  let f : X.Fn := fun R x =>
    let z := (e R).symm x
    (t z.1).val z.2
  have he (i) : (u i).comap f = (t i).val := Fn.ext _ _ fun {R} y =>
    congrArg (fun z : Σ i, W i R => (t z.1).val z.2) ((e R).symm_apply_apply ⟨i,y⟩)
  refine ⟨⟨f,Line.mem_zero.mp (Line.mem_sects_of_family u ?_ ?_)⟩,
    fun i => Subtype.ext (he i)⟩
  · intro R x
    obtain ⟨⟨i,y⟩,hy⟩ := (hu R).2 x
    exact ⟨i,y,hy⟩
  · intro i
    rw [he,Line.pull_zero,Line.mem_zero]
    exact (t i).property

private lemma affineFamily [Finite ι]
    (hu : ∀ R, Bijective (fun z : Σ i, W i R => u z.1 z.2))
    (hX : X.IsAffine) (i : ι) : (W i).IsAffine := by
  classical
  obtain ⟨f,hf⟩ := glueFamily hu (fun j => if j=i then 1 else 0)
  let U := (0 : Line X).D (Line.mem_zero.mpr f.property)
  have k (j) {R} (y : W j R) : U (u j y) ↔ j=i := by
    change IsUnit (evalReg y ((u j).reg f)) ↔ _
    rw [hf]
    split <;> simp [*]
  let z := U.lift (u i) (fun y => (k i y).mpr rfl)
  refine (hX.D (Line.mem_zero.mpr f.property)).of_iso (z.isoOfBijective ?_).symm
  intro R
  constructor
  · intro x y e
    have : (⟨i,x⟩ : Σ i, W i R) = ⟨i,y⟩ := (hu R).1 (congrArg Subtype.val e)
    cases this; rfl
  · rintro ⟨x,hx⟩
    obtain ⟨⟨j,y⟩,rfl⟩ := (hu R).2 x
    obtain rfl := (k j y).mp hx
    exact ⟨y,rfl⟩

namespace DivisorFamily

lemma zero (h : DivisorFamily s u) (i) {R} (y : W i R) : s (u i y) = 0 :=
  (h.image _).mpr ⟨i,y,rfl⟩

private def into (h : DivisorFamily s u) (hs : s ∈ L.sects) (i) : W i ⟶ (L.V hs).space :=
  (L.V hs).lift (u i) (fun y => h.zero i y)

private lemma bijective (h : DivisorFamily s u) (hs : s ∈ L.sects) (R) :
    Bijective (fun z : Σ i, W i R => h.into hs z.1 z.2) := by
  refine ⟨fun _ _ e => h.injective R (congrArg Subtype.val e), fun x => ?_⟩
  obtain ⟨i,y,e⟩ := (h.image _).mp (show s x.1 = 0 from x.2)
  exact ⟨⟨i,y⟩,Subtype.ext e⟩

lemma affine (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine)
    (i : ι) : (W i).IsAffine :=
  have := h.finite
  affineFamily (h.bijective hs) (hX.V hs) i

lemma reg_surjective (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine) :
    Surjective (fun f : X.Reg => fun i => (u i).reg f) := by
  have := h.finite
  intro t
  obtain ⟨g,hg⟩ := glueFamily (h.bijective hs) t
  obtain ⟨f,rfl⟩ := hX.V_surjective hs g
  exact ⟨f,funext hg⟩

private lemma reg_div (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine)
    (f : X.Reg) (hf : ∀ i, (u i).comap f.val = 0) :
    ∃ g ∈ (-L).sects, s * g = f.val := by
  rw [←Line.mem_zeroIdeal hs, ←hX.V_ker hs, RingHom.mem_ker]
  apply Subtype.ext
  apply Fn.ext
  intro R x
  obtain ⟨⟨i,y⟩,rfl⟩ := (h.bijective hs R).2 x
  exact congrArg (Fn.eval y) (hf i)

lemma restrict (h : DivisorFamily s u) {U : X.Subspace} (hU : U.Basic) :
    DivisorFamily (U.ι.comap s) (fun i => U.pullHom (u i)) where
  finite := h.finite
  cartier := h.cartier.restrict hU
  injective R := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ e
    have : (⟨i,x⟩ : Σ i, W i R) = ⟨j,y⟩ := h.injective R (congrArg Subtype.val e)
    cases this; rfl
  image := by
    rintro R ⟨x,hx⟩
    change s x = 0 ↔ _
    rw [h.image]
    exact ⟨by rintro ⟨i,y,rfl⟩; exact ⟨i,⟨y,hx⟩,rfl⟩,
      fun ⟨i,y,e⟩ => ⟨i,y.1,congrArg Subtype.val e⟩⟩

lemma chartAffine (h : DivisorFamily s u) (hs : s ∈ L.sects) (i) :
    ChartAffine' (u i) :=
  fun U hu => (h.restrict hu.basic).affine (L.comap_mem U.ι hs) hu.affine i

end DivisorFamily

lemma Divisor.zero {f : Y ⟶ X} (h : Divisor s f) {R} (y : Y R) : s (f y) = 0 :=
  (h.image _).mpr ⟨y,rfl⟩

lemma Divisor.chartAffine {f : Y ⟶ X} (h : Divisor s f) (hs : s ∈ L.sects) :
    ChartAffine' f :=
  h.family.chartAffine hs ()

end Space

namespace Bundle

lemma eq_zero_of_cartier {V : Bundle X m} {v : Matrix m Unit X.Fn}
    (hs : X.Cartier s) (hv : v ∈ V.sects) (e : s • v = 0) : v = 0 := by
  apply Mat.fn_ext
  intro R x
  obtain ⟨S,y,φ,_,rfl,hy⟩ := hs x
  have z : v.map (Fn.eval y) = 0 := by
    ext i j
    exact hy.left (show s y * _ = s y * 0 from
      (congrArg (Fn.eval y) (Matrix.ext_iff.mpr e i j)).trans (mul_zero _).symm)
  have k := mapOne_hom hv φ y
  rw [free_act,Matrix.mul_one,z,Mat.map_zero,Matrix.mul_zero] at k
  exact k

lemma Γmap_injective_of_cartier {V P : Bundle X m}
    (hs : X.Cartier s) (ha : s • 1 ∈ V.hom P) : Injective (Γmap ha) :=
  (injective_iff_map_eq_zero _).mpr fun v hv =>
    Subtype.ext (eq_zero_of_cartier hs v.property (by
      have := congrArg Subtype.val hv
      rw [Γmap_val,Matrix.smul_mul,Matrix.one_mul] at this
      exact this))

private lemma lift_sect (P : Bundle X m) (h : DivisorFamily s u) (hs : s ∈ L.sects)
    (hX : X.IsAffine) (z : ∀ i, (P.pull (u i)).sects) :
    ∃ t : P.sects, ∀ i, t.val.map (u i).comap = (z i).val := by
  obtain ⟨n,f,hf,g,hg,e⟩ := P.retract hX
  have k (i) : g.map (u i).comap * (z i).val ∈ (free (W i) (Fin n)).sects := by
    have w := comap_mem (u i) hg
    rw [pull_free] at w
    exact Bundle.mul_mem w (z i).property
  choose t ht using fun j l => h.reg_surjective hs hX (fun i =>
    ⟨_,mem_free_free.mp (k i) j l⟩)
  let q := Matrix.of fun j l => (t j l).val
  have hq : q ∈ (free X (Fin n)).sects := mem_free_free.mpr fun j l => (t j l).property
  refine ⟨⟨_,Bundle.mul_mem hf hq⟩, fun i => ?_⟩
  have key : q.map (u i).comap = g.map (u i).comap * (z i).val :=
    Matrix.ext fun j l => congrArg Subtype.val (congrFun (ht j l) i)
  change (f*q).map _ = _
  rw [Matrix.map_mul,key,←Matrix.mul_assoc,←Matrix.map_mul,e,Mat.map_one,Matrix.one_mul]

private lemma div_sect (h : DivisorFamily s u) (hs : s ∈ L.sects) (hX : X.IsAffine)
    {P : Bundle X m} (z : P.sects) (hz : ∀ i, z.val.map (u i).comap = 0) :
    ∃ t : (P.twist (-L)).sects, s • t.val = z.val := by
  obtain ⟨n,f,hf,g,hg,e⟩ := P.retract hX
  have k := mem_free_free.mp (Bundle.mul_mem hg z.property)
  have e0 (i) : (g * z.val).map (u i).comap = 0 := by rw [Matrix.map_mul,hz,Matrix.mul_zero]
  choose t ht et using fun j l => h.reg_div hs hX ⟨_,k j l⟩
    (fun i => Matrix.ext_iff.mpr (e0 i) j l)
  have hq : Matrix.of t ∈ ((free X (Fin n)).twist (-L)).sects :=
    (mem_twist_free _).mpr ht
  refine ⟨⟨_,Bundle.mul_mem (twist_mem _ hf) hq⟩, ?_⟩
  have key : s • Matrix.of t = g * z.val := Matrix.ext et
  change s • (f * Matrix.of t) = z.val
  rw [←Matrix.mul_smul,key,←Matrix.mul_assoc,e,Matrix.one_mul]

variable {V P : Bundle X m}

lemma ΓpreOn_one_val (P : Bundle X m) (u : Y ⟶ X) (U : X.Subspace) (z : (P.pull U.ι).sects) :
    (ΓpreOn u (P.pull u).one_mem U z).val = z.val.map (U.pullHom u).comap := by
  change (1 : Matrix m m Y.Fn).map (U.pull u).ι.comap * z.val.map (U.pullHom u).comap = _
  rw [Mat.map_one,Matrix.one_mul]

lemma ΓpreFamilyOn_one_val (P : Bundle X m) (u : ∀ i, W i ⟶ X) (U : X.Subspace)
    (z : (P.pull U.ι).sects) (i) :
    (ΓpreFamilyOn u (fun i => (P.pull (u i)).one_mem) U z i).val =
      z.val.map (U.pullHom (u i)).comap :=
  ΓpreOn_one_val P (u i) U z

lemma ΓmapOn_smul_one (ha : s • 1 ∈ V.hom P) (U : X.Subspace) (z : (V.pull U.ι).sects) :
    (ΓmapOn ha U z).val = U.ι.comap s • z.val := by
  change (s • (1 : Matrix m m X.Fn)).map U.ι.comap * z.val = _
  rw [Mat.map_smul,Mat.map_one,Matrix.smul_mul,Matrix.one_mul]

lemma ChartSESFamily.of_divisor (ha : s • 1 ∈ V.hom P) (h : DivisorFamily s u)
    (hs : s ∈ L.sects) (e : V.twist L = P) :
    ChartSESFamily ha u (fun i => (P.pull (u i)).one_mem) where
  affine := h.chartAffine hs
  injective {U} hu := (injective_iff_map_eq_zero _).mpr fun z hz =>
    Subtype.ext (eq_zero_of_cartier (h.restrict hu.basic).cartier z.property (by
      rw [←ΓmapOn_smul_one ha,hz]; rfl))
  surjective {U} hu z := by
    obtain ⟨t,ht⟩ := lift_sect (P.pull U.ι) (h.restrict hu.basic) (L.comap_mem U.ι hs) hu.affine z
    exact ⟨t,funext fun i => Subtype.ext ((ΓpreFamilyOn_one_val ..).trans (ht i))⟩
  exact {U} hu z := by
    constructor
    · intro hz
      have key := div_sect (h.restrict hu.basic) (L.comap_mem U.ι hs) hu.affine z
        (fun i => by rw [←ΓpreFamilyOn_one_val,hz]; rfl)
      have ee : (P.pull U.ι).twist (-(L.pull U.ι)) = V.pull U.ι := by
        rw [←e,pull_twist,twist_twist,add_neg_cancel,twist_zero]
      rw [ee] at key
      obtain ⟨t,ht⟩ := key
      exact ⟨t,Subtype.ext ((ΓmapOn_smul_one ..).trans ht)⟩
    · rintro ⟨t,rfl⟩
      funext i
      apply Subtype.ext
      have k : (U.pullHom (u i)).comap (U.ι.comap s) = 0 := Fn.ext _ _ fun y => h.zero i y.1
      rw [ΓpreFamilyOn_one_val,ΓmapOn_smul_one,Mat.map_smul,k,zero_smul]
      rfl

end Bundle

lemma Line.chartSESFamily {L M : Line X} (hs : s ∈ (M-L).sects) (h : DivisorFamily s u) :
    Bundle.ChartSESFamily (Line.bundle_hom hs) u
      (fun i => (M.bundle.pull (u i)).one_mem) := by
  suffices ∀ a : Matrix Unit Unit X.Fn, ∀ ha : a ∈ L.bundle.hom M.bundle, a = s • 1 →
      Bundle.ChartSESFamily ha u (fun i => (M.bundle.pull (u i)).one_mem) from
    this _ _ (Matrix.ext fun _ _ => (mul_one _).symm)
  rintro a ha rfl
  exact .of_divisor ha h hs (by rw [Line.twist_bundle,sub_add_cancel])

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Zero.lean -/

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

variable (V : Bundle X m) {T : ι → X.Subspace}

lemma meet_one_covers (h : Covers T) :
    Covers (fun w : Word ι 1 => meet T w) := by
  intro R x
  obtain ⟨i,hi⟩ := h x
  exact ⟨fun _ => i, fun _ => hi⟩

lemma zSection_inj (h : Covers T) : Injective (zSection V T) := by
  intro s t e
  refine Subtype.ext (Mat.fn_ext ?_)
  intro R x
  obtain ⟨w,hx⟩ := meet_one_covers h x
  exact congrArg (fun z => read z.val w x hx) e

private lemma glue_aux (z : (complex V T).Z 0) (w : Word ι 2)
    {R} (x : X R) (hx : meet T w x) :
    read z.val (Fin.tail w) x (meet_anti T (range_tail w) x hx) =
      read z.val (Coeff.fst w) x (meet_anti T (Coeff.range_fst w) x hx) := by
  have e := ((cf V T).δ_one z.val w).symm.trans (congrFun z.property w)
  exact congrArg (fun a => a.val.map (Fn.eval (X := (meet T w).space) ⟨x,hx⟩))
    (sub_eq_zero.mp e)

private lemma glue_eq (z : (complex V T).Z 0) (u v : Word ι 1)
    {R} (x : X R) (hu : meet T u x) (hv : meet T v x) :
    read z.val u x hu = read z.val v x hv := by
  let w := cons (v 0) u
  have hw : meet T w x := by rw [meet_cons]; exact ⟨hv 0,hu⟩
  have hu' : Fin.tail w = u := Fin.tail_cons ..
  have hv' : Coeff.fst w = v := by
    funext j
    rw [show j = 0 by exact Subsingleton.elim ..]
    simp [Coeff.fst,w,cons]
  clear_value w
  subst u; subst v
  exact glue_aux V z w x hw

lemma zSection_surj [Finite ι] (h : Covers T) : Surjective (zSection V T) := by
  intro z
  choose w hw using fun (R) (x : X R) => meet_one_covers h x
  let s : Matrix m Unit X.Fn :=
    Mat.fn fun {R} x => read z.val (w R x) x (hw R x)
  have e (u : Word ι 1) : s.map (meet T u).ι.comap = (z.val u).val :=
    Mat.fn_ext fun x => glue_eq V z _ _ x.1 (hw _ _) x.2
  have hs : s ∈ V.sects := by
    apply Bundle.mem_hom_of_cover (fun u : Word ι 1 => meet T u) (meet_one_covers h)
    intro u; rw [e]; exact (z.val u).property
  exact ⟨⟨s,hs⟩, Subtype.ext (funext fun u => Subtype.ext (e u))⟩

lemma cSection_bijective_of_covers [Finite ι] (h : Covers T) :
    Bijective (cSection V T) := by
  rw [show cSection V T = (cl V T 0).comp (zSection V T) from LinearMap.ext cSection_eq]
  change Bijective ((cl V T 0) ∘ (zSection V T))
  exact Bijective.comp ⟨cl_inj_zero,cl_surj⟩ ⟨zSection_inj V h,zSection_surj V h⟩

lemma cSection_bijective (h : BasicCover T) : Bijective (cSection V T) :=
  have := h.finite
  cSection_bijective_of_covers V h.covers

lemma ref_bijective_zero {S : κ → X.Subspace} (h : BasicCover T) (k : BasicCover S)
    {g : κ → ι} (e : Refines S T g) : Bijective (cRef V e 0) := by
  apply ((cSection_bijective V h).of_comp_iff _).mp
  rw [show cRef V e 0 ∘ cSection V T = cSection V S from funext (ref_section e)]
  exact cSection_bijective V k

lemma toH_cSection [X.Admissible] (h : BasicCover T) (s : V.sects) :
    toH V T 0 (cSection V T s) = V.toH0 s := by
  have hr := ref_bijective_zero V (basic_sum h (basic_fam X)) h (.inl T (fam X))
  rw [← ref_section (.inl T (fam X))]
  exact ((comparison V T 0).spec hr _).trans (ref_section _ _)

end Cech

namespace Bundle

variable (V : Bundle X m)

lemma toH0_bijective [X.Admissible] : Bijective V.toH0 :=
  Cech.cSection_bijective V (Cech.basic_fam X)

def equivH0 [X.Admissible] : V.sects ≃ₗ[A] V.H 0 :=
  LinearEquiv.ofBijective V.toH0 V.toH0_bijective

lemma equivH0_apply [X.Admissible] (s : V.sects) : V.equivH0 s = V.toH0 s := rfl

lemma Hpull_toH0 [X.Admissible] [Y.Admissible] (u : Y ⟶ X) (s : V.sects) :
    V.Hpull u 0 (V.toH0 s) = (V.pull u).toH0 (V.Γpull u s) := by
  refine ((pullModel V u 0).eqn (Cech.cSection _ _ s)).trans ?_
  rw [Cech.pull_section, Cech.toH_cSection _ (Cech.basic_pull (Cech.basic_fam X) u)]

lemma Hbase_toH0 [X.Admissible] (φ : A →+* B) (s : V.sects) :
    V.Hbase φ 0 (V.toH0 s) = (V.base φ).toH0 (V.Γbase φ s) := by
  refine ((baseModel V φ 0).eqn (Cech.cSection _ _ s)).trans ?_
  rw [Cech.base_section, Cech.toH_cSection _ (Cech.basic_base (Cech.basic_fam X) φ)]

lemma isBC_Hbase_zero_iff [X.Admissible] (φ : A →+* B) :
    IsBC (V.Hbase φ 0) ↔ IsBC (V.Γbase φ) := by
  refine ⟨fun h => h.square V.equivH0.symm.toLinearMap (V.base φ).equivH0.symm.toLinearMap
      ?_ V.equivH0.symm.bijective (V.base φ).equivH0.symm.bijective,
    fun h => h.square V.toH0 (V.base φ).toH0 (fun s => (V.Hbase_toH0 φ s).symm)
      V.toH0_bijective (V.base φ).toH0_bijective⟩
  intro x; obtain ⟨s,rfl⟩ := V.equivH0.surjective x
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [equivH0_apply,Hbase_toH0,← equivH0_apply,LinearEquiv.symm_apply_apply]

variable {V} [X.Admissible]

lemma GoodBaseChange.finite_sects (h : V.GoodBaseChange) : Module.Finite A V.sects :=
  (Module.Finite.equiv_iff V.equivH0).mpr (h.finite _)

lemma GoodBaseChange.projective_sects (h : V.GoodBaseChange) : Module.Projective A V.sects :=
  have := h.projective 0
  Module.Projective.of_equiv V.equivH0.symm

lemma GoodBaseChange.bc_sects (h : V.GoodBaseChange) (φ : A →+* B) : IsBC (V.Γbase φ) :=
  (V.isBC_Hbase_zero_iff φ).mp (h.bc φ _)

end Bundle

namespace Line

variable (L : Line X) [X.Admissible]

lemma toH0_bijective : Bijective L.toH0 :=
  L.bundle.toH0_bijective.comp L.sectsEquiv.bijective

def equivH0 : L.sects ≃ₗ[A] L.H 0 :=
  LinearEquiv.ofBijective _ L.toH0_bijective

lemma equivH0_apply (s : L.sects) : L.equivH0 s = L.toH0 s := rfl

lemma Hpull_toH0 [Y.Admissible] (u : Y ⟶ X) (s : L.sects) :
    L.Hpull u 0 (L.toH0 s) = (L.pull u).toH0 (L.Γpull u s) :=
  L.bundle.Hpull_toH0 u (L.sectsEquiv s)

lemma Hbase_toH0 (φ : A →+* B) (s : L.sects) :
    L.Hbase φ 0 (L.toH0 s) = (L.base φ).toH0 (L.Γbase φ s) :=
  L.bundle.Hbase_toH0 φ (L.sectsEquiv s)

lemma isBC_Hbase_zero_iff (φ : A →+* B) :
    IsBC (L.Hbase φ 0) ↔ IsBC (L.Γbase φ) := by
  refine ⟨fun h => h.square L.equivH0.symm.toLinearMap (L.base φ).equivH0.symm.toLinearMap
      ?_ L.equivH0.symm.bijective (L.base φ).equivH0.symm.bijective,
    fun h => h.square L.toH0 (L.base φ).toH0 (fun s => (L.Hbase_toH0 φ s).symm)
      L.toH0_bijective (L.base φ).toH0_bijective⟩
  intro x; obtain ⟨s,rfl⟩ := L.equivH0.surjective x
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [equivH0_apply,Hbase_toH0,← equivH0_apply,LinearEquiv.symm_apply_apply]

variable {L}

lemma GoodBaseChange.finite_sects (h : L.GoodBaseChange) : Module.Finite A L.sects :=
  (Module.Finite.equiv_iff L.equivH0).mpr (h.finite _)

lemma GoodBaseChange.projective_sects (h : L.GoodBaseChange) : Module.Projective A L.sects :=
  have := h.projective 0
  Module.Projective.of_equiv L.equivH0.symm

lemma GoodBaseChange.bc_sects (h : L.GoodBaseChange) (φ : A →+* B) : IsBC (L.Γbase φ) :=
  (L.isBC_Hbase_zero_iff φ).mp (h.bc φ _)

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
