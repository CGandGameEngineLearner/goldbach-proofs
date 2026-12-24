import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.AffineGeometry
import Conjectures.Bsd.ClosureP03TowerExistence.Splitting

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/AG/Exact.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {m n p q : Type}

open scoped Matrix

namespace Grid

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

lemma mat_transpose (M : ∀ i, Matrix m n (R i)) :
    g.mat (fun i => (M i)ᵀ) = (g.mat M)ᵀ := rfl

variable [Fintype m] [DecidableEq m] {M : ∀ i, Matrix m m (R i)}

lemma mat_inv_mul (h : ∀ i, IsUnit (M i)) :
    g.mat (fun i => (M i)⁻¹) * g.mat M = 1 := by
  simp_rw [← mat_mul, Mat.inv_mul (h _), mat_one]

lemma mat_unit (h : ∀ i, IsUnit (M i)) : IsUnit (g.mat M) :=
  Mat.SplitMono.unit ⟨_, mat_inv_mul g h⟩

lemma mat_inv (h : ∀ i, IsUnit (M i)) :
    g.mat (fun i => (M i)⁻¹) = (g.mat M)⁻¹ :=
  (Matrix.inv_eq_left_inv (mat_inv_mul g h)).symm

end Grid

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

namespace Mat

variable {R : Type*} [CommRing R] {M : Matrix m m R}

lemma unit_inv (h : IsUnit M) : IsUnit M⁻¹ := SplitMono.unit ⟨_,mul_inv h⟩

lemma unit_transpose (h : IsUnit M) : IsUnit Mᵀ := (SplitMono.of_unit h).transpose.unit

end Mat

namespace Bundle

variable (V : Bundle X m) (W : Bundle X n)

def dual : Bundle X m :=
  mkFast (fun t => (V.act t)⁻¹ᵀ)
    (fun t => Mat.unit_transpose (Mat.unit_inv (V.unit t)))
    (fun _ _ _ => by dsimp only; rw [V.proj, inv_one, Matrix.transpose_one])
    (fun _ _ _ => by dsimp only; rw [V.comp, Matrix.mul_inv_rev, Matrix.transpose_mul,
      Grid.mat_transpose, Grid.mat_inv _ (fun _ => V.unit _)])

lemma dual_act {S} (t : X.Test S) : V.dual.act t = (V.act t)⁻¹ᵀ := rfl

lemma pull_dual (u : Y ⟶ X) : V.dual.pull u = (V.pull u).dual := rfl

lemma base_dual (φ : A →+* B) : V.dual.base φ = (V.base φ).dual := rfl

lemma dual_free : (free X m).dual = free X m := by
  apply ext; intros; rw [dual_act, free_act, inv_one, Matrix.transpose_one]

lemma dual_dual : V.dual.dual = V := by
  apply ext
  intro S t
  rw [dual_act, dual_act, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  exact Matrix.inv_eq_left_inv (Mat.mul_inv (V.unit t))

lemma dual_twist (L : Line X) : (V.twist L).dual = V.dual.twist (-L) := by
  apply ext
  intro S t
  rw [dual_act, twist_act, twist_act, dual_act]
  have e : ((-L).act t).val * (L.act t).val = 1 := (L.act t).inv_val
  have k : (((-L).act t).val • (V.act t)⁻¹) * ((L.act t).val • V.act t) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, one_smul, Mat.inv_mul (V.unit t)]
  rw [Matrix.inv_eq_left_inv k, Matrix.transpose_smul]

lemma dualLineBundle (L : Line X) : L.bundle.dual = (-L).bundle := by
  rw [← Line.free_twist, dual_twist, dual_free, Line.free_twist]

variable {V W} {f : Matrix n m X.Fn}

lemma mem_hom_inv : f ∈ V.hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), (W.act t)⁻¹ * f.map t.tgt = f.map t.src * (V.act t)⁻¹ := by
  constructor
  · intro h S t
    apply Mat.cancel_right (V.unit t)
    rw [Matrix.mul_assoc, h t, ← Matrix.mul_assoc, Mat.inv_mul (W.unit t), Matrix.one_mul,
      Matrix.mul_assoc, Mat.inv_mul (V.unit t), Matrix.mul_one]
  · intro h S t
    apply Mat.cancel_left (Mat.unit_inv (W.unit t))
    rw [← Matrix.mul_assoc, h t, Matrix.mul_assoc, Mat.inv_mul (V.unit t), Matrix.mul_one,
      ← Matrix.mul_assoc, Mat.inv_mul (W.unit t), Matrix.one_mul]

lemma dual_mem (h : f ∈ V.hom W) : fᵀ ∈ W.dual.hom V.dual := by
  intro S t
  change (f.map t.tgt)ᵀ * _ = _ * (f.map t.src)ᵀ
  rw [dual_act, dual_act, ← Matrix.transpose_mul, mem_hom_inv.mp h t, Matrix.transpose_mul]

lemma mem_dual {d : Matrix m n X.Fn} :
    d ∈ W.dual.hom V.dual ↔ dᵀ ∈ V.hom W := by
  refine ⟨fun h => ?_, fun h => dual_mem h⟩
  simpa only [dual_dual] using dual_mem h

def dualEquiv (V : Bundle X m) (W : Bundle X n) :
    V.hom W ≃ₗ[X.Reg] W.dual.hom V.dual where
  toFun d := ⟨d.valᵀ, dual_mem d.property⟩
  invFun d := ⟨d.valᵀ, mem_dual.mp d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Frame.dual {e : Matrix m m X.Fn} (h : V.Frame e) : V.dual.Frame e⁻¹ᵀ where
  mem := by simpa only [dual_free] using dual_mem h.inv_mem
  unit := Mat.unit_transpose (Mat.unit_inv h.unit)

variable {P : Bundle X p} {Q : Bundle X q} {g : Matrix p n X.Fn}

lemma mem_of_mono (hg : g ∈ W.hom P) (i : Mat.SplitMono g)
    (h : g*f ∈ V.hom P) : f ∈ V.hom W := by
  intro S t
  apply (i.map t.tgt).cancel
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, h t, Matrix.map_mul, ← Matrix.mul_assoc,
    ← hg t, Matrix.mul_assoc]

lemma mem_of_epi (hf : f ∈ V.hom W) (e : Mat.SplitEpi f)
    (h : g*f ∈ V.hom P) : g ∈ W.hom P := by
  intro S t
  apply (e.map t.src).cancel
  rw [Matrix.mul_assoc, ← hf t, ← Matrix.mul_assoc, ← Matrix.map_mul, h t, Matrix.map_mul,
    ← Matrix.mul_assoc]

lemma lift (hf : f ∈ V.hom W) (h : Mat.Split f g) {a : Matrix n q X.Fn}
    (ha : a ∈ Q.hom W) (z : g*a=0) : ∃ b ∈ Q.hom V, f*b=a := by
  obtain ⟨b,rfl⟩ := h.lift z
  exact ⟨_, mem_of_mono hf h.mono ha, rfl⟩

lemma desc (hg : g ∈ W.hom P) (h : Mat.Split f g) {a : Matrix q n X.Fn}
    (ha : a ∈ W.hom Q) (z : a*f=0) : ∃ b ∈ P.hom Q, b*g=a := by
  obtain ⟨b,rfl⟩ := h.desc z
  exact ⟨_, mem_of_epi hg h.epi ha, rfl⟩

lemma Γmap_injective (hf : f ∈ V.hom W) (h : Mat.SplitMono f) :
    Function.Injective (Γmap hf) :=
  fun _ _ e => Subtype.ext (h.cancel (congrArg Subtype.val e))

lemma Γmap_exact (hf : f ∈ V.hom W) (hg : g ∈ W.hom P) (h : Mat.Split f g) :
    Function.Exact (Γmap hf) (Γmap hg) := by
  intro s
  constructor
  · intro e
    obtain ⟨t,ht,k⟩ := lift hf h s.property (congrArg Subtype.val e)
    exact ⟨⟨t,ht⟩, Subtype.ext k⟩
  · rintro ⟨s,rfl⟩
    apply Subtype.ext
    rw [Γmap_val, Γmap_val, ← Matrix.mul_assoc, h.zero,
      Matrix.zero_mul]
    rfl

lemma exists_subbundle (h : Mat.SplitMono f)
    (k : ∀ {S} (t : X.Test S), ∃ a : Matrix m m S, f.map t.tgt * a = W.act t * f.map t.src) :
    ∃ V : Bundle X m, f ∈ V.hom W := by
  choose a e using @k
  refine ⟨mkFast @a ?_ ?_ ?_, fun _ t => e t⟩
  · intro S t
    apply Mat.SplitMono.unit
    apply Mat.SplitMono.of_mul (g := f.map t.tgt)
    rw [e]
    exact (Mat.SplitMono.of_unit (W.unit t)).mul (h.map _)
  · intro ι R i x
    let t : X.Test (R i) := ⟨.proj R i,x⟩
    apply (h.map t.tgt).cancel
    rw [e t, show W.act t = 1 from W.proj .., Matrix.one_mul, Matrix.mul_one]
    change _ = f.map (Fn.eval (X.map _ _))
    rw [Space.map_proj]
    rfl
  · intro ι κ R S T u v x
    let s : ∀ j, X.Test (S j) := fun j => ⟨u j,x⟩
    let t : X.Test T := ⟨v, fun j => X.map (u j) x⟩
    let b : X.Test T := ⟨.thenMap u v,x⟩
    apply (h.map b.tgt).cancel
    have tg : f.map b.tgt = f.map t.tgt := congrArg (fun y => f.map (Fn.eval y))
      (X.map_thenMap u v x)
    have wa : W.act b = W.act t * v.mat (fun j => W.act (s j)) := W.comp u v x
    change f.map b.tgt * a b = f.map b.tgt * (a t * v.mat (fun j => a (s j)))
    rw [e b, tg, ← Matrix.mul_assoc, e t, wa, Matrix.mul_assoc, Matrix.mul_assoc]
    change W.act t * (v.mat _ * v.mat (fun j => f.map (s j).src)) =
      W.act t * (v.mat (fun j => f.map (s j).tgt) * v.mat _)
    simp_rw [← Grid.mat_mul, e]

lemma exists_src_ker (hg : g ∈ W.hom P) (h : Mat.Split f g) :
    ∃ V : Bundle X m, f ∈ V.hom W := by
  apply exists_subbundle h.mono
  intro S t
  apply (h.map t.tgt).lift
  rw [← Matrix.mul_assoc, hg t, Matrix.mul_assoc, (h.map t.src).zero, Matrix.mul_zero]

lemma exists_ker (hg : g ∈ W.hom P) (e : Mat.SplitEpi g) :
    ∃ (k : ℕ) (U : Bundle X (Fin k)), ∃ i ∈ U.hom W, Mat.Split i g := by
  obtain ⟨i,h⟩ := e.ker_fn
  obtain ⟨U,hi⟩ := exists_src_ker hg h
  exact ⟨_,U,i,hi,h⟩

lemma exists_tgt_coker (hf : f ∈ V.hom W) (h : Mat.Split f g) :
    ∃ P : Bundle X p, g ∈ W.hom P := by
  obtain ⟨U,hu⟩ := exists_src_ker (dual_mem hf) h.transpose
  have k := dual_mem hu
  rw [dual_dual, Matrix.transpose_transpose] at k
  exact ⟨_,k⟩

lemma exists_coker (hf : f ∈ V.hom W) (m' : Mat.SplitMono f) :
    ∃ (k : ℕ) (U : Bundle X (Fin k)), ∃ p ∈ W.hom U, Mat.Split f p := by
  obtain ⟨i,h⟩ := m'.transpose.ker_fn
  obtain ⟨U,hi⟩ := exists_tgt_coker hf h.transpose
  exact ⟨_,U,_,hi,h.transpose⟩

lemma mapOne_hom (h : f ∈ V.hom W) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    f.map (Fn.eval (X.mapOne φ x)) * V.act (.one φ x) =
      W.act (.one φ x) * (f.map (Fn.eval x)).map φ := h (.one φ x)

lemma splitEpi_mapOne (h : f ∈ V.hom W) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    Mat.SplitEpi (f.map (Fn.eval (X.mapOne φ x))) ↔
      Mat.SplitEpi ((f.map (Fn.eval x)).map φ) := by
  have e := mapOne_hom h φ x
  constructor
  · intro k
    have a := k.mul (Mat.SplitEpi.of_unit (V.unit (.one φ x)))
    rw [e] at a
    have b := (Mat.SplitEpi.of_unit (Mat.unit_inv (W.unit (.one φ x)))).mul a
    rwa [← Matrix.mul_assoc, Mat.inv_mul (W.unit _), Matrix.one_mul] at b
  · intro k
    have a := (Mat.SplitEpi.of_unit (W.unit (.one φ x))).mul k
    rw [← e] at a
    exact a.of_mul

lemma splitMono_mapOne (h : f ∈ V.hom W) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    Mat.SplitMono (f.map (Fn.eval (X.mapOne φ x))) ↔
      Mat.SplitMono ((f.map (Fn.eval x)).map φ) := by
  have e := splitEpi_mapOne (dual_mem h) φ x
  exact ⟨fun k => (e.mp k.transpose).transpose, fun k => (e.mpr k.transpose).transpose⟩

open IsLocalRing in

lemma splitEpi_of_field (h : f ∈ V.hom W)
    (k : ∀ (K : Type) [Field K] [Algebra A K] (x : X (.of A K)),
      Mat.SplitEpi (f.map (Fn.eval x))) : Mat.SplitEpi f := by
  rw [Mat.splitEpi_fn]
  intro R x
  apply Mat.SplitEpi.of_local_map (residue R) residue_surjective
  let φ : R →ₐ[A] LR.of A (ResidueField R) := IsScalarTower.toAlgHom A R (ResidueField R)
  exact (splitEpi_mapOne h φ x).mp (k _ _)

lemma splitMono_of_field (h : f ∈ V.hom W)
    (k : ∀ (K : Type) [Field K] [Algebra A K] (x : X (.of A K)),
      Mat.SplitMono (f.map (Fn.eval x))) : Mat.SplitMono f :=
  (splitEpi_of_field (dual_mem h) (fun _ _ _ x => (k _ x).transpose)).transpose

end Bundle

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/AffineBundle.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {m n p : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

namespace Bundle

section invert

variable (M : Submonoid X.Reg)

private def denominators [Small.{0} M] : Denoms X (Shrink.{0} M) where
  L _ := 0
  s := X.Reg.val.toMonoidHom.comp (M.subtype.comp Shrink.mulEquiv.toMonoidHom)
  mul _ _ := (add_zero _).symm
  mem d := Line.mem_zero.mpr (Shrink.mulEquiv d).val.property

private lemma denominators_defines [Small.{0} M] :
    (denominators M).Defines (invert M) := by
  intro S x
  constructor
  · exact fun h d => h (Shrink.mulEquiv d).val (Shrink.mulEquiv d).property
  · intro h s hs
    obtain ⟨d,e⟩ := Shrink.mulEquiv.{0}.surjective (⟨s,hs⟩ : M)
    exact congrArg (fun a : M => IsUnit (evalReg x a.val)) e ▸ h d

lemma clear_invert (b : X.Bounded) (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m (invert M).space.Fn}
    (hf : f ∈ (V.pull (invert M).ι).hom (W.pull (invert M).ι)) :
    ∃ d ∈ M, ∃ g ∈ V.hom W,
      g.map (invert M).ι.comap = (invert M).ι.comap d.val • f := by
  have := b.small
  obtain ⟨d,g,hg,k⟩ := (denominators M).clear b (denominators_defines M) V W hf
  exact ⟨_,(Shrink.mulEquiv d).property,g,by rw [← W.twist_zero]; exact hg,k⟩

lemma equal_invert (b : X.Bounded) {V : Bundle X m} {W : Bundle X n}
    {f g : Matrix n m X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    (k : f.map (invert M).ι.comap = g.map (invert M).ι.comap) :
    ∃ d ∈ M, d.val • f = d.val • g := by
  have := b.small
  obtain ⟨d,e⟩ := (denominators M).annihilate (Submodule.sub_mem _ hf hg)
    (fun x h => Matrix.ext fun i j => sub_eq_zero.mpr
      (congrArg (Fn.eval (X := (invert M).space)
        ⟨x,(denominators_defines M x).mpr h⟩) (Matrix.ext_iff.mpr k i j)))
  rw [smul_sub, sub_eq_zero] at e
  exact ⟨_,(Shrink.mulEquiv d).property,e⟩

end invert

end Bundle

namespace Space

lemma Universal.iso {R : LR A} {x : X R} (h : Universal x) (e : X ≅ Y) :
    Universal (e.hom x) := by
  intro S
  have eq : (fun g : R →ₐ[A] S => Y.mapOne g (e.hom x)) =
      (e.hom (R := S)) ∘ (fun g => X.mapOne g x) :=
    funext fun g => (e.hom.natural (.one g) (fun _ => x)).symm
  rw [eq]
  exact (bijective_hom e S).comp (h S)

lemma IsAffine.universal (h : X.IsAffine) [IsLocalRing X.Reg] :
    ∃ R, ∃ x : X R, Universal x := by
  obtain ⟨B,_,_,⟨e⟩⟩ := h
  have := (coordinates e).symm.toRingEquiv.isLocalRing
  exact ⟨_, _, (Universal.spec (.of A B)).iso e.symm⟩

lemma IsAffine.universal_at (h : X.IsAffine) (P : Ideal X.Reg) [P.IsPrime] :
    ∃ R, ∃ x : (Space.invert P.primeCompl).space R, Universal x := by
  let := (Space.invert P.primeCompl).ι.reg.toRingHom.toAlgebra
  have : IsLocalization P.primeCompl (Space.invert P.primeCompl).space.Reg :=
    h.isLocalization _
  have := IsLocalization.AtPrime.isLocalRing (Space.invert P.primeCompl).space.Reg P
  exact (h.invert _).universal

end Space

namespace Bundle

section universal

variable (V : Bundle X m) (W : Bundle X n) {R : LR A} {x : X R} (h : Universal x)

include h

lemma hom_eval_bijective :
    Function.Bijective (fun f : V.hom W => f.val.map (Fn.eval x)) := by
  constructor
  · intro f g k
    refine Subtype.ext (Mat.fn_ext ?_)
    intro S y
    obtain ⟨u,rfl⟩ := (h S).2 y
    dsimp only at k
    apply Mat.cancel_right (V.unit (.one u x))
    rw [mapOne_hom f.property, mapOne_hom g.property, k]
  · intro M
    obtain ⟨e,he⟩ := h.ff V
    obtain ⟨s,k⟩ := (W.free_eval_bijective h).2 (M * e.map (Fn.eval x))
    dsimp only at k
    refine ⟨⟨_,mul_mem s.property he.inv_mem⟩, ?_⟩
    change (s.val * e⁻¹).map _ = _
    rw [Matrix.map_mul, k, Matrix.mul_assoc, ← Matrix.map_mul, he.mul_inv,
      Mat.map_one, Matrix.mul_one]

variable {V W}

lemma universal_right_inverse {f : Matrix n m X.Fn} (hf : f ∈ V.hom W)
    (e : Mat.SplitEpi f) : ∃ g ∈ W.hom V, f*g=1 := by
  obtain ⟨s,hs⟩ := e.map (Fn.eval x)
  obtain ⟨g,rfl⟩ := (W.hom_eval_bijective V h).2 s
  have k : (⟨_,mul_mem hf g.property⟩ : W.hom W) = ⟨1,W.one_mem⟩ := by
    apply (W.hom_eval_bijective W h).1
    change (f*g.val).map _ = (1 : Matrix n n _).map _
    rw [Matrix.map_mul, hs, Mat.map_one]
  exact ⟨_,g.property,congrArg Subtype.val k⟩

end universal

lemma reg_smul_mem {V : Bundle X m} {W : Bundle X n}
    (r : X.Reg) {f : Matrix n m X.Fn} (hf : f ∈ V.hom W) :
    r.val • f ∈ V.hom W := Submodule.smul_mem _ r hf

variable {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}

private lemma clear_right (b : X.Bounded) (hf : f ∈ V.hom W)
    (M : Submonoid X.Reg)
    {t : Matrix m n (invert M).space.Fn}
    (ht : t ∈ (W.pull (invert M).ι).hom (V.pull (invert M).ι))
    (h : f.map (invert M).ι.comap * t = 1) :
    ∃ d ∈ M, ∃ g ∈ W.hom V, f*g=d.val • (1 : Matrix n n X.Fn) := by
  obtain ⟨d,hd,g,hg,k⟩ := clear_invert M b W V ht
  obtain ⟨a,ha,e⟩ := equal_invert M b (mul_mem hf hg) (reg_smul_mem d W.one_mem) (by
    rw [Matrix.map_mul, k, Matrix.mul_smul, h, Mat.map_smul, Mat.map_one])
  exact ⟨a*d,M.mul_mem ha hd,_,reg_smul_mem a hg, by rw [Matrix.mul_smul,e,smul_smul]; rfl⟩

lemma exists_right_inverse (a : X.IsAffine) (hf : f ∈ V.hom W)
    (e : Mat.SplitEpi f) : ∃ g ∈ W.hom V, f*g=1 := by
  let P (d : X.Reg) := ∃ g ∈ W.hom V, f*g=d.val • (1 : Matrix n n X.Fn)
  suffices P 1 by simpa [P]
  apply clear_to_one
  · exact ⟨0,(W.hom V).zero_mem,by simp⟩
  · rintro x y ⟨g,hg,eg⟩ ⟨k,hk,ek⟩
    exact ⟨g+k,(W.hom V).add_mem hg hk, by rw [Matrix.mul_add, eg, ek, ← add_smul]; rfl⟩
  · rintro x y ⟨g,hg,eg⟩
    exact ⟨_,reg_smul_mem x hg, by rw [Matrix.mul_smul, eg, smul_smul]; rfl⟩
  · intro p hp
    obtain ⟨R,z,hz⟩ := a.universal_at p
    obtain ⟨t,ht,h⟩ := universal_right_inverse hz (comap_mem (invert p.primeCompl).ι hf) (e.map _)
    obtain ⟨d,hd,k⟩ := clear_right a.bounded hf p.primeCompl ht h
    exact ⟨⟨_,hd⟩,k⟩

lemma exists_left_inverse (a : X.IsAffine) (hf : f ∈ V.hom W)
    (m' : Mat.SplitMono f) : ∃ g ∈ W.hom V, g*f=1 := by
  obtain ⟨g,hg,k⟩ := exists_right_inverse a (dual_mem hf) m'.transpose
  exact ⟨_,mem_dual.mp hg, by simpa using congrArg Matrix.transpose k⟩

lemma Γmap_surjective (a : X.IsAffine) (hf : f ∈ V.hom W) (e : Mat.SplitEpi f) :
    Function.Surjective (Γmap hf) := by
  obtain ⟨g,hg,k⟩ := exists_right_inverse a hf e
  exact fun t => ⟨Γmap hg t, Subtype.ext (by
    rw [Γmap_val, Γmap_val, ← Matrix.mul_assoc, k, Matrix.one_mul])⟩

lemma exists_split (a : X.IsAffine) (hf : f ∈ V.hom W)
    {P : Bundle X p} {g : Matrix p n X.Fn} (hg : g ∈ W.hom P)
    (h : Mat.Split f g) :
    ∃ r ∈ W.hom V, ∃ s ∈ P.hom W, r*f=1 ∧ g*s=1 ∧ f*r+s*g=1 := by
  obtain ⟨s,hs,k⟩ := exists_right_inverse a hg h.epi
  obtain ⟨r,hr,e⟩ := lift hf h ((W.hom W).sub_mem W.one_mem (mul_mem hs hg))
    (by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, k, Matrix.one_mul, sub_self])
  refine ⟨r,hr,s,hs,h.mono.cancel ?_,k,by rw [e, sub_add_cancel]⟩
  rw [← Matrix.mul_assoc, e, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    h.zero, Matrix.mul_zero, sub_zero, Matrix.mul_one]

variable (V)

lemma pair_at (a : X.IsAffine) (P : Ideal X.Reg) [P.IsPrime] :
    ∃ d ∈ P.primeCompl,
      ∃ f ∈ (free X m).hom V, ∃ g ∈ V.hom (free X m),
        f*g=d.val • (1 : Matrix m m X.Fn) := by
  obtain ⟨R,z,hz⟩ := a.universal_at P
  obtain ⟨t,ht⟩ := hz.ff (V.pull (invert P.primeCompl).ι)
  obtain ⟨d,hd,f,hf,k⟩ := clear_invert P.primeCompl a.bounded (free X m) V ht.mem
  have hr : IsUnit ((invert P.primeCompl).ι.comap d.val) :=
    (Fn.isUnit_iff _).mpr (fun x => x.2 d hd)
  have h : (V.pull (invert P.primeCompl).ι).Frame
      (f.map (invert P.primeCompl).ι.comap) :=
    ⟨(comap_mem _ hf : _), by
      rw [k, Algebra.smul_def]; exact (hr.map _).mul ht.unit⟩
  obtain ⟨b,hb,g,hg,e⟩ := clear_right a.bounded hf P.primeCompl h.inv_mem h.mul_inv
  exact ⟨b,hb,_,hf,_,hg,e⟩

lemma retract (a : X.IsAffine) :
    ∃ n : ℕ, ∃ f ∈ (free X (Fin n)).hom V, ∃ g ∈ V.hom (free X (Fin n)), f*g=1 := by
  let P (d : X.Reg) := ∃ (i : Type) (_ : Fintype i) (_ : DecidableEq i),
    ∃ f ∈ (free X i).hom V, ∃ g ∈ V.hom (free X i), f*g=d.val • (1 : Matrix m m X.Fn)
  suffices P 1 by
    obtain ⟨i,_,_,f,hf,g,hg,k⟩ := this
    let e := Fintype.equivFin i
    refine ⟨_, f * Mat.perm X.Fn e.symm, ?_, Mat.perm X.Fn e * g, ?_, ?_⟩
    · simpa only [reindex_free] using mul_mem hf (perm_symm_mem _ e)
    · simpa only [reindex_free] using mul_mem (perm_mem _ e) hg
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Mat.perm _ e.symm), Mat.perm_symm_mul,
        Matrix.one_mul, k]; exact one_smul _ _
  apply clear_to_one
  · exact ⟨m,inferInstance,inferInstance,0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  · rintro x y ⟨i,_,_,f,hf,g,hg,k⟩ ⟨j,_,_,f',hf',g',hg',k'⟩
    refine ⟨i ⊕ j,inferInstance,inferInstance,f.fromCols f',?_,g.fromRows g',?_,?_⟩
    · simpa only [biprod_free] using fromCols_mem hf hf'
    · simpa only [biprod_free] using fromRows_mem hg hg'
    · rw [Matrix.fromCols_mul_fromRows,k,k',← add_smul]; rfl
  · rintro x y ⟨i,_,_,f,hf,g,hg,k⟩
    exact ⟨i,inferInstance,inferInstance,_,reg_smul_mem x hf,_,hg,by rw [Matrix.smul_mul,k,smul_smul]; rfl⟩
  · intro p hp
    obtain ⟨d,hd,k⟩ := V.pair_at a p
    exact ⟨⟨d,hd⟩,m,inferInstance,inferInstance,k⟩

lemma dual_family (a : X.IsAffine) :
    ∃ (n : ℕ) (s : Fin n → Matrix m Unit X.Fn) (t : Fin n → Matrix Unit m X.Fn),
      (∀ i, s i ∈ V.sects) ∧ (∀ i, t i ∈ V.hom (free X Unit)) ∧ ∑ i, s i * t i = 1 := by
  obtain ⟨n,f,hf,g,hg,k⟩ := V.retract a
  exact ⟨_,_,_,mem_from_free_iff_col.mp hf, mem_to_free_iff_row.mp hg,
    (Mat.sum_col_mul_row f g).trans k⟩

end Bundle

lemma Space.IsAffine.dual_line (h : X.IsAffine) (L : Line X) :
    ∃ (n : ℕ) (s : Fin n → X.Fn) (t : Fin n → X.Fn),
      (∀ i, s i ∈ L.sects) ∧ (∀ i, t i ∈ (-L).sects) ∧ ∑ i, s i * t i = 1 := by
  obtain ⟨n,s,t,hs,ht,k⟩ := L.bundle.dual_family h
  refine ⟨n,fun i => s i () (), fun i => t i () (), fun i => L.mem_bundle_sects.mp (hs i),
    fun i => ?_, ?_⟩
  · simpa only [zero_sub] using (L.mem_bundle_hom 0).mp (ht i)
  · simpa [Matrix.sum_apply, Matrix.mul_apply] using Matrix.ext_iff.mpr k () ()

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Basic.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A}

def Space.Subspace.Basic (U : X.Subspace) : Prop :=
  ∃ (L : Line X) (s : X.Fn) (hs : s ∈ L.sects), U = L.D hs

namespace Line

variable {s t : X.Fn}

lemma basic_D (L : Line X) (hs : s ∈ L.sects) : (L.D hs).Basic := ⟨L,s,hs,rfl⟩

variable {L M : Line X}

lemma D_mul (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    (L+M).D (mul_mem hs ht) = L.D hs ⊓ M.D ht := by
  apply Space.Subspace.ext; intro R x; rw [D_apply, Fn.mul_apply, IsUnit.mul_iff]; exact Iff.rfl

lemma D_pow (hs : s ∈ L.sects) {n : ℕ} (hn : n ≠ 0) :
    (n • L).D (pow_mem hs n) = L.D hs := by
  apply Space.Subspace.ext; intro R x; rw [D_apply, Fn.pow_apply, isUnit_pow_iff hn, D_apply]

lemma D_eq_top (hs : s ∈ L.sects) : L.D hs = ⊤ ↔ IsUnit s := by
  rw [eq_top_iff, Fn.isUnit_iff]
  exact ⟨fun h _ x => h x trivial,fun h _ x _ => h x⟩

lemma D_one : (0 : Line X).D one_mem = ⊤ := (D_eq_top _).2 isUnit_one

lemma pull_D (hs : s ∈ L.sects) (f : Y ⟶ X) :
    (L.D hs).pull f = (L.pull f).D (L.comap_mem f hs) := rfl

lemma base_D (hs : s ∈ L.sects) (φ : A →+* B) :
    (L.D hs).base φ = (L.base φ).D (L.extend_mem φ hs) := rfl

lemma pull_V (hs : s ∈ L.sects) (f : Y ⟶ X) :
    (L.V hs).pull f = (L.pull f).V (L.comap_mem f hs) := rfl

lemma base_V (hs : s ∈ L.sects) (φ : A →+* B) :
    (L.V hs).base φ = (L.base φ).V (L.extend_mem φ hs) := rfl

end Line

namespace Space.Subspace.Basic

variable {U V : X.Subspace}

lemma top : (⊤ : X.Subspace).Basic := ⟨_,_,Line.one_mem,Line.D_one.symm⟩

lemma inf (h : U.Basic) (k : V.Basic) : (U ⊓ V).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h; obtain ⟨_,_,ht,rfl⟩ := k
  exact ⟨_,_,_,(Line.D_mul hs ht).symm⟩

lemma pull (h : U.Basic) (f : Y ⟶ X) : (U.pull f).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h
  exact ⟨_,_,_,Line.pull_D hs f⟩

lemma base (h : U.Basic) (φ : A →+* B) : (U.base φ).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h
  exact ⟨_,_,_,Line.base_D hs φ⟩

lemma mapOne_iff (h : U.Basic) {R S : LR A} (f : R →ₐ[A] S) [IsLocalHom f] (x : X R) :
    U (X.mapOne f x) ↔ U x := by
  obtain ⟨_,_,hs,rfl⟩ := h
  rw [Line.D_apply, mapOne, Line.mem_sects_grid.mp hs, Grid.one_apply,
    IsUnit.mul_iff, and_iff_right (Units.isUnit _), isUnit_map_iff, Line.D_apply]

end Space.Subspace.Basic

namespace Space

variable {ι κ : Type}

def Covers (T : ι → X.Subspace) : Prop := ∀ ⦃R⦄ (x : X R), ∃ i, T i x

variable {T : ι → X.Subspace}

namespace Covers

lemma pull (h : Covers T) (f : Y ⟶ X) : Covers (fun i => (T i).pull f) :=
  fun _ x => h (f x)

lemma base (h : Covers T) (φ : A →+* B) : Covers (fun i => (T i).base φ) :=
  fun R => @h (R.restrict φ)

lemma mono (h : Covers T) {S : κ → X.Subspace} (f : ι → κ) (k : ∀ i, T i ≤ S (f i)) :
    Covers S := by
  intro R x; obtain ⟨i, hi⟩ := h x; exact ⟨_, k i x hi⟩

lemma top [Nonempty ι] : Covers (fun _ : ι => (⊤ : X.Subspace)) :=
  fun _ _ => ⟨Classical.ofNonempty, trivial⟩

lemma inf (h : Covers T) {S : κ → X.Subspace} (k : Covers S) :
    Covers (fun p : ι × κ => T p.1 ⊓ S p.2) := by
  intro R x; obtain ⟨i, hi⟩ := h x; obtain ⟨j, hj⟩ := k x; exact ⟨(i,j), hi,hj⟩

end Covers

structure BasicCover (T : ι → X.Subspace) : Prop where
  finite : Finite ι
  basic i : (T i).Basic
  covers : Covers T

namespace BasicCover

lemma pull (h : BasicCover T) (f : Y ⟶ X) : BasicCover (fun i => (T i).pull f) :=
  ⟨h.finite, fun i => (h.basic i).pull f, h.covers.pull f⟩

lemma base (h : BasicCover T) (φ : A →+* B) : BasicCover (fun i => (T i).base φ) :=
  ⟨h.finite, fun i => (h.basic i).base φ, h.covers.base φ⟩

lemma top [Finite ι] [Nonempty ι] : BasicCover (fun _ : ι => (⊤ : X.Subspace)) :=
  ⟨inferInstance, fun _ => .top, .top⟩

lemma inf (h : BasicCover T) {S : κ → X.Subspace} (k : BasicCover S) :
    BasicCover (fun p : ι × κ => T p.1 ⊓ S p.2) :=
  have := h.finite
  have := k.finite
  ⟨inferInstance, fun _ => (h.basic _).inf (k.basic _), h.covers.inf k.covers⟩

end BasicCover

def Cartier (X : Space A) (s : X.Fn) : Prop :=
  ∀ ⦃R⦄ (x : X R), ∃ (S : LR A) (y : X S) (f : S →ₐ[A] R),
    IsLocalHom f ∧ X.mapOne f y = x ∧ IsRegular (s y)

namespace Cartier

variable {s t : X.Fn}

lemma of_isUnit (hs : IsUnit s) : X.Cartier s := fun R x =>
  ⟨R, x, .id _ _, ⟨fun _ => id⟩, mapOne_id _, ((Fn.isUnit_iff s).1 hs x).isRegular⟩

lemma one : X.Cartier 1 := of_isUnit isUnit_one

lemma pow (hs : X.Cartier s) (n : ℕ) : X.Cartier (s^n) := by
  intro R x
  obtain ⟨S, y, f, hf, rfl, hy⟩ := hs x
  exact ⟨S, y, f, hf, rfl, by rw [Fn.pow_apply]; exact hy.pow n⟩

lemma mul_unit (hs : X.Cartier s) (ht : IsUnit t) : X.Cartier (s*t) := by
  intro R x
  obtain ⟨S, y, f, hf, rfl, hy⟩ := hs x
  exact ⟨S, y, f, hf, rfl, hy.mul ((Fn.isUnit_iff t).1 ht y).isRegular⟩

lemma iso (hs : X.Cartier s) (e : Y ≅ X) : Y.Cartier (e.hom.comap s) := by
  intro R x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs (e.hom x)
  exact ⟨S, e.inv y, f, hf, by rw [← Hom.natural_one,he,inv_hom_apply],
    by rwa [Hom.comap_apply, hom_inv_apply]⟩

lemma restrict (hs : X.Cartier s) {U : X.Subspace} (h : U.Basic) :
    U.space.Cartier (U.ι.comap s) := by
  intro R x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs x.1
  exact ⟨S, ⟨y, (h.mapOne_iff f y).mp (he.symm ▸ x.2)⟩, f, hf, Subtype.ext he, hy⟩

lemma of_cover (h : Covers T) (hs : ∀ i, (T i).space.Cartier ((T i).ι.comap s)) :
    X.Cartier s := by
  intro R x
  obtain ⟨i, hx⟩ := h x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs i (R := R) ⟨x,hx⟩
  exact ⟨S, y.1, f, hf, congrArg Subtype.val he, hy⟩

end Cartier

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Atlas.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {X Y : Space A}

namespace Space

namespace Subspace

def pullHom (U : X.Subspace) (f : Y ⟶ X) : (U.pull f).space ⟶ U.space :=
  U.lift ((U.pull f).ι ≫ f) (fun x => x.2)

@[simp] lemma pullHom_apply (U : X.Subspace) (f : Y ⟶ X) {R} (x : (U.pull f).space R) :
    U.pullHom f x = ⟨f x.1, x.2⟩ := rfl

def pullIso (U : X.Subspace) (e : Y ≅ X) : (U.pull e.hom).space ≅ U.space where
  hom := U.pullHom e.hom
  inv := (U.pull e.hom).lift (U.ι ≫ e.inv) (fun x => show U (e.hom (e.inv x.1)) by
    rw [hom_inv_apply]; exact x.2)
  hom_inv_id := Hom.ext _ _ (fun x => Subtype.ext (inv_hom_apply e x.1))
  inv_hom_id := Hom.ext _ _ (fun x => Subtype.ext (hom_inv_apply e x.1))

@[simp] lemma pullIso_hom (U : X.Subspace) (e : Y ≅ X) :
    (U.pullIso e).hom = U.pullHom e.hom := rfl

def isoOfEq (U V : X.Subspace) (h : U = V) : U.space ≅ V.space where
  hom := U.incl V h.le
  inv := V.incl U h.ge
  hom_inv_id := rfl
  inv_hom_id := rfl

def isoOfTop {U : X.Subspace} (h : U = ⊤) : U.space ≅ X where
  hom := U.ι
  inv := U.lift (𝟙 X) (fun _ => h.ge _ trivial)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma isoOfTop_hom {U : X.Subspace} (h : U = ⊤) :
    (isoOfTop h).hom = U.ι := rfl

def topIso (X : Space A) : (⊤ : X.Subspace).space ≅ X := isoOfTop rfl

def infIso (U V : X.Subspace) : (U ⊓ V).space ≅ (V.pull U.ι).space where
  hom := (V.pull U.ι).lift ((U ⊓ V).incl U inf_le_left) (fun x => x.2.2)
  inv := (U ⊓ V).lift ((V.pull U.ι).ι ≫ U.ι) (fun x => ⟨x.1.2, x.2⟩)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma infIso_hom_apply (U V : X.Subspace) {R} (x : (U ⊓ V).space R) :
    (U.infIso V).hom x = ⟨⟨x.1,x.2.1⟩,x.2.2⟩ := rfl

@[simp] lemma infIso_inv_apply (U V : X.Subspace) {R} (x : (V.pull U.ι).space R) :
    (U.infIso V).inv x = ⟨x.1.1,x.1.2,x.2⟩ := rfl

def swapIso (U V : X.Subspace) : (V.pull U.ι).space ≅ (U.pull V.ι).space :=
  (U.infIso V).symm ≪≫ isoOfEq _ _ (inf_comm ..) ≪≫ V.infIso U

structure IsChart (U : X.Subspace) : Prop where
  basic : U.Basic
  affine : U.space.IsAffine

lemma IsChart.top (h : X.IsAffine) : (⊤ : X.Subspace).IsChart :=
  ⟨.top,h.of_iso (topIso X).symm⟩

end Subspace

variable {ι : Type}

structure Atlas (T : ι → X.Subspace) : Prop extends BasicCover T where
  affine i : (T i).space.IsAffine

class Admissible (X : Space A) : Prop where
  exists_atlas : ∃ (ι : Type) (T : ι → X.Subspace), Atlas T

variable {T : ι → X.Subspace}

lemma Atlas.chart (h : Atlas T) (i : ι) : (T i).IsChart :=
  ⟨h.basic i, h.affine i⟩

lemma Atlas.of_charts [Finite ι] (h : ∀ i, (T i).IsChart) (hc : Covers T) : Atlas T :=
  ⟨⟨inferInstance, fun i => (h i).basic, hc⟩, fun i => (h i).affine⟩

lemma Atlas.admissible (h : Atlas T) : X.Admissible := ⟨ι,T,h⟩

lemma Atlas.top [Finite ι] [Nonempty ι] (h : X.IsAffine) :
    Atlas (fun _ : ι => (⊤ : X.Subspace)) :=
  .of_charts (fun _ => .top h) .top

lemma IsAffine.admissible (h : X.IsAffine) : X.Admissible :=
  (Atlas.top (ι := Unit) h).admissible

instance instPtAdmissible : (pt A).Admissible := (IsAffine.pt A).admissible

instance instSpecAdmissible [Algebra A B] : (Spec A B).Admissible := (IsAffine.spec A B).admissible

variable {Y' : Space B} {φ : A →+* B}

def ChartAffine (f : Y' ⟶ X.base φ) : Prop :=
  ∀ ⦃U : X.Subspace⦄, U.IsChart → ((U.base φ).pull f).space.IsAffine

def ChartAffine' (f : Y ⟶ X) : Prop :=
  ChartAffine (φ := RingHom.id A) f

lemma ChartAffine'.iff (f : Y ⟶ X) : ChartAffine' f ↔
    ∀ ⦃U : X.Subspace⦄, U.IsChart → (U.pull f).space.IsAffine := .rfl

lemma Subspace.IsChart.pre {U : X.Subspace} (h : U.IsChart) {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : ((U.base φ).pull f).IsChart :=
  ⟨(h.basic.base φ).pull f,hf h⟩

lemma Subspace.IsChart.pull {U : X.Subspace} (h : U.IsChart) {f : Y ⟶ X}
    (hf : ChartAffine' f) : (U.pull f).IsChart :=
  ⟨h.basic.pull f,hf h⟩

lemma Atlas.pre (h : Atlas T) {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : Atlas (fun i => ((T i).base φ).pull f) :=
  ⟨(h.toBasicCover.base φ).pull f, fun i => hf (h.chart i)⟩

lemma Atlas.pull (h : Atlas T) {f : Y ⟶ X}
    (hf : ChartAffine' f) : Atlas (fun i => (T i).pull f) :=
  h.pre hf

lemma ChartAffine.comp {f : Y' ⟶ X.base φ} {ψ : B →+* C} {Z : Space C}
    {g : Z ⟶ Y'.base ψ} (hf : ChartAffine f) (hg : ChartAffine g) :
    ChartAffine (φ := ψ.comp φ) (g ≫ f.base ψ) :=
  fun _ h => hg (h.pre hf)

lemma ChartAffine'.comp {f : Y ⟶ X} {Z : Space A}
    {g : Z ⟶ Y} (hf : ChartAffine' f) (hg : ChartAffine' g) :
    ChartAffine' (g ≫ f) :=
  fun _ h => hg (h.pull hf)

lemma ChartAffine'.iso (e : Y ≅ X) : ChartAffine' e.hom :=
  fun U h => h.affine.of_iso (U.pullIso e).symm

lemma ChartAffine'.id (X : Space A) : ChartAffine' (𝟙 X) := .iso (.refl _)

lemma ChartAffine.admissible [h : X.Admissible] {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : Y'.Admissible := by
  obtain ⟨_,_,hT⟩ := h.exists_atlas
  exact (hT.pre hf).admissible

lemma ChartAffine'.admissible [X.Admissible] {f : Y ⟶ X}
    (hf : ChartAffine' f) : Y.Admissible :=
  ChartAffine.admissible hf

lemma Admissible.of_iso [X.Admissible] (e : X ≅ Y) : Y.Admissible :=
  (ChartAffine'.iso e.symm).admissible

end Space

namespace Line

def Opens (L : Line X) (U : X.Subspace) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (s : X.Fn) (hs : s ∈ (n • L).sects), U = (n • L).D hs

def AmpleCover (L : Line X) : Prop :=
  ∃ (ι : Type) (T : ι → X.Subspace), Atlas T ∧ ∀ i, L.Opens (T i)

variable {L : Line X} {U : X.Subspace}

lemma opens_D (L : Line X) {s : X.Fn} (hs : s ∈ L.sects) : L.Opens (L.D hs) :=
  ⟨1,one_pos,s,by rwa [one_smul],Subspace.ext (fun _ => .rfl)⟩

lemma Opens.top_zero : (0 : Line X).Opens ⊤ :=
  D_one (X := X) ▸ opens_D _ one_mem

lemma Opens.basic (h : L.Opens U) : U.Basic := by
  obtain ⟨_,_,_,hs,rfl⟩ := h; exact basic_D _ hs

lemma Opens.pull (h : L.Opens U) (f : Y ⟶ X) : (L.pull f).Opens (U.pull f) := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,f.comap s,by rw [← pull_nsmul]; exact comap_mem _ f hs,rfl⟩

lemma Opens.base (h : L.Opens U) (φ : A →+* B) : (L.base φ).Opens (U.base φ) := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,X.extend φ s,by rw [← base_nsmul]; exact extend_mem _ φ hs,rfl⟩

lemma Opens.nsmul (h : L.Opens U) {m : ℕ} (hm : 0 < m) : (m • L).Opens U := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,s ^ m,by rw [smul_comm]; exact pow_mem hs m, (D_pow hs hm.ne').symm⟩

lemma Opens.of_nsmul {m : ℕ} (h : (m • L).Opens U) (hm : 0 < m) : L.Opens U := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n*m,Nat.mul_pos hn hm,s,by rwa [mul_smul],rfl⟩

lemma Opens.add (h : L.Opens U) {M : Line X} {V : X.Subspace} (k : M.Opens V) :
    (L+M).Opens (U ⊓ V) := by
  obtain ⟨m,hm,s,hs,rfl⟩ := h; obtain ⟨n,hn,t,ht,rfl⟩ := k
  refine ⟨m*n,Nat.mul_pos hm hn,s^n*t^m,by
    rw [smul_add,mul_smul,mul_smul,smul_comm m n L]
    exact mul_mem (pow_mem hs n) (pow_mem ht m), ?_⟩
  rw [← D_pow hs hn.ne', ← D_pow ht hm.ne', ← D_mul]
  rfl

lemma Opens.inf (h : L.Opens U) {V : X.Subspace} (k : L.Opens V) : L.Opens (U ⊓ V) := by
  apply Opens.of_nsmul (m := 2) _ (by decide)
  rw [two_smul]
  exact h.add k

namespace AmpleCover

lemma admissible (h : L.AmpleCover) : X.Admissible := by
  obtain ⟨_,_,hT,_⟩ := h; exact hT.admissible

lemma mk {ι : Type} [Finite ι] (T : ι → X.Subspace) (h : Covers T)
    (ha : ∀ i, (T i).space.IsAffine) (ho : ∀ i, L.Opens (T i)) : L.AmpleCover :=
  ⟨ι,T,⟨⟨inferInstance, fun i => (ho i).basic,h⟩,ha⟩,ho⟩

lemma affine_zero (h : X.IsAffine) : (0 : Line X).AmpleCover :=
  ⟨Unit, _, Atlas.top h, fun _ => .top_zero⟩

lemma pre (h : L.AmpleCover) {Y' : Space B} {φ : A →+* B} {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : ((L.base φ).pull f).AmpleCover := by
  obtain ⟨_,_,hT,ho⟩ := h
  exact ⟨_,_,hT.pre hf, fun i => ((ho i).base φ).pull f⟩

lemma pull (h : L.AmpleCover) {f : Y ⟶ X}
    (hf : ChartAffine' f) : (L.pull f).AmpleCover :=
  by exact h.pre (φ := RingHom.id A) (f := f) hf

lemma mono (h : L.AmpleCover) {M : Line X}
    (k : ∀ U, L.Opens U → M.Opens U) : M.AmpleCover := by
  obtain ⟨_,_,hT,ho⟩ := h; exact ⟨_,_,hT, fun i => k _ (ho i)⟩

lemma nsmul (h : L.AmpleCover) {m : ℕ} (hm : 0 < m) : (m • L).AmpleCover :=
  h.mono fun _ k => k.nsmul hm

lemma of_nsmul {m : ℕ} (h : (m • L).AmpleCover) (hm : 0 < m) : L.AmpleCover :=
  h.mono fun _ k => k.of_nsmul hm

end AmpleCover

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Products.lean -/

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

lemma ChartAffine.base (X : Space A) (φ : A →+* B) : ChartAffine (𝟙 (X.base φ)) :=
  fun _ h => h.affine.base φ

lemma Subspace.IsChart.base {U : X.Subspace} (h : U.IsChart) (φ : A →+* B) :
    (U.base φ).IsChart :=
  ⟨h.basic.base φ, h.affine.base φ⟩

lemma Atlas.base {T : ι → X.Subspace} (h : Atlas T) (φ : A →+* B) :
    Atlas (fun i => (T i).base φ) :=
  h.pre (ChartAffine.base X φ)

instance Admissible.base [X.Admissible] (φ : A →+* B) :
    (X.base φ).Admissible :=
  (ChartAffine.base X φ).admissible

namespace Subspace

def box (U : X.Subspace) (V : Y.Subspace) : (X.prod Y).Subspace :=
  U.pull (fst X Y) ⊓ V.pull (snd X Y)

@[simp] lemma box_apply (U : X.Subspace) (V : Y.Subspace) {R} (z : X.prod Y R) :
    box U V z ↔ U z.1 ∧ V z.2 := Iff.rfl

def boxIso (U : X.Subspace) (V : Y.Subspace) : U.space.prod V.space ≅ (U.box V).space where
  hom := (U.box V).lift (U.ι.prod V.ι) (fun z => ⟨z.1.2,z.2.2⟩)
  inv := (U.lift ((U.box V).ι ≫ fst _ _) (fun z => z.2.1)).pair
    (V.lift ((U.box V).ι ≫ snd _ _) (fun z => z.2.2))
  hom_inv_id := rfl
  inv_hom_id := rfl

def prodLeftIso (U : X.Subspace) (Y : Space A) :
    U.space.prod Y ≅ (U.pull (fst X Y)).space where
  hom := (U.pull (fst X Y)).lift (U.ι.prod (𝟙 Y)) (fun z => z.1.2)
  inv := (U.pullHom (fst X Y)).pair ((U.pull (fst X Y)).ι ≫ snd X Y)
  hom_inv_id := rfl
  inv_hom_id := rfl

def prodRightIso (X : Space A) (V : Y.Subspace) :
    X.prod V.space ≅ (V.pull (snd X Y)).space where
  hom := (V.pull (snd X Y)).lift (Hom.prod (𝟙 X) V.ι) (fun z => z.2.2)
  inv := ((V.pull (snd X Y)).ι ≫ fst X Y).pair (V.pullHom (snd X Y))
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma Basic.box {U : X.Subspace} {V : Y.Subspace} (h : U.Basic) (k : V.Basic) :
    (U.box V).Basic :=
  (h.pull _).inf (k.pull _)

lemma IsChart.box {U : X.Subspace} {V : Y.Subspace} (h : U.IsChart) (k : V.IsChart) :
    (U.box V).IsChart :=
  ⟨h.basic.box k.basic,(h.affine.prod k.affine).of_iso (boxIso _ _)⟩

end Subspace

lemma Atlas.box {S : ι → X.Subspace} {T : κ → Y.Subspace} (h : Atlas S) (k : Atlas T) :
    Atlas (fun ij : ι × κ => (S ij.1).box (T ij.2)) :=
  ⟨(h.toBasicCover.pull _).inf (k.toBasicCover.pull _),
    fun _ => ((h.chart _).box (k.chart _)).affine⟩

lemma ChartAffine'.fst (X : Space A) (h : Y.IsAffine) : ChartAffine' (fst X Y) :=
  fun U hU => (hU.affine.prod h).of_iso (U.prodLeftIso Y)

lemma ChartAffine'.snd (h : X.IsAffine) (Y : Space A) : ChartAffine' (snd X Y) :=
  fun V hV => (h.prod hV.affine).of_iso (V.prodRightIso X)

instance Admissible.prod [h : X.Admissible] [k : Y.Admissible] : (X.prod Y).Admissible := by
  obtain ⟨_,_,hs⟩ := h.exists_atlas
  obtain ⟨_,_,ht⟩ := k.exists_atlas
  exact (hs.box ht).admissible

instance Admissible.pi [Finite ι] (F : ι → Space A) [h : ∀ i, (F i).Admissible] :
    (Space.pi F).Admissible := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have := @ih (fun i => F (e i)) (fun i => h (e i))
    exact of_iso (piIndexIso e F).symm
  | h_empty => exact of_iso (piEmptyIso F).symm
  | h_option ih =>
    have := @ih (fun i => F (some i)) (fun i => h (some i))
    exact of_iso (piOptionIso F).symm

end Space

namespace Line

lemma AmpleCover.base {L : Line X} (h : L.AmpleCover) (φ : A →+* B) :
    (L.base φ).AmpleCover := by
  obtain ⟨_,_,hs,ht⟩ := h
  exact ⟨_,_,hs.base φ,fun i => (ht i).base φ⟩

lemma AmpleCover.outerProduct {L : Line X} {M : Line Y} (h : L.AmpleCover) (k : M.AmpleCover) :
    (L.pull (fst X Y) + M.pull (snd X Y)).AmpleCover := by
  obtain ⟨_,_,hs,hs'⟩ := h
  obtain ⟨_,_,ht,ht'⟩ := k
  exact ⟨_,_,hs.box ht, fun _ => ((hs' _).pull _).add ((ht' _).pull _)⟩

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Chart.lean -/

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

lemma Line.pair_reg {t : X.Fn} (hs : s ∈ L.sects) (ht : t ∈ (-L).sects) : s*t ∈ X.Reg :=
  Line.mem_zero.mp (add_neg_cancel L ▸ Line.mul_mem hs ht)

def Line.zeroIdeal (L : Line X) (hs : s ∈ L.sects) : Ideal X.Reg :=
  LinearMap.range ({
    toFun t := ⟨s*t.val,pair_reg hs t.property⟩
    map_add' _ _ := Subtype.ext (mul_add ..)
    map_smul' _ _ := Subtype.ext (mul_left_comm ..)
  } : (-L).sects →ₗ[X.Reg] X.Reg)

lemma Line.mem_zeroIdeal (hs : s ∈ L.sects) (f : X.Reg) :
    f ∈ L.zeroIdeal hs ↔ ∃ t ∈ (-L).sects, s * t = f.val :=
  ⟨fun ⟨t,e⟩ => ⟨t.val,t.property,congrArg Subtype.val e⟩,
   fun ⟨t,ht,e⟩ => ⟨⟨t,ht⟩,Subtype.ext e⟩⟩

namespace Space

private lemma affine_frac (h : X.IsAffine) (U : X.Subspace) (f : ι → X.Reg)
    (g : ι → ι → X.Reg) (q : ι → U.space.Reg)
    (eqn : ∀ i j, U.ι.reg (f i) * q j = U.ι.reg (g i j))
    (hg : ∀ {S} (x : X S), ∃ i, IsUnit (evalReg x (g i i)))
    (hf : ∀ {S} (x : X S) i, IsUnit (evalReg x (f i)) → U x) :
    U.space.IsAffine := by
  have := h.small
  let D := Algebra.adjoin A (Set.range U.ι.reg ∪ Set.range q)
  let u : X.Reg →ₐ[A] D := U.ι.reg.codRestrict D fun _ =>
    Algebra.subset_adjoin (.inl ⟨_,rfl⟩)
  let Q (i) : D := ⟨q i,Algebra.subset_adjoin (.inr ⟨_,rfl⟩)⟩
  refine (affine_of_rep D.val (fun S => ⟨?_,?_⟩)).1
  · intro x y e
    exact Subtype.ext ((h.bijective S).1 (congrArg (AlgHom.comp · u) e))
  · intro φ
    obtain ⟨x,e⟩ := (h.bijective S).2 (φ.comp u)
    obtain ⟨i,hi⟩ := hg x
    have k (ψ : D →ₐ[A] S) (hψ : evalReg x = ψ.comp u) (j) :
        evalReg x (f i) * ψ (Q j) = evalReg x (g i j) := by
      rw [hψ,AlgHom.comp_apply,AlgHom.comp_apply,←map_mul]
      exact congrArg ψ (Subtype.ext (eqn i j))
    have un : IsUnit (evalReg x (f i)) :=
      isUnit_of_mul_isUnit_left ((k φ e i).symm ▸ hi)
    let y : U.space S := ⟨x,hf x i un⟩
    refine ⟨y,AlgHom.adjoin_ext ?_⟩
    rintro _ (⟨a,rfl⟩ | ⟨j,rfl⟩)
    · exact DFunLike.congr_fun e a
    · exact un.mul_left_cancel
        ((k ((evalReg y).comp D.val) rfl j).trans (k φ e j).symm)

lemma IsAffine.ideal_eq_top (h : X.IsAffine) (I : Ideal X.Reg)
    (hI : ∀ {S} (x : X S), ∃ f ∈ I, IsUnit (evalReg x f)) : I = ⊤ := by
  have k {S} (x : (Space.closed (X := X) I).space S) : False := by
    obtain ⟨f,hf,u⟩ := hI x.1
    exact u.ne_zero (x.2 f hf)
  have e := h.closed_ker I
  rw [Ideal.span_eq] at e
  rw [←e]
  exact top_unique fun _ _ => RingHom.mem_ker.mpr (Subtype.ext (Fn.ext _ _ (fun x => (k x).elim)))

private lemma dual_unit [Fintype ι] (a b : ι → X.Fn)
    (hab : ∑ i, a i * b i = 1) {S} (x : X S) :
    ∃ i, IsUnit (a i x * b i x) := by
  have e := congrArg (Fn.eval x) hab
  rw [map_sum,map_one] at e
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum (e.symm ▸ isUnit_one)
  exact ⟨i,hi⟩

lemma IsAffine.exists_unit_sect (h : X.IsAffine) (L : Line X) {S} (x : X S) :
    ∃ s ∈ L.sects, IsUnit (s x) := by
  obtain ⟨_,a,b,ha,_,hab⟩ := h.dual_line L
  obtain ⟨i,hi⟩ := dual_unit a b hab x
  exact ⟨a i,ha i,isUnit_of_mul_isUnit_left hi⟩

lemma IsAffine.D (h : X.IsAffine) (hs : s ∈ L.sects) : (L.D hs).space.IsAffine := by
  obtain ⟨n,a,b,ha,hb,hab⟩ := h.dual_line L
  let U := L.D hs
  let r := U.ι.comap
  have un : IsUnit (r s) := (Fn.isUnit_iff _).mpr (fun x => x.2)
  let t := (un.unit⁻¹).val
  have e : r s * t = 1 := Units.mul_inv un.unit
  have ht := Line.inv_mem_of_mul (L.comap_mem U.ι hs) e
  refine affine_frac h U
    (fun i => ⟨s*b i,Line.pair_reg hs (hb i)⟩)
    (fun i j => ⟨a j*b i,Line.pair_reg (ha j) (hb i)⟩)
    (fun j => ⟨r (a j)*t,Line.pair_reg (L.comap_mem U.ι (ha j)) ht⟩)
    ?_ (fun x => dual_unit a b hab x)
    (fun x i hi => isUnit_of_mul_isUnit_left (show IsUnit (s x * b i x) from hi))
  intro i j
  apply Subtype.ext
  change r (s*b i) * (r (a j)*t) = r (a j*b i)
  rw [map_mul,map_mul,mul_comm (r (a j)) t,mul_mul_mul_comm,e,one_mul,mul_comm]

lemma IsAffine.V_eq (h : X.IsAffine) (hs : s ∈ L.sects) :
    L.V hs = Space.closed (L.zeroIdeal hs : Set X.Reg) := by
  apply le_antisymm
  · intro S x hx f hf
    obtain ⟨t,_,e⟩ := (Line.mem_zeroIdeal hs f).mp hf
    change Fn.eval x f.val = 0
    rw [←e,map_mul,show Fn.eval x s = 0 from hx,zero_mul]
  · intro S x hx
    obtain ⟨t,ht,u⟩ := h.exists_unit_sect (-L) x
    have : s x * t x = 0 := hx ⟨s*t,Line.pair_reg hs ht⟩
      ((Line.mem_zeroIdeal hs _).mpr ⟨t,ht,rfl⟩)
    exact u.mul_right_cancel (this.trans (zero_mul _).symm)

lemma IsAffine.V (h : X.IsAffine) (hs : s ∈ L.sects) : (L.V hs).space.IsAffine := by
  rw [h.V_eq]; exact h.closed _

lemma IsAffine.V_surjective (h : X.IsAffine) (hs : s ∈ L.sects) :
    Surjective (L.V hs).ι.reg := by rw [h.V_eq]; exact h.closed_surjective _

lemma IsAffine.V_ker (h : X.IsAffine) (hs : s ∈ L.sects) :
    RingHom.ker (L.V hs).ι.reg = L.zeroIdeal hs := by
  rw [h.V_eq,h.closed_ker,Ideal.span_eq]

lemma IsAffine.of_basic (h : X.IsAffine) {U : X.Subspace} (hu : U.Basic) : U.space.IsAffine := by
  obtain ⟨_,_,_,rfl⟩ := hu
  exact h.D _

lemma ChartAffine.of_affine {φ : A →+* B} {Y' : Space B} (h : Y'.IsAffine)
    (f : Y' ⟶ X.base φ) : ChartAffine f :=
  fun _ hu => h.of_basic ((hu.basic.base φ).pull f)

lemma ChartAffine'.of_affine (h : Y.IsAffine) (f : Y ⟶ X) : ChartAffine' f :=
  ChartAffine.of_affine h _

lemma ChartAffine'.V (hs : s ∈ L.sects) : ChartAffine' (L.V hs).ι :=
  fun U hu => (hu.affine.V (L.comap_mem U.ι hs)).of_iso (U.swapIso (L.V hs))

lemma Subspace.Basic.chartAffine {U : X.Subspace} (h : U.Basic) : ChartAffine' U.ι :=
  fun V hv => (hv.affine.of_basic (h.pull V.ι)).of_iso (V.swapIso U)

lemma ChartAffine'.D (hs : s ∈ L.sects) : ChartAffine' (L.D hs).ι :=
  (L.basic_D hs).chartAffine

lemma Subspace.Basic.admissible [X.Admissible] {U : X.Subspace} (h : U.Basic) :
    U.space.Admissible := h.chartAffine.admissible

instance Admissible.D [X.Admissible] (hs : s ∈ L.sects) : (L.D hs).space.Admissible :=
  (ChartAffine'.D hs).admissible

instance Admissible.V [X.Admissible] (hs : s ∈ L.sects) : (L.V hs).space.Admissible :=
  (ChartAffine'.V hs).admissible

lemma Subspace.IsChart.inf {U V : X.Subspace} (h : U.IsChart) (k : V.Basic) : (U ⊓ V).IsChart :=
  ⟨h.basic.inf k,(h.affine.of_basic (k.pull U.ι)).of_iso (U.infIso V).symm⟩

variable {T : ι → X.Subspace} {S : κ → X.Subspace}

lemma BasicCover.atlas (h : BasicCover T) (k : X.IsAffine) : Atlas T :=
  ⟨h,fun i => k.of_basic (h.basic i)⟩

lemma Atlas.inf (h : Atlas T) (k : BasicCover S) :
    Atlas (fun ij : ι × κ => T ij.1 ⊓ S ij.2) :=
  ⟨h.toBasicCover.inf k,fun ij => ((h.chart ij.1).inf (k.basic ij.2)).affine⟩

lemma Admissible.bounded (X : Space A) [h : X.Admissible] : X.Bounded := by
  obtain ⟨_,T,hT⟩ := h.exists_atlas
  exact Bounded.of_cover T (@hT.covers) (fun i => (hT.affine i).bounded)

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/CommonGen.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory IsLocalRing

variable {A : Type} [CommRing A] {X : Space A} {R S T : LR A}

theorem generic_lift [X.Admissible] (x : X R) :
    ∃ S, ∃ z : X S, ∃ f : S →ₐ[A] R, X.mapOne f z = x ∧
      ∀ T (y : X T) (g : T →ₐ[A] R), IsLocalHom g → X.mapOne g y = x →
        ∃ h : S →ₐ[A] T, X.mapOne h z = y ∧ g.comp h = f := by
  obtain ⟨ι,U,hU⟩ := Admissible.exists_atlas (X := X)
  obtain ⟨i,hi⟩ := hU.covers x
  obtain ⟨B,_,_,⟨e⟩⟩ := hU.affine i
  let x' : Spec A B R := e.hom ⟨x,hi⟩
  let p := (maximalIdeal R).comap x'
  have hu (d : p.primeCompl) : IsUnit (x' d) := notMem_maximalIdeal.mp d.property
  obtain ⟨f,hf⟩ := Spec.exists_germ p x' hu
  let j := e.inv ≫ (U i).ι
  refine ⟨_, j (Spec.germ A p), f, ?_, ?_⟩
  · rw [← j.natural_one, hf]
    exact congrArg Subtype.val (inv_hom_apply e ⟨x,hi⟩)
  intro T y g hg he
  have hy := ((hU.basic i).mapOne_iff g y).mp (by rw [he]; exact hi)
  let y' := e.hom (R := T) ⟨y,hy⟩
  have eq : (Spec A B).mapOne g y' = x' :=
    (e.hom.natural_one g ⟨y,hy⟩).symm.trans
      (congrArg (fun t : (U i).space R => e.hom t)
        (show (U i).space.mapOne g ⟨y,hy⟩ = ⟨x,hi⟩ from Subtype.ext he))
  obtain ⟨h,hh⟩ := Spec.exists_germ p y' fun d => (isUnit_map_iff g _).mp (by
    change IsUnit (((Spec A B).mapOne g y') d)
    rw [eq]; apply hu)
  refine ⟨h, ?_, ?_⟩
  · rw [← j.natural_one, hh]
    exact congrArg Subtype.val (inv_hom_apply e ⟨y,hy⟩)
  · exact IsLocalization.algHom_ext (L := Localization.AtPrime p) p.primeCompl
      (show (Spec A B).mapOne g ((Spec A B).mapOne h (Spec.germ A p)) =
        (Spec A B).mapOne f (Spec.germ A p) by rw [hh, eq, hf])

variable {ι : Type} {U : ι → LR A}

theorem factor_regular (g : Grid U S) :
    ∃ (T : LR A) (k : Grid U T) (f : T →ₐ[A] S),
      IsLocalHom f ∧ f.comp k = g ∧
      ∀ z : ∀ i, U i, (∀ i, IsRegular (z i)) → IsRegular (k z) := by
  let D := ∀ i, U i
  let p := (maximalIdeal S).comap g
  have hu (x : p.primeCompl) : IsUnit (g x) := notMem_maximalIdeal.mp x.property
  obtain ⟨f,he⟩ := Spec.exists_germ p (show Spec A D S from g) hu
  let L := Localization.AtPrime p
  refine ⟨_, Spec.germ A p, f, ?_, he, ?_⟩
  · constructor
    intro x hx
    have he' (a : D) : f (algebraMap D L a) = g a := DFunLike.congr_fun he a
    obtain ⟨⟨y,d⟩,hd⟩ := IsLocalization.surj p.primeCompl (S := L) x
    change x * algebraMap D L d = algebraMap D L y at hd
    have hh : IsUnit (g y) := by
      rw [← he', ← hd, map_mul, he']
      exact hx.mul (hu d)
    have hy := (IsLocalization.AtPrime.isUnit_to_map_iff L p y).mpr
      (notMem_maximalIdeal.mpr hh)
    rw [← hd] at hy
    exact isUnit_of_mul_isUnit_left hy
  · intro z hz
    have hr : IsRegular z := ⟨fun _ _ h => funext (fun i => (hz i).1 (congrFun h i)),
      fun _ _ h => funext (fun i => (hz i).2 (congrFun h i))⟩
    rw [isRegular_iff_mem_nonZeroDivisors] at hr ⊢
    exact IsLocalization.nonZeroDivisors_le_comap p.primeCompl L hr

variable {Y : Space A} {L : Line X} {s : X.Fn}

theorem Cartier.solve [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (Z : (X.prod Y).Subspace) (he : ∀ R (x : X R), ∃ y, Z (x,y))
    (hu : ∀ R (x : X R) {y y'}, IsRegular (s x) → Z (x,y) → Z (x,y') → y = y') :
    ∃ f : X ⟶ Y, ∀ R (x : X R), Z (x, f x) := by
  have mapOne {R S : LR A} {x : X R} {y} (h : Z (x,y)) (g : R →ₐ[A] S) :
      Z (X.mapOne g x, Y.mapOne g y) :=
    Z.map_mem (.one g) fun _ => h
  have key (R) (x : X R) : ∃ y, Z (x,y) ∧
      ∀ T (x' : X T) (f : T →ₐ[A] R) y',
      IsLocalHom f → X.mapOne f x' = x → IsRegular (s x') → Z (x',y') →
        Y.mapOne f y' = y := by
    obtain ⟨S,z,g,rfl,hg⟩ := generic_lift x
    obtain ⟨w,hw⟩ := he S z
    refine ⟨_,mapOne hw g, ?_⟩
    intro T x' f y' hf he' hr hy'
    obtain ⟨h,rfl,eq⟩ := hg T x' f hf he'
    rw [hu T _ hr hy' (mapOne hw h), ← mapOne_comp, eq]
  choose f hf hkey using key
  refine ⟨⟨fun {R} => f R, ?_⟩, hf⟩
  intro ι R S g x
  choose U z p hp he hr using fun i => hc (x i)
  let y := fun i => f (U i) (z i)
  obtain ⟨T,k,q,hq,hk,hkr⟩ := factor_regular (g.preOne p)
  have reg : IsRegular (s (X.map k z)) := by
    rw [Line.mem_sects_grid.mp hs]
    exact (Units.isUnit _).isRegular.mul (hkr _ hr)
  have hz : X.mapOne q (X.map k z) = X.map g x := by
    rw [← map_post, hk, map_preOne, funext he]
  have hy : Z (X.map k z, Y.map k y) :=
    Z.map_mem k (x := fun i => (z i,y i)) (fun i => hf _ _)
  rw [← hkey S _ T _ _ _ hq hz reg hy, ← map_post, hk, map_preOne]
  refine congrArg (Y.map g) (funext fun i => ?_)
  exact hkey _ _ _ _ _ _ (hp i) (he i) (hr i) (hf _ _)

end Conjectures.Bsd.SeedEcTower.AG.Space

end

end

end


/- Adapted from EC/AG/Divide.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A : Type} [CommRing A] {X : Space A} {L M : Line X} {s t : X.Fn}

variable {m : Type} [Fintype m] [DecidableEq m]
  {V : Bundle X m} {b : Matrix m Unit X.Fn}

private def total (V : Bundle X m) : Space A where
  pts R := X R × Matrix m Unit R
  map g x :=
    let z := fun i => (x i).1
    (X.map g z, V.act ⟨g,z⟩ * g.mat (fun i => (x i).2))
  map_proj R i x := Prod.ext (map_proj ..) (by
    dsimp
    have := V.proj R i (fun i => (x i).1)
    rw [this, Matrix.one_mul]
    rfl)
  map_thenMap f g x := Prod.ext (map_thenMap ..) (by
    dsimp
    rw [V.comp, Matrix.mul_assoc, g.mat_mul]
    rfl)

private def divRel (hs : s ∈ L.sects) (hb : b ∈ (V.twist L).sects) :
    (X.prod (total V)).Subspace where
  mem p := p.1 = p.2.1 ∧ s p.1 • p.2.2 = b.map (Fn.eval p.1)
  map_mem := by
    intro ι R S g p h
    let x := fun i => (p i).1
    let y := fun i => (p i).2.2
    have e : x = fun i => (p i).2.1 := funext fun i => (h i).1
    refine ⟨congrArg _ e, ?_⟩
    change s (X.map g x) • (V.act ⟨g,_⟩ * g.mat y) = b.map (Fn.eval (X.map g x))
    have hh : b.map (Fn.eval (X.map g x)) =
        (V.twist L).act ⟨g,x⟩ * g.mat (fun i => s (x i) • y i) := by
      have eq : (fun i => s (x i) • y i) = (fun i => b.map (Fn.eval (x i))) :=
        funext fun i => (h i).2
      rw [eq]
      exact Bundle.mem_sects.mp hb ⟨g,x⟩
    rw [hh, ← e, g.mat_smul, Bundle.twist_act, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Line.mem_sects_grid.mp hs]

private theorem exists_at (hs : s ∈ L.sects) (hb : b ∈ V.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0)
    {R} (x : X R) :
    ∃ y : Matrix m Unit R, s x • y = b.map (Fn.eval x) := by
  have h (S : LR A) (f : R →ₐ[A] S) (hf : f (s x) = 0) :
      (b.map (Fn.eval x)).map f = 0 := by
    have e := hz (X.mapOne f x) (by rw [L.map_sect_one hs, hf, mul_zero])
    rw [V.map_sect_one hb] at e
    replace e := congrArg ((↑(V.unit (.one f x)).unit⁻¹ : Matrix m m S) * ·) e
    rwa [← Matrix.mul_assoc, (V.unit _).val_inv_mul, Matrix.one_mul,
      Matrix.mul_zero] at e
  have hd (i j) : s x ∣ b i j x := by
    let I := Ideal.span {s x}
    refine Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ?_)
    apply Spec.coord_injective A _
    refine Fn.ext _ _ fun {S} y => ?_
    rw [Spec.coord_apply, Spec.coord_apply, map_zero]
    let f : R →ₐ[A] S := y.comp (Ideal.Quotient.mkₐ A I)
    have hf : f (s x) = 0 := by
      change y (Ideal.Quotient.mk I (s x)) = _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    exact Matrix.ext_iff.mpr (h S f hf) i j
  choose y hy using hd
  exact ⟨Matrix.of y, Matrix.ext fun i j => (hy i j).symm⟩

section

namespace Space.Cartier

theorem divide_twist [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (hb : b ∈ (V.twist L).sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0) :
    ∃ a ∈ V.sects, s • a = b := by
  have he : ∀ R (x : X R), ∃ y, divRel hs hb (x,y) := by
    intro R x
    obtain ⟨y,e⟩ := exists_at hs hb hz x
    exact ⟨(x,y),rfl,e⟩
  obtain ⟨f,hf⟩ := hc.solve hs (divRel hs hb) he (by
    intro R x y z hr hy hz
    refine Prod.ext (hy.1.symm.trans hz.1) (Matrix.ext fun i j => hr.1 ?_)
    exact Matrix.ext_iff.mpr (hy.2.trans hz.2.symm) i j)
  refine ⟨Mat.fn (fun x => (f x).2), Bundle.mem_sects.mpr ?_, ?_⟩
  · rintro S ⟨g,x⟩
    change (f (X.map g x)).2 = V.act ⟨g,x⟩ * g.mat (fun i => (f (x i)).2)
    rw [f.natural]
    have e : V.act ⟨g,x⟩ = V.act ⟨g,fun i => (f (x i)).1⟩ :=
      congrArg (fun z => V.act ⟨g,z⟩) (funext fun _ => (hf _ _).1)
    rw [e]
    rfl
  · exact Mat.fn_ext fun x => (hf _ x).2

theorem divide_sect [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (hb : b ∈ V.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0) :
    ∃ a ∈ (V.twist (-L)).sects, s • a = b :=
  hc.divide_twist hs (by rw [Bundle.twist_twist, neg_add_cancel, Bundle.twist_zero]; exact hb) hz

theorem cancel_sect (hc : X.Cartier s) (hb : b ∈ V.sects)
    (h : s • b = 0) : b = 0 := by
  apply Mat.fn_ext
  intro R x
  obtain ⟨S,y,f,_,rfl,hr⟩ := hc x
  have hz : b.map (Fn.eval y) = 0 := by
    ext i j
    apply hr.1
    simp only [Matrix.zero_apply, mul_zero]
    exact congrArg (fun u : X.Fn => u y) (Matrix.ext_iff.mpr h i j)
  rw [V.map_sect_one hb, hz, Mat.map_zero, Matrix.mul_zero, Mat.map_zero]

theorem divide_line [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (ht : t ∈ M.sects) (hz : ∀ {R} (x : X R), s x = 0 → t x = 0) :
    ∃ u ∈ (M - L).sects, s * u = t := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects :=
    (M.mem_bundle_sects).mpr ht
  obtain ⟨a,ha,e⟩ := hc.divide_sect hs hb (fun x h => Matrix.ext fun _ _ => hz x h)
  rw [Line.twist_bundle, add_comm, ← sub_eq_add_neg, Line.mem_bundle_sects] at ha
  exact ⟨_,ha,Matrix.ext_iff.mpr e () ()⟩

theorem cancel_line (hc : X.Cartier s) (ht : t ∈ M.sects)
    (h : s * t = 0) : t = 0 := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects :=
    (M.mem_bundle_sects).mpr ht
  exact Matrix.ext_iff.mpr (hc.cancel_sect hb (Matrix.ext fun _ _ => h)) () ()

end Space.Cartier

end

end Conjectures.Bsd.SeedEcTower.AG

end

end


/- Adapted from EC/AG/RelIso.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X : Space A} {Y : Space B} {φ : A →+* B}

namespace Space

def Hom.relComap (f : Y ⟶ X.base φ) : X.Fn →+* Y.Fn :=
  f.comap.toRingHom.comp (X.extend φ)

def Hom.relReg (f : Y ⟶ X.base φ) : X.Reg →+* Y.Reg :=
  f.reg.toRingHom.comp (X.extendReg φ)

@[simp] lemma Hom.relReg_val (f : Y ⟶ X.base φ) (s : X.Reg) :
    (f.relReg s).val = f.relComap s.val := rfl

variable {f : Y ⟶ X.base φ}

lemma sigmaTest_surjective (h : Surjective (sigmaPts f)) : Surjective (sigmaTest f) := by
  rintro ⟨S, @⟨ι, R, g, x⟩⟩
  let P (p : ι → Σ R, X R) := ∀ S' (g' : Grid (fun i => (p i).1) S'),
    ∃ t, sigmaTest f t = ⟨S', g', fun i => (p i).2⟩
  suffices ∀ p, P p from this (fun i => ⟨R i, x i⟩) S g
  intro p
  choose y hy using fun i => h (p i)
  rw [← funext hy]
  intro T u
  induction T, u using Grid.induction_ringHom with
  | step T u =>
    exact ⟨⟨_, Grid.ofRingHom (fun i => (y i).1) u, fun i => (y i).2⟩, rfl⟩

lemma isRelIso_iff : IsRelIso f ↔ Bijective (sigmaPts f) :=
  ⟨fun h => h.pts, fun h => ⟨h, sigmaTest_surjective h.2⟩⟩

namespace IsRelIso

lemma comp {ψ : B →+* C} {Z : Space C} {g : Z ⟶ Y.base ψ}
    (hg : IsRelIso g) (hf : IsRelIso f) :
    IsRelIso (X := X) (φ := ψ.comp φ) (g ≫ f.base ψ) :=
  isRelIso_iff.mpr (hf.pts.comp hg.pts)

lemma iso {X' : Space A} (e : X' ≅ X) :
    IsRelIso (X := X) (φ := .id A) e.hom :=
  isRelIso_iff.mpr (Equiv.sigmaCongrRight fun R =>
    Equiv.ofBijective _ (bijective_hom e R)).bijective

lemma post (hf : IsRelIso f) {X' : Space A} (e : X ≅ X') :
    IsRelIso (f ≫ e.hom.base φ) :=
  hf.comp (iso e)

lemma pre (hf : IsRelIso f) {Y' : Space B} (e : Y' ≅ Y) :
    IsRelIso (e.hom ≫ f) :=
  (iso e).comp hf

lemma relComap_bijective (hf : IsRelIso f) : Bijective f.relComap :=
  ((Equiv.piCurry fun R (_ : X R) => R).symm.trans
    ((Equiv.piCongrLeft' (fun p => (p.1 : LR A)) (Equiv.ofBijective _ hf.pts).symm).trans
    (Equiv.piCurry fun R (_ : Y R) => R))).bijective

lemma induction_pts (hf : IsRelIso f) {motive : ∀ R, X R → Prop}
    (step : ∀ S (y : Y S), motive (S.restrict φ) (f y))
    (R) (x : X R) : motive R x := by
  obtain ⟨⟨S,y⟩, h⟩ := hf.pts.2 ⟨R,x⟩
  exact Eq.mp (congrArg (fun p => motive p.1 p.2) h) (step S y)

lemma induction_test (hf : IsRelIso f) {motive : ∀ R, X.Test R → Prop}
    (step : ∀ S (t : Y.Test S), motive (S.restrict φ) (t.post f).restrict)
    (R) (t : X.Test R) : motive R t := by
  obtain ⟨⟨S,u⟩, h⟩ := hf.tests ⟨R,t⟩
  exact Eq.mp (congrArg (fun p => motive p.1 p.2) h) (step S u)

lemma reg_iff (hf : IsRelIso f) {s : X.Fn} :
    f.relComap s ∈ Y.Reg ↔ s ∈ X.Reg := by
  constructor
  · intro h R t
    induction R, t using hf.induction_test with
    | step S u =>
      exact (u.tgt_post f (X.extend φ s)).trans (h u)
  · intro h
    exact f.comap_reg (extend_reg φ h)

lemma relReg_bijective (hf : IsRelIso f) : Bijective f.relReg :=
  ((Equiv.ofBijective _ hf.relComap_bijective).subtypeEquiv
    fun _ => hf.reg_iff.symm).bijective

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

variable {V : Bundle X m} {W : Bundle X n}

lemma hom_iff (hf : IsRelIso f) {s : Matrix n m X.Fn} :
    s.map f.relComap ∈ ((V.base φ).pull f).hom ((W.base φ).pull f) ↔ s ∈ V.hom W := by
  constructor
  · intro h R t
    induction R, t using hf.induction_test with
    | step S u =>
      have e : s.map (u.post f).restrict.tgt = (s.map f.relComap).map u.tgt :=
        Matrix.ext fun i j => u.tgt_post f (X.extend φ (s i j))
      rw [e]
      exact h u
  · intro h
    exact Bundle.comap_mem f (Bundle.extend_mem φ h)

lemma sects_iff (hf : IsRelIso f) {s : Matrix m Unit X.Fn} :
    s.map f.relComap ∈ ((V.base φ).pull f).sects ↔ s ∈ V.sects :=
  hf.hom_iff (V := Bundle.free X Unit)

lemma line_iff (hf : IsRelIso f) {s : X.Fn} {L : Line X} :
    f.relComap s ∈ ((L.base φ).pull f).sects ↔ s ∈ L.sects :=
  (Line.mem_bundle_sects ((L.base φ).pull f) (s := (Matrix.of fun _ _ => s).map f.relComap)).symm.trans
    ((hf.sects_iff (s := Matrix.of fun _ _ => s) (V := L.bundle)).trans
    (Line.mem_bundle_sects _))

lemma hom_bijective (hf : IsRelIso f) (V : Bundle X m) (W : Bundle X n) :
    Bijective (fun s => (V.base φ).homPull (W.base φ) f (V.homBase W φ s)) := by
  let e : Matrix n m X.Fn ≃ Matrix n m Y.Fn :=
    Equiv.piCongrRight (fun _ => Equiv.piCongrRight
      (fun _ => Equiv.ofBijective _ hf.relComap_bijective))
  exact (e.subtypeEquiv fun _ => hf.hom_iff.symm).bijective

lemma Γ_bijective (hf : IsRelIso f) (V : Bundle X m) :
    Bijective (fun s => (V.base φ).Γpull f (V.Γbase φ s)) :=
  hf.hom_bijective (Bundle.free X Unit) V

private def subEquiv (U : X.Subspace) :
    (Σ R, U.space R) ≃ {p : Σ R, X R // U p.2} where
  toFun p := ⟨⟨p.1,p.2.1⟩,p.2.2⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma pullHom (hf : IsRelIso f) (U : X.Subspace) :
    IsRelIso (X := U.space) (φ := φ) ((U.base φ).pullHom f) := by
  let d := Equiv.ofBijective _ hf.pts
  exact isRelIso_iff.mpr ((subEquiv ((U.base φ).pull f)).trans
    ((d.subtypeEquiv fun _ => Iff.rfl).trans (subEquiv U).symm)).bijective

private def prodEquiv (X T : Space A) :
    (Σ R, X.prod T R) ≃ Σ p : Σ R, X R, T p.1 where
  toFun p := ⟨⟨p.1,p.2.1⟩,p.2.2⟩
  invFun p := ⟨p.1.1,p.1.2,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma prod (hf : IsRelIso f) (T : Space A) :
    IsRelIso (X := X.prod T) (φ := φ) (f.prod (𝟙 (T.base φ))) := by
  let d := Equiv.ofBijective _ hf.pts
  exact isRelIso_iff.mpr ((prodEquiv Y (T.base φ)).trans
    ((Equiv.sigmaCongrLeft (β := fun (p : Σ R, X R) => T p.1) d).trans (prodEquiv X T).symm)).bijective

lemma pair {p : pt B ⟶ X.base φ} (hp : IsRelIso p) (T : Space A) :
    IsRelIso (X := X.prod T) (φ := φ) ((toPt (T.base φ) ≫ p).pair (𝟙 _)) := by
  let e : T.base φ ≅ (pt B).prod (T.base φ) := {
    hom := (toPt _).pair (𝟙 _)
    inv := snd _ _
    hom_inv_id := rfl
    inv_hom_id := rfl
  }
  exact (hp.prod T).pre e

end IsRelIso

private structure Bare where
  carrier : Type
  [ring : CommRing carrier]
  [loc : IsLocalRing carrier]

local instance bareRing (B : Bare) : CommRing B.carrier := B.ring
local instance bareLoc (B : Bare) : IsLocalRing B.carrier := B.loc
private def bare (R : LR A) : Bare := ⟨R⟩

private def bareEquiv (A : Type) (D : Type*) [CommRing A] [CommRing D] [Algebra A D] :
    (Σ R : LR A, D →ₐ[A] R) ≃ Σ R : Bare, D →+* R.carrier where
  toFun p := ⟨bare p.1, p.2.toRingHom⟩
  invFun p := ⟨(LR.self p.1.carrier).restrict (p.2.comp (algebraMap A D)),
    p.2, fun _ => rfl⟩
  right_inv _ := rfl
  left_inv := by
    rintro ⟨R,g⟩
    induction R using LR.induction_self with
    | step R ψ =>
      suffices ∀ (u : D →+* R) (h : ∀ a, u (algebraMap A D a) = ψ a),
          (⟨(LR.self R).restrict (u.comp (algebraMap A D)), u, fun _ => rfl⟩ :
            Σ R : LR A, D →ₐ[A] R) =
          ⟨(LR.self R).restrict ψ, u, h⟩ from this g.toRingHom g.commutes
      intro u h
      have e : ψ = u.comp (algebraMap A D) := RingHom.ext fun a => (h a).symm
      subst ψ
      rfl

private def bareEval (X : Space A) : (Σ R, X R) → Σ R : Bare, X.Reg →+* R.carrier :=
  fun p => ⟨bare p.1, (evalReg p.2).toRingHom⟩

private lemma sigmaBij {I : Type*} {P Q : I → Type*} (g : ∀ i, P i → Q i) :
    Bijective (fun p : Σ i, P i => (⟨p.1,g p.1 p.2⟩ : Σ i, Q i)) ↔ ∀ i, Bijective (g i) := by
  constructor
  · intro h i
    constructor
    · intro x y e
      have r := h.1 (a₁ := ⟨i,x⟩) (a₂ := ⟨i,y⟩) (congrArg (Sigma.mk i) e)
      cases r
      rfl
    · intro y
      obtain ⟨⟨j,x⟩,e⟩ := h.2 ⟨i,y⟩
      cases e
      exact ⟨_, rfl⟩
  · intro h
    exact (Equiv.sigmaCongrRight (fun i => Equiv.ofBijective _ (h i))).bijective

private lemma isAffine_bare :
    X.IsAffine ↔ Small.{0} X.Reg ∧ Bijective (bareEval X) := by
  rw [isAffine_iff, ← sigmaBij]
  exact and_congr Iff.rfl ((bareEquiv A X.Reg).bijective.of_comp_iff' _).symm

private def precomp {D E : Type*} [CommRing D] [CommRing E] (e : D ≃+* E) (R : Bare) :
    (E →+* R.carrier) ≃ (D →+* R.carrier) where
  toFun h := h.comp e.toRingHom
  invFun h := h.comp e.symm.toRingHom
  left_inv h := RingHom.ext fun x => congrArg h (e.apply_symm_apply x)
  right_inv h := RingHom.ext fun x => congrArg h (e.symm_apply_apply x)

lemma IsRelIso.isAffine_iff (hf : IsRelIso f) : X.IsAffine ↔ Y.IsAffine := by
  rw [isAffine_bare, isAffine_bare]
  let d := RingEquiv.ofBijective _ hf.relReg_bijective
  apply and_congr (small_congr d.toEquiv)
  exact (hf.pts.of_comp_iff (bareEval X)).symm.trans
    ((Equiv.sigmaCongrRight (precomp d)).bijective.of_comp_iff' (bareEval Y))

lemma isRelIso_of_reg (hx : X.IsAffine) (hy : Y.IsAffine) (hf : Bijective f.relReg) :
    IsRelIso f := by
  let d := RingEquiv.ofBijective _ hf
  exact isRelIso_iff.mpr (((isAffine_bare.mp hx).2.of_comp_iff' (sigmaPts f)).mp
    ((Equiv.sigmaCongrRight (precomp d)).bijective.comp (isAffine_bare.mp hy).2))

lemma IsRelIso.taut (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    IsRelIso (Spec.taut A B) := by
  apply isRelIso_of_reg (.spec A B) (.pt B)
  exact ((Spec.reg_bijective A B).of_comp_iff _).mp (pt_reg_bijective B)

lemma IsRelIso.specPair (B : Type) [CommRing B] [Algebra A B] (X : Space A) :
    IsRelIso (Spec.pair B X) :=
  (IsRelIso.taut A B).pair X

lemma IsAffine.exists_relIso (hx : X.IsAffine) :
    ∃ (B : Type) (_ : CommRing B) (φ : A →+* B) (p : Space.pt B ⟶ X.base φ), IsRelIso p := by
  obtain ⟨B,_,_,⟨e⟩⟩ := hx
  exact ⟨_, _, _, _, (IsRelIso.taut A B).post e.symm⟩

end Space

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
