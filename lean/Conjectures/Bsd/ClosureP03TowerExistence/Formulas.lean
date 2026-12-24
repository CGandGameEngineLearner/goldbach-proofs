import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Curves

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Ell/Formula.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve.Kum

variable {R S : Type} [CommRing R] [CommRing S]

section

variable (a b : R) (P Q : Kum R)

end

variable (a b : R) (P Q : Kum R)

variable (s t : R)

end Conjectures.Bsd.SeedEcTower.Curve.Kum

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {R S : Type} [CommRing R] [CommRing S]

variable (E : Curve) (K L : Kum R)

variable {E}

namespace Proj

variable (P Q : E.Proj R)

theorem col_neg_pair (i j) :
    (P.col (-Q) i).pair j = (P.col Q j).pair i := by
  cases i <;> cases j <;> simp [col, colK, Kum.col, kum_neg, Kum.g, Kum.h, Kum.r]
  rw [sub_eq_add_neg]

variable {P Q} {T : E.Proj R}

end Proj

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/FormulaField.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve} {F : Type} [Field F]

section Chord

open WeierstrassCurve

end Chord

namespace Kum

variable {R : Type} [CommRing R]

end Kum

namespace Kum

end Kum

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Ell/Group.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve}
  {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {F : Type} [Field F]

namespace Proj

variable [E.Smooth R]

end Proj

namespace Proj

variable [E.Smooth R]

variable [E.Smooth S]

@[simp] theorem mapAddHom_apply (f : R →+* S) (P : E.Proj R) :
    mapAddHom f P = P.map f := rfl

end Proj

@[simp] theorem project_apply [E.Smooth F] (P : E.Point F) :
    E.project F P = P.toProj := rfl

@[simp] theorem project_symm_toProj [E.Smooth F] (P : E.Point F) :
    (E.project F).symm P.toProj = P :=
  (E.project F).symm_apply_apply P

@[simp] theorem toProj_project_symm [E.Smooth F] (P : E.Proj F) :
    ((E.project F).symm P).toProj = P :=
  (E.project F).apply_symm_apply P

namespace Point

variable [E.Smooth F]

theorem toProj_injective : Function.Injective (Point.toProj : E.Point F → _) :=
  toProj_bijective.injective

@[simp] theorem toProj_inj (P Q : E.Point F) :
    P.toProj = Q.toProj ↔ P = Q :=
  toProj_injective.eq_iff

@[simp] theorem toProj_eq_zero (P : E.Point F) : P.toProj = 0 ↔ P = 0 :=
  toProj_inj P 0

@[simp] theorem toProj_sub (P Q : E.Point F) :
    (P-Q).toProj = P.toProj - Q.toProj :=
  map_sub (E.project F) P Q

@[simp] theorem toProj_nsmul (n : ℕ) (P : E.Point F) :
    (n • P).toProj = n • P.toProj :=
  map_nsmul (E.project F) n P

@[simp] theorem toProj_zsmul (n : ℤ) (P : E.Point F) :
    (n • P).toProj = n • P.toProj :=
  map_zsmul (E.project F) n P

end Point

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/GroupSpace.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

namespace Proj

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

end Proj

theorem origin_eq_zero [E.Smooth A] : E.origin A = 0 := rfl

@[simp] theorem pull_zero_theta [E.Smooth A] (Y : Space A) :
    (E.theta A).pull (0 : Y ⟶ E.X A) = 0 := by
  change ((E.theta A).pull (E.origin A)).pull (Y.toPt) = 0
  rw [theta_origin]
  rfl

variable {F L : Type} [Field F] [Field L] [E.Smooth F]

theorem points_eq (P : E.Point F) :
    E.points F P = ofValue P.toProj := rfl

theorem points_apply (P : E.Point F) {R : LR F} (o : pt F R) :
    E.points F P o = P.toProj.map (algebraMap F R) := rfl

@[simp] theorem value_points (P : E.Point F) :
    value (E.points F P) = P.toProj :=
  value_ofValue (X := E.X F) P.toProj

@[simp] theorem toProj_points_symm (p : pt F ⟶ E.X F) :
    ((E.points F).symm p).toProj = value p :=
  toProj_project_symm (value p)

theorem points_affine_apply (x y : F) (h : E.On x y) {R : LR F} (o : pt F R) :
    E.points F (E.affine x y h) o =
      Proj.affine (algebraMap F R x) (algebraMap F R y)
        (Proj.on_map (algebraMap F R) x y h) :=
  Proj.map_affine _ x y h

theorem base_points [E.Smooth L] (φ : F →+* L) (P : E.Point F) :
    (E.points F P).base φ = E.points L (E.map φ P) := by
  apply Space.Hom.ext
  intro R o
  change P.toProj.map ((algebraMap L R).comp φ) = (E.map φ P).toProj.map (algebraMap L R)
  rw [Point.toProj_map, Proj.map_map]

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/ChartDense.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

open scoped nonZeroDivisors

variable {E : Curve} {A : Type} [CommRing A] {R : LR A}

theorem reg_lift (P : E.X A R) :
    ∃ (S : LR A) (i : R →ₐ[A] S) (g : S →ₐ[A] R) (Q : E.X A S),
      IsLocalHom g ∧ g.comp i = .id A R ∧ (E.X A).mapOne g Q = P ∧ Q.z ∈ S⁰ := by
  obtain ⟨B,_,_,i,g,Q,hg,he,hq,hz⟩ := Proj.regular_lift P
  let := (i.comp (algebraMap A R)).toAlgebra
  have hei := DFunLike.congr_fun he
  refine ⟨LR.of A B, ⟨i, fun _ => rfl⟩,
    ⟨g, fun a => DFunLike.congr_fun he (algebraMap A R a)⟩, Q,
    ⟨fun b => hg.map_nonunit b⟩, AlgHom.ext hei, hq,hz⟩

private theorem test_regular {z : R} (hz : z ∈ R⁰) (r : R)
    (h : ∀ (S : LR A) (f : R →ₐ[A] S), IsUnit (f z) → f r = 0) : r = 0 := by
  let B := Localization.Away z
  apply IsLocalization.injective B (Submonoid.powers_le.mpr hz)
  apply Spec.coord_injective R B
  refine Fn.ext _ _ fun {T} f => ?_
  rw [Spec.coord_apply, Spec.coord_apply, map_zero, map_zero]
  let S := T.restrict (algebraMap A R)
  have he := f.commutes
  rw [he]
  apply h S (R.up T)
  exact (he z) ▸ (IsLocalization.Away.algebraMap_isUnit z).map f

variable {Z : (E.X A).Subspace}

theorem of_finiteSub (hc : Z.PointClosed) (h : E.finiteSub A ≤ Z)
    (P : E.X A R) : Z P := by
  obtain ⟨S,_,g,Q,_,_,rfl,hz⟩ := reg_lift P
  suffices hq : Z Q from Z.map_mem (.one g) (fun _ => hq)
  apply hc.detect
  intro r hr
  apply test_regular hz
  intro T f hf
  apply hr T f
  apply h
  rw [finiteSub_apply, mapOne_X]
  change IsUnit (f.toRingHom Q.z) at hf
  rw [Q.map_z] at hf
  exact isUnit_of_mul_isUnit_left hf

theorem of_chart (hc : Z.PointClosed)
    (h : ∀ {S} (f : Spec A (E.Coord A) S), Z (E.chart A f)) (P : E.X A R) : Z P := by
  refine of_finiteSub hc ?_ P
  intro S Q hq
  obtain ⟨f,rfl⟩ := chart_surj Q hq
  apply h

theorem eq_of_chart {L : Line (E.X A)} {s t : (E.X A).Fn}
    (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (h : (E.chart A).comap s = (E.chart A).comap t) :
    s = t := by
  apply sub_eq_zero.mp
  apply Fn.ext
  intro R P
  apply of_chart (Line.pointClosed_V (L.sects.sub_mem hs ht))
  intro S f
  change ((E.chart A).comap (s-t)) f = 0
  rw [map_sub,h,sub_self]
  rfl

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Ell/Basis.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A : Type} [CommRing A] {n : ℕ}

namespace Coord

open scoped Polynomial

def coeff (p : ℕ) : E.Coord A →ₗ[A] A :=
  (Polynomial.lcoeff A (xp p)).comp
    ((if yp p = 0 then QuadraticAlgebra.reₗ _ _ else QuadraticAlgebra.imₗ _ _).restrictScalars A)

theorem coeff_even (i : ℕ) (a : E.Coord A) : coeff (2*i) a = a.re.coeff i := by
  simp only [coeff, xp_even, yp_even, ite_true]
  rfl

theorem coeff_odd (i : ℕ) (a : E.Coord A) : coeff (2*i+3) a = a.im.coeff i := by
  simp only [coeff, xp_odd, yp_odd, one_ne_zero, ite_false]
  rfl

theorem coeff_ext {a b : E.Coord A} (h : ∀ p, p ≠ 1 → coeff p a = coeff p b) :
    a = b := by
  apply QuadraticAlgebra.ext <;> apply Polynomial.ext <;> intro i
  · rw [← coeff_even, ← coeff_even, h _ (by omega)]
  · rw [← coeff_odd, ← coeff_odd, h _ (by omega)]

def Bounded (a : E.Coord A) (n : ℕ) : Prop :=
  ∀ p, p ≠ 1 → n < p → coeff p a = 0

theorem exists_bound (a : E.Coord A) (k : ℕ) : ∃ n ≥ k, a.Bounded n := by
  refine ⟨k + 2*a.re.natDegree + 2*a.im.natDegree + 3, by omega, fun p hp => ?_⟩
  refine pole_induction (motive := fun p => _ < p → coeff p a = 0) ?_ ?_ p hp
  · intro i hi
    rw [coeff_even]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro i hi
    rw [coeff_odd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

def monomial (E : Curve) (A : Type) [CommRing A] (p : ℕ) : E.Coord A :=
  E.coordX A ^ xp p * E.coordY A ^ yp p

theorem coeff_monomial {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1) :
    coeff p (monomial E A q) = if p = q then 1 else 0 := by
  have me (i) : monomial E A (2*i) =
      Double.incl _ (Polynomial.X ^ i) := by
    rw [monomial, xp_even, yp_even, pow_zero, mul_one, map_pow]
    rfl
  have mo (i) : monomial E A (2*i+3) =
      Double.incl _ (Polynomial.X ^ i) * Double.gen _ := by
    rw [monomial, xp_odd, yp_odd, pow_one, map_pow]
    rfl
  have hq' (r : ℕ) : (∀ i, coeff r (monomial E A (2*i)) = if r = 2*i then 1 else 0) →
      (∀ i, coeff r (monomial E A (2*i+3)) = if r = 2*i+3 then 1 else 0) →
      coeff r (monomial E A q) = if r = q then 1 else 0 :=
    fun h k => pole_induction (motive := fun n => coeff r (monomial E A n) = if r = n then 1 else 0) h k q hq
  refine pole_induction (motive := fun r => coeff r (monomial E A q) = if r = q then 1 else 0) ?_ ?_ p hp <;> intro i <;>
    apply hq' <;> intro j
  · rw [coeff_even, me, Double.re_incl, Polynomial.coeff_X_pow]
    simp
  · rw [coeff_even, mo, ite_eq_right (by omega)]; simp [-map_pow]
  · rw [coeff_odd, me, ite_eq_right (by omega)]; simp [-map_pow]
  · rw [coeff_odd, mo]
    simp [-map_pow, Polynomial.coeff_X_pow]

theorem expansion {a : E.Coord A} (h : a.Bounded n) :
    a = ∑ p : Pole n, coeff p a • monomial E A p := by
  apply coeff_ext
  intro k hk
  rw [map_sum]
  have hm (p : Pole n) : coeff k (monomial E A p) =
      if k = p.val then 1 else 0 := coeff_monomial hk p.ne_one
  simp_rw [map_smul, hm]
  by_cases he : k ≤ n
  · let i : Pole n := ⟨k,hk,he⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro p _ hn
      rw [ite_eq_right (fun e : k = p.val => hn (Pole.ext e.symm)), smul_zero]
    · simp
  · rw [Finset.sum_eq_zero, h k hk (lt_of_not_ge he)]
    intro p _
    rw [ite_eq_right (fun e : k = p.val => he (e ▸ p.le)), smul_zero]

theorem monomial_eq (E : Curve) (A : Type) [CommRing A] (p : ℕ) :
    monomial E A p = E.coordX A ^ xp p * E.coordY A ^ yp p := by unfold monomial; exact Eq.refl _

end Coord

variable (E A)

def monoSect (p : Pole n) : (n • E.theta A).sects :=
  ⟨E.mono A p, E.mono_mem A p⟩

private def chartRes (n : ℕ) :
    (n • E.theta A).sects →ₗ[A] (Spec A (E.Coord A)).Reg where
  toFun s := ⟨(E.chart A).comap s.val, by
    simpa using (n • E.theta A).comap_mem (E.chart A) s.property⟩
  map_add' s t := Subtype.ext (map_add (E.chart A).comap s.val t.val)
  map_smul' r s := Subtype.ext (map_smul (E.chart A).comap r s.val)

def asPoly (n : ℕ) : (n • E.theta A).sects →ₗ[A] E.Coord A :=
  (Spec.regEquiv A _).symm.toLinearMap.comp (E.chartRes A n)

theorem coord_asPoly (s : (n • E.theta A).sects) :
    Spec.coord A _ (E.asPoly A n s) = (E.chart A).comap s.val :=
  congrArg Subtype.val ((Spec.regEquiv A _).apply_symm_apply (E.chartRes A n s))

theorem asPoly_injective (n : ℕ) : Function.Injective (E.asPoly A n) := by
  intro s t h
  apply Subtype.ext
  apply eq_of_chart s.property t.property
  rw [← coord_asPoly, ← coord_asPoly, h]

theorem asPoly_mono (p : Pole n) :
    E.asPoly A n (E.monoSect A p) = Coord.monomial E A p := by
  apply Spec.coord_injective A
  rw [coord_asPoly]
  apply Fn.ext
  intro R f
  simp [monoSect, mono_apply, Coord.monomial]

theorem expansion_of_bounded (s : (n • E.theta A).sects)
    (hs : (E.asPoly A n s).Bounded n) :
    s = ∑ p : Pole n, Coord.coeff p (E.asPoly A n s) • E.monoSect A p := by
  apply E.asPoly_injective
  simpa only [map_sum, map_smul, asPoly_mono] using Coord.expansion hs

private theorem top_coeff_zero (hn : n ≠ 1) (s : (n • E.theta A).sects)
    (hs : (E.asPoly A n s).Bounded n)
    (hz : ∀ R : LR A, s.val (R := R) 0 = 0) :
    Coord.coeff n (E.asPoly A n s) = 0 := by
  let a : Pole n → A := fun p => Coord.coeff p (E.asPoly A n s)
  change a (Pole.top hn) = 0
  apply Spec.coord_injective A
  apply Fn.ext
  intro R f
  rw [Spec.coord_apply, Spec.coord_apply, map_zero]
  have e : ∀ r, f r = algebraMap A R r := fun r => f.commutes r
  rw [e]
  have he : s.val = ∑ p : Pole n, a p • E.mono A p := by
    calc
      _ = (∑ p : Pole n, a p • E.monoSect A p).val :=
        congrArg Subtype.val (E.expansion_of_bounded A s hs)
      _ = _ := by rw [Submodule.coe_sum]; rfl
  specialize hz R
  rw [he] at hz
  simp only [Fn.sum_apply, Fn.smul_apply, mono_origin] at hz
  rw [Finset.sum_eq_single (Pole.top hn)] at hz
  · simpa [Algebra.smul_def] using hz
  · intro p _ hp
    rw [ite_eq_right (fun e : p.val = n => hp (Pole.ext e)), smul_zero]
  · simp

theorem asPoly_bounded (s : (n • E.theta A).sects) : (E.asPoly A n s).Bounded n := by
  classical
  let a := E.asPoly A n s
  let m := Nat.find (a.exists_bound n)
  obtain ⟨hle,hb⟩ : n ≤ m ∧ a.Bounded m := Nat.find_spec (a.exists_bound n)
  rcases hle.eq_or_lt with e|hlt
  · exact (congrArg a.Bounded e).mpr hb
  let t : (m • E.theta A).sects := ⟨s.val * E.sz A ^ (m-n), by
    have h := Line.mul_mem s.property (Line.pow_mem (E.sz_mem A) (m-n))
    rw [← add_nsmul, Nat.add_sub_of_le hle] at h
    exact h⟩
  have ht : E.asPoly A m t = a := by
    apply Spec.coord_injective A
    rw [coord_asPoly, show Spec.coord A _ a = _ from E.coord_asPoly A s]
    apply Fn.ext; intro R u
    simp [t]
  have hz (R : LR A) : t.val (R := R) 0 = 0 := by
    simp [t, show m-n ≠ 0 by omega]
  have hm (hne : m ≠ 1) : Coord.coeff m a = 0 := by
    rw [← ht]
    exact E.top_coeff_zero A hne t (ht.symm ▸ hb) hz
  exfalso
  apply Nat.find_min (a.exists_bound n) (show m-1 < m by omega)
  refine ⟨by omega, fun p hp h => ?_⟩
  by_cases e : p = m
  · subst p; exact hm hp
  · exact hb p hp (by omega)

private theorem coeff_delta (p q : Pole n) :
    Coord.coeff p (E.asPoly A n (E.monoSect A q)) = if p = q then 1 else 0 := by
  rw [asPoly_mono, Coord.coeff_monomial p.ne_one q.ne_one]
  simp only [show p = q ↔ p.val = q.val from ⟨fun e => congrArg Pole.val e, Pole.ext⟩]

theorem monoSect_linearIndependent (n : ℕ) :
    LinearIndependent A (E.monoSect A (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h p
  have e := congrArg (Coord.coeff p) (congrArg (E.asPoly A n) h)
  simpa [coeff_delta] using e

theorem monoSect_span (n : ℕ) :
    ⊤ ≤ Submodule.span A (Set.range (E.monoSect A (n := n))) := by
  intro s _
  rw [E.expansion_of_bounded A s (E.asPoly_bounded A s)]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

def monoBasis (n : ℕ) : Module.Basis (Pole n) A (n • E.theta A).sects :=
  Module.Basis.mk (E.monoSect_linearIndependent A n) (E.monoSect_span A n)

theorem monoBasis_apply (p : Pole n) :
    E.monoBasis A n p = E.monoSect A p :=
  Module.Basis.mk_apply ..

@[simp] theorem monoBasis_val (p : Pole n) :
    (E.monoBasis A n p).val = E.mono A p := by
  rw [monoBasis_apply]; rfl

theorem mono_expansion {s : (E.X A).Fn} (h : s ∈ (n • E.theta A).sects) :
    ∃ c : Pole n → A, s = ∑ p, c p • E.mono A p := by
  let t : (n • E.theta A).sects := ⟨s,h⟩
  refine ⟨fun p => Coord.coeff p (E.asPoly A n t),
    (congrArg Subtype.val (E.expansion_of_bounded A t (E.asPoly_bounded A t))).trans ?_⟩
  rw [Submodule.coe_sum]
  rfl

theorem mono_linearIndependent (n : ℕ) :
    LinearIndependent A (E.mono A (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  apply Fintype.linearIndependent_iff.mp (E.monoSect_linearIndependent A n)
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact h

theorem reg_scalar {s : (E.X A).Fn} (h : s ∈ (E.X A).Reg) :
    ∃ a : A, s = algebraMap A _ a := by
  have h0 : s ∈ (0 • E.theta A).sects := by simpa using h
  obtain ⟨c,rfl⟩ := E.mono_expansion A h0
  refine ⟨c 0, ?_⟩
  rw [Finset.sum_eq_single 0]
  · rw [mono_zero, pow_zero, Algebra.smul_def, mul_one]
  · intro p _ hp
    exact (hp (Pole.ext (Nat.eq_zero_of_le_zero p.le))).elim
  · simp

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end
