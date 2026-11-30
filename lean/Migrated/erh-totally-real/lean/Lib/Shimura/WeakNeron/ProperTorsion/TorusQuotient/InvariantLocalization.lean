import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient.Characters

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
universe u
namespace New.WeakNeron.ProperTorsion.AffineThickening
noncomputable def rs {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) : Γ(Y, U) →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom

theorem rs_rs {Y : Scheme.{u}} {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Γ(Y, U)) :
    rs h' (rs h a) = rs (h'.trans h) a := by
  simp only [rs, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem basicOpen_rs {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) (a : Γ(Y, U)) :
    Y.basicOpen (rs h a) = V ⊓ Y.basicOpen a :=
  Y.basicOpen_res a (homOfLE h).op

theorem exists_pow_mul_eq_zero {Y : Scheme.{u}} {U V : Y.Opens} (hU : IsAffineOpen U)
    (h : V ≤ U) (g a : Γ(Y, U)) (e : V = Y.basicOpen g) (ha : rs h a = 0) :
    ∃ n : ℕ, g ^ n * a = 0 := by
  subst e
  exact exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen Y hU a g ha

theorem exists_eq_pow_mul {Y : Scheme.{u}} {U V : Y.Opens} (hU : IsAffineOpen U)
    (h : V ≤ U) (g : Γ(Y, U)) (x : Γ(Y, V)) (e : V = Y.basicOpen g) :
    ∃ (n : ℕ) (y : Γ(Y, U)), rs h y = rs h g ^ n * x := by
  subst e
  exact exists_eq_pow_mul_of_isAffineOpen Y U hU g x

end New.WeakNeron.ProperTorsion.AffineThickening
namespace New.WeakNeron.ProperTorsion.TorusQuotientLift
open AffineThickening
variable {S : Scheme.{0}}
def subPresheaf {G B₀ : Scheme.{0}} (R : ∀ V : G.Opens, Subring Γ(G, V))
    (hres : ∀ (V V' : G.Opens) (h : V' ≤ V), ∀ a ∈ R V, rs h a ∈ R V') (W : B₀.Opens → G.Opens) (hW : Monotone W) :
    B₀.Opensᵒᵖ ⥤ CommRingCat.{0} where
  obj U := .of (R (W U.unop))
  map {V U} i := CommRingCat.ofHom ((rs (hW i.unop.le)).restrict _ _ (hres _ _ _))
  map_id U := by
    ext x
    exact congr($(G.presheaf.map_id (op (W U.unop))).hom x.1)
  map_comp i j := by
    ext x
    exact (rs_rs _ _ _).symm

section Weights
variable {S S' : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G']

def wtSub (i : splitTorus S X ⟶ G) (V : G.left.Opens) (χ : X) : AddSubgroup Γ(G.left, V) where
  carrier := {a | Wt i V a χ}
  add_mem' := Wt.add
  zero_mem' := isWt_zero χ
  neg_mem' := fun {a} ha Z t g h₁ h₂ => by rw [map_neg, map_neg, ha Z t g h₁ h₂, mul_neg]

def wtZero (i : splitTorus S X ⟶ G) (V : G.left.Opens) : Subring Γ(G.left, V) :=
  { wtSub i V 0 with
    one_mem' := isWt_one
    mul_mem' := fun ha hb => _root_.add_zero (0 : X) ▸ Wt.mul ha hb }

def Graded (i : splitTorus S X ⟶ G) (V : G.left.Opens) : Prop :=
  (∀ u : Γ(G.left, V), ∃ a : X →₀ Γ(G.left, V), (∀ χ, Wt i V (a χ) χ) ∧ u = a.sum fun _ x => x) ∧
    ∀ a : X →₀ Γ(G.left, V), (∀ χ, Wt i V (a χ) χ) → (a.sum fun _ x => x) = 0 → a = 0

variable {i : splitTorus S X ⟶ G} {i' : splitTorus S' X ⟶ G'} {V : G.left.Opens} {V' : G'.left.Opens}

theorem Graded.map_eq (h : Graded i' V') (p : Γ(G.left, V) →+* Γ(G'.left, V'))
    (hp : ∀ χ x, Wt i V x χ → Wt i' V' (p x) χ) {a : X →₀ Γ(G.left, V)} (ha : ∀ χ, Wt i V (a χ) χ) {χ : X}
    (hy : Wt i' V' (p (a.sum fun _ x => x)) χ) : p (a χ) = p (a.sum fun _ x => x) := by
  classical
  have := h.2 (a.mapRange p (map_zero p) - Finsupp.single χ (p (a.sum fun _ x => x))) (fun ψ => by
    refine (wtSub i' V' ψ).sub_mem (hp _ _ (ha ψ)) ?_
    rw [Finsupp.single_apply]
    split_ifs with e
    · exact e ▸ hy
    · exact zero_mem _) (by
      rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_mapRange_index (fun _ => rfl), map_finsuppSum, sub_self])
  simpa [sub_eq_zero] using DFunLike.congr_fun this χ

theorem Graded.exists_lift (h₀ : Graded i V) (h : Graded i' V') (p : Γ(G.left, V) →+* Γ(G'.left, V'))
    (hp : ∀ χ x, Wt i V x χ → Wt i' V' (p x) χ) (u : Γ(G.left, V)) {χ : X} (hy : Wt i' V' (p u) χ) :
    ∃ x, Wt i V x χ ∧ p x = p u := by
  obtain ⟨a, ha, rfl⟩ := h₀.1 u
  exact ⟨a χ, ha χ, h.map_eq p hp ha hy⟩

theorem Graded.mem_map (h : Graded i V) {A : Type} [CommRing A] (J : Ideal A) (α : A →+* wtZero i V)
    (x : wtZero i V) (hx : x.1 ∈ J.map ((wtZero i V).subtype.comp α)) : x ∈ J.map α := by
  classical
  have key : ∀ y ∈ J.map ((wtZero i V).subtype.comp α), ∀ c, ∃ a : X →₀ Γ(G.left, V), (∀ χ, Wt i V (a χ) χ) ∧
      c * y = (a.sum fun _ x => x) ∧ ∃ z ∈ J.map α, z.1 = a 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr, rfl⟩ := hy
      intro c
      obtain ⟨a, ha, rfl⟩ := h.1 c
      refine ⟨a.mapRange (· * (α r).1) (zero_mul _), fun χ => ?_, ?_, ⟨a 0, ha 0⟩ * α r,
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem α hr), rfl⟩
      · simpa using Wt.mul (ha χ) (α r).2
      · rw [Finsupp.sum_mapRange_index (fun _ => rfl), Finsupp.sum_mul]
        rfl
    | zero => exact fun c => ⟨0, isWt_zero, by simp, 0, zero_mem _, rfl⟩
    | add y y' _ _ H H' =>
      intro c
      obtain ⟨a, ha, e, z, hz, f⟩ := H c
      obtain ⟨a', ha', e', z', hz', f'⟩ := H' c
      refine ⟨a + a', fun χ => (ha χ).add (ha' χ), ?_, z + z', add_mem hz hz', congrArg₂ (· + ·) f f'⟩
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), mul_add, e, e']
    | smul d y _ H =>
      intro c
      rw [smul_eq_mul, ← _root_.mul_assoc]
      exact H _
  obtain ⟨a, ha, e, z, hz, f⟩ := key _ hx 1
  rw [_root_.one_mul] at e
  have := h.map_eq (RingHom.id _) (fun _ _ h => h) ha (χ := 0) (by rw [← e]; exact x.2)
  rwa [show x = z from Subtype.ext (e.trans (this.symm.trans f.symm))]

theorem Graded.isLocalization (hV : IsAffineOpen V) (h : Graded i V) (a : wtZero i V) (W : G.left.Opens) (hle : W ≤ V)
    (e : W = G.left.basicOpen a.1) (h' : Graded i W) :
    letI := ((rs hle).restrict (wtZero i V) (wtZero i W) fun _ hx => Wt.res hx hle).toAlgebra
    IsLocalization.Away a (wtZero i W) := by
  let := ((rs hle).restrict (wtZero i V) (wtZero i W) fun _ hx => Wt.res hx hle).toAlgebra
  refine IsLocalization.Away.mk a ?_ (fun z => ?_) fun x y hxy => ?_
  · have hu : IsUnit (rs hle a.1) := by
      subst e
      exact RingedSpace.isUnit_res_basicOpen G.left.toRingedSpace a.1
    obtain ⟨u, hu⟩ := hu
    have h1 : Wt i W u.val 0 := hu ▸ Wt.res a.2 hle
    have h2 : Wt i W (u⁻¹).val 0 := by simpa using h1.inv
    exact IsUnit.of_mul_eq_one (⟨_, h2⟩ : wtZero i W) (Subtype.ext (by
      change rs hle a.1 * (u⁻¹).val = 1
      rw [← hu, Units.mul_inv]))
  · obtain ⟨n, y, hy⟩ := exists_eq_pow_mul hV hle a.1 z.1 e
    obtain ⟨x, hx, hx'⟩ := h.exists_lift h' (rs hle) (fun _ _ hx => hx.res hle) y (χ := 0)
      (hy ▸ mul_mem (pow_mem (show rs hle a.1 ∈ wtZero i W from Wt.res a.2 hle) n) z.2)
    refine ⟨n, ⟨x, hx⟩, Subtype.ext ?_⟩
    change z.1 * rs hle a.1 ^ n = rs hle x
    rw [hx', hy, mul_comm]
  · obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero hV hle a.1 (x.1 - y.1) e (by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy)
    rw [mul_sub, sub_eq_zero] at hn
    exact ⟨n, Subtype.ext hn⟩

theorem isWt_appLE_of_invariant {Y : Scheme.{0}} (r : G.left ⟶ Y)
    (hr : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G), ((t ≫ i) * g).left ≫ r = g.left ≫ r)
    (U : Y.Opens) (h : V ≤ r ⁻¹ᵁ U) (c : Γ(Y, U)) : Wt i V ((r.appLE U V h).hom c) 0 := fun Z t g h₁ h₂ => by
  rw [← chV_val, chV_zero, Units.val_one, _root_.one_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  simp only [hr Z t g]

end Weights
end New.WeakNeron.ProperTorsion.TorusQuotientLift
