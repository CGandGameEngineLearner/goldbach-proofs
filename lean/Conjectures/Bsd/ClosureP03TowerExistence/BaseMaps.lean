import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Sheaves
import Conjectures.Bsd.ClosureP03TowerExistence.Complexes

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Ell/Proj.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

section Raw

variable {R S T : Type}

variable {ι : Type} {A : ι → Type}

variable [CommRing R] [CommRing S]

namespace Raw

variable {E : Curve}

variable [∀ i, CommRing (A i)]

end Raw

end Raw

variable {E : Curve} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Proj

variable [IsLocalRing R]

instance : Zero (E.Proj R) :=
  ⟨⟨⟨1,1,0⟩, by simp, Or.inr ⟨not_isUnit_zero, isUnit_one, rfl⟩⟩⟩

end Proj

namespace Raw

open IsLocalRing

variable [IsLocalRing R] {p : Raw R}

end Raw

namespace Proj

variable [IsLocalRing S]

theorem map_x (f : R →+* S) (P : E.Proj R) :
    f P.x = (P.map f).x * (P.factor f : S)^2 :=
  congrArg Raw.x (P.map_spec f)

theorem map_y (f : R →+* S) (P : E.Proj R) :
    f P.y = (P.map f).y * (P.factor f : S)^3 :=
  congrArg Raw.y (P.map_spec f)

theorem map_z (f : R →+* S) (P : E.Proj R) :
    f P.z = (P.map f).z * (P.factor f : S) :=
  congrArg Raw.z (P.map_spec f)

@[simp] theorem map_id (P : E.Proj S) : P.map (RingHom.id S) = P :=
  (P.map_eq' _ rfl).1

@[simp] theorem factor_id (P : E.Proj S) : P.factor (RingHom.id S) = 1 :=
  Units.ext (P.map_eq' _ rfl).2

@[simp] theorem factor_zero [IsLocalRing R] (f : R →+* S) :
    factor f (0 : E.Proj R) = 1 :=
  Units.ext (map_eq' _ _ (by apply Raw.ext <;> simp : (0 : E.Proj R).toRaw.map f = (0 : E.Proj S).toRaw)).2

omit [IsLocalRing S] in

theorem on_map (f : R →+* S) (x y : R) (h : E.On x y) :
    E.On (f x) (f y) := by
  unfold On at h ⊢
  simpa using congrArg f h

omit [IsLocalRing S] in

private theorem raw_map_affine (f : R →+* S) (x y : R) (h : E.On x y) :
    (affine x y h).toRaw.map f = (affine (f x) (f y) (on_map f x y h)).toRaw := by
  apply Raw.ext <;> simp

@[simp] theorem map_affine (f : R →+* S) (x y : R) (h : E.On x y) :
    (affine x y h).map f = affine (f x) (f y) (on_map f x y h) :=
  (map_eq' _ _ (raw_map_affine f x y h)).1

@[simp] theorem factor_affine (f : R →+* S) (x y : R) (h : E.On x y) :
    (affine x y h).factor f = 1 :=
  Units.ext (map_eq' _ _ (raw_map_affine f x y h)).2

variable {F : Type} [Field F]

end Proj

variable {F L : Type} [Field F] [Field L]

@[simp] theorem Point.toProj_map (f : F →+* L) (P : E.Point F) :
    (E.map f P).toProj = P.toProj.map f := by
  cases P with
  | zero => exact (Proj.map_zero _).symm
  | some x y h => exact (Proj.map_affine f x y ((E.equation_iff x y).mp h.1)).symm

namespace Proj

instance : Neg (E.Proj R) := ⟨neg⟩

end Proj

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Jet/Place.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Place

open IsLocalRing

variable {A K k : Type*} [CommRing A] [Field K] [Field k]

private theorem exists_minimal (f : A →+* K) (V₀ : ValuationSubring K)
    (h₀ : ∀ a, f a ∈ V₀) :
    ∃ V : ValuationSubring K, V ≤ V₀ ∧ Minimal (fun V => ∀ a, f a ∈ V) V := by
  refine zorn_le_nonempty₀ (α := (ValuationSubring K)ᵒᵈ)
    {V | ∀ a, f a ∈ OrderDual.ofDual V} ?_ V₀ h₀
  intro c hc hch _ _
  change Set (ValuationSubring K) at c
  let S := ⨅ V : c, V.val.toSubring
  have h : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S := by
    intro x
    simp only [S, Subring.mem_iInf, ValuationSubring.mem_toSubring]
    by_contra! h
    obtain ⟨⟨V,hV⟩, W,hW⟩ := h
    rcases hch.total V.property W.property with h | h
    · exact hV (h ((W.val.mem_or_inv_mem x).resolve_right hW))
    · exact hW (h ((V.val.mem_or_inv_mem x).resolve_left hV))
  refine ⟨ValuationSubring.ofSubring S h, ?_, ?_⟩
  · intro a
    exact Subring.mem_iInf.mpr fun V => hc V.property a
  · intro V hV
    exact iInf_le (fun W : c => W.val.toSubring) (⟨V,hV⟩ : c)

private theorem integral_of_all [Algebra A K]
    (h : ∀ W : ValuationSubring K, (∀ a, algebraMap A K a ∈ W) → ∀ x, x ∈ W) :
    Algebra.IsIntegral A K := by
  let S := (algebraMap A K).range
  have : Algebra.IsIntegral S K := by
    constructor
    intro x
    change x ∈ (integralClosure S K).toSubring
    rw [← Subring.closure_eq S, ← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro W
    exact h _ (fun a => W.property ⟨a,rfl⟩) x
  let : Algebra A S := (algebraMap A K).rangeRestrict.toAlgebra
  have : IsScalarTower A S K := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsIntegral A S := by
    constructor
    intro x
    have : Function.Surjective (algebraMap A S) := (algebraMap A K).rangeRestrict_surjective
    obtain ⟨a,rfl⟩ := this x
    exact isIntegral_algebraMap
  exact Algebra.IsIntegral.trans S

private theorem residue_all (V : ValuationSubring K) (f : A →+* V)
    (hm : ∀ U : ValuationSubring K, U ≤ V → (∀ a, ↑(f a) ∈ U) → V ≤ U)
    (W : ValuationSubring (ResidueField V)) (hw : ∀ a, residue V (f a) ∈ W)
    (x : ResidueField V) : x ∈ W := by
  let S := (W.toSubring.comap (residue V)).map V.subtype
  have h : ∀ y : K, y ∈ S ∨ y⁻¹ ∈ S := by
    intro y
    by_cases hy : y ∈ V
    · let u : V := ⟨y,hy⟩
      by_cases hr : residue V u ∈ W
      · exact .inl ⟨u,hr,rfl⟩
      right
      have hu : IsUnit u := (residue_ne_zero_iff_isUnit _).mp
        (fun h => hr (h ▸ W.zero_mem))
      let v : V := ↑(hu.unit⁻¹)
      have huv : u * v = 1 := hu.mul_val_inv
      refine ⟨v,?_,?_⟩
      · change residue V v ∈ W
        rw [show residue V v = (residue V u)⁻¹ from
          (inv_eq_of_mul_eq_one_right (by rw [← map_mul, huv, map_one])).symm]
        exact (W.mem_or_inv_mem _).resolve_left hr
      · change V.subtype v = (V.subtype u)⁻¹
        exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul, huv, map_one])).symm
    · right
      have hy' : y⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (.inr hy)
      let v : V := ⟨y⁻¹,V.nonunits_subset hy'⟩
      refine ⟨v,?_,rfl⟩
      change residue V v ∈ W
      have hv : residue V v = 0 :=
        (residue_eq_zero_iff v).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hy')
      rw [hv]
      exact W.zero_mem
  let U := ValuationSubring.ofSubring S h
  have huv : U ≤ V := by
    rintro _ ⟨u,_,rfl⟩
    exact u.property
  have hvu : V ≤ U := hm U huv fun a => ⟨f a, hw a, rfl⟩
  obtain ⟨v,rfl⟩ := residue_surjective x
  obtain ⟨u,h,e⟩ := hvu v.property
  rw [← V.subtype_injective e]
  exact h

theorem exists_place [IsLocalRing A] [IsAlgClosed k]
    (f : A →+* K) (g : A →+* k) [IsLocalHom g] :
    ∃ (V : ValuationSubring K) (i : A →+* V) (p : V →+* k),
      (∀ a, ↑(i a) = f a) ∧ (∀ a, p (i a) = g a) := by
  obtain ⟨V₀, h₀, hh₀⟩ := exists_factor_valuationRing f
  obtain ⟨V,hv,hmin⟩ := exists_minimal f V₀ h₀
  let i : A →+* V := f.codRestrict V.toSubring hmin.1
  have : IsLocalHom i := by
    constructor
    intro a h
    exact hh₀.1 a (h.map (V.inclusion V₀ hv))
  let := (ResidueField.map i).toAlgebra
  have : Algebra.IsIntegral (ResidueField A) (ResidueField V) := by
    apply integral_of_all
    intro W hw
    refine residue_all V i (fun U h k => hmin.2 k h) W fun a => ?_
    rw [← ResidueField.map_residue]
    exact hw _
  let := (ResidueField.lift g).toAlgebra
  have : Algebra.IsAlgebraic (ResidueField A) (ResidueField V) :=
    Algebra.IsIntegral.isAlgebraic
  let p : ResidueField V →ₐ[ResidueField A] k := IsAlgClosed.lift
  refine ⟨V, i, p.toRingHom.comp (residue V), fun _ => rfl, fun a => ?_⟩
  change p (residue V (i a)) = g a
  rw [← ResidueField.map_residue]
  exact p.commutes _

end Conjectures.Bsd.SeedEcTower.Place

end


/- Adapted from EC/Jet/Bpf.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Space CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y : Space A} {s t : X.Fn}

theorem Bpf.isCoprime (h : Bpf s t) : IsCoprime s t := by
  have k : ∀ (R : LR A) (x : X R), IsCoprime (s x) (t x) := by
    intro R x
    rcases h x with h | h
    · exact ⟨↑h.unit⁻¹, 0, by rw [zero_mul, add_zero]; exact h.val_inv_mul⟩
    · exact ⟨0, ↑h.unit⁻¹, by rw [zero_mul, zero_add]; exact h.val_inv_mul⟩
  choose f g e using k
  exact ⟨@f,@g, funext fun R => funext (e R)⟩

theorem bpf_iff_isCoprime : Bpf s t ↔ IsCoprime s t := by
  refine ⟨Bpf.isCoprime, ?_⟩
  intro h R x
  obtain ⟨a, b, e⟩ := h.map (Fn.eval x).toRingHom
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one e).imp
    isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right

theorem Bpf.of_dvd (h : Bpf s t) {p q : X.Fn} (hs : p ∣ s) (ht : q ∣ t) : Bpf p q := by
  rw [bpf_iff_isCoprime]
  exact (h.isCoprime.of_isCoprime_of_dvd_left hs).of_isCoprime_of_dvd_right ht

variable {L M : Line X}

open IsLocalRing in

theorem bpf_of_field (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    (h : ∀ (K : Type) [Field K] [Algebra A K] (x : X (LR.of A K)),
      s x = 0 → t x ≠ 0) : Bpf s t := by
  intro R x
  by_contra! h0
  rw [← residue_ne_zero_iff_isUnit, ← residue_ne_zero_iff_isUnit] at h0
  let S := LR.of A (ResidueField R)
  let f : R →ₐ[A] S := Ideal.Quotient.mkₐ A (maximalIdeal R)
  let y : X S := X.mapOne f x
  have e : ∀ (L : Line X) (s : X.Fn), s ∈ L.sects → ¬ residue R (s x) ≠ 0 → s y = 0 := by
    intro L s hs h
    change s (X.map (.one f) _) = 0
    rw [Line.mem_sects_grid.mp hs]
    apply mul_eq_zero_of_right
    exact not_not.mp h
  exact h _ y (e _ _ hs h0.1) (e _ _ ht h0.2)

theorem bpf_iff_no_common_zero (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    Bpf s t ↔ ∀ ⦃R : LR A⦄ (x : X R), s x = 0 → t x ≠ 0 := by
  refine ⟨?_, fun h => bpf_of_field hs ht fun _ _ _ x => h x⟩
  intro h R x es et
  rcases h x with h | h
  · exact h.ne_zero es
  · exact h.ne_zero et

theorem Bpf.cancel (h : Bpf s t) {x y : X.Fn}
    (es : s*x = s*y) (et : t*x = t*y) : x = y := by
  obtain ⟨u,v,e⟩ := h.isCoprime
  rw [← one_mul x, ← one_mul y, ← e, add_mul, add_mul]
  rw [mul_assoc, es, mul_assoc v, et, mul_assoc, mul_assoc]

private theorem coprime_kernel {R : Type*} [CommRing R] {s t a b : R}
    (h : IsCoprime s t) (e : t*a = s*b) :
    ∃ x, a = s*x ∧ b = t*x := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨u*a+v*b, ?_, ?_⟩
  · calc
      a = (u*s+v*t)*a := by rw [h, one_mul]
      _ = s*(u*a+v*b) := by rw [add_mul, mul_assoc v, e, mul_add, mul_left_comm s v,
        mul_left_comm s u, mul_assoc]
  · calc
      b = (u*s+v*t)*b := by rw [h, one_mul]
      _ = t*(u*a+v*b) := by rw [add_mul, mul_assoc u, ← e, mul_add, mul_left_comm t v,
        mul_left_comm t u, mul_assoc]

private theorem bpf_div_one {N : Line X} {x : X.Fn} (hs : s ∈ L.sects)
    (h : s*x ∈ (L+N).sects) {R : LR A} (t : X.Test R) (hu : IsUnit (t.tgt s)) :
    t.tgt x = N.act t * t.src x := by
  apply hu.mul_left_cancel
  rw [← map_mul, h t, Line.add_act, Units.val_mul, map_mul, hs t, mul_mul_mul_comm]

variable {N : Line X}

theorem Bpf.mem_of_mul_mem (h : Bpf s t) (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    {x : X.Fn} (es : s*x ∈ (L+N).sects) (et : t*x ∈ (M+N).sects) : x ∈ N.sects := by
  intro R u
  rcases h (X.map u.grid u.x) with h | h
  · exact bpf_div_one hs es u h
  · exact bpf_div_one ht et u h

theorem Bpf.kernel (h : Bpf s t) (hs : s ∈ L.sects) (ht : t ∈ M.sects) {a b : X.Fn}
    (ha : a ∈ (L+N).sects) (hb : b ∈ (M+N).sects) (e : t*a = s*b) :
    ∃ x ∈ N.sects, a = s*x ∧ b = t*x := by
  obtain ⟨x,rfl,rfl⟩ := coprime_kernel h.isCoprime e
  exact ⟨_, h.mem_of_mul_mem hs ht ha hb,rfl,rfl⟩

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/RR/Euler.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open Module Filter

universe u v w

variable (K : Type*) [DivisionRing K]

variable (U : ℕ → Type u) (V : ℕ → Type v) (W : ℕ → Type w)

variable [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

variable [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

variable [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

def euler : ℝ := ∑ᶠ i : ℕ, (-1 : ℝ) ^ i * (finrank K (U i) : ℝ)

theorem euler_sum (n : ℕ) (hn : ∀ i ≥ n, Subsingleton (U i)) :
    euler K U = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (finrank K (U i) : ℝ) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! he
  have := hn i he
  exact hi (by dsimp only; rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

theorem euler_concentrated (q : ℕ) (h : ∀ i, i ≠ q → Subsingleton (U i)) :
    euler K U = (-1 : ℝ) ^ q * (finrank K (U q) : ℝ) := by
  refine finsum_eq_single _ q ?_
  intro i hi
  have := h i hi
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem abs_euler_concentrated (q : ℕ) (h : ∀ i, i ≠ q → Subsingleton (U i)) :
    |euler K U| = finrank K (U q) := by
  rw [euler_concentrated _ _ _ h, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

theorem euler_zero (h : ∀ i, Subsingleton (U i)) : euler K U = 0 := by
  rw [euler_sum _ _ 0 (fun i _ => h i)]
  simp

variable {K U V W}

theorem euler_equiv (e : ∀ i, U i ≃ₗ[K] V i) : euler K U = euler K V := by
  unfold euler
  congr 1
  funext i
  rw [(e i).finrank_eq]

variable [∀ i, FiniteDimensional K (U i)]

variable [∀ i, FiniteDimensional K (V i)]

variable [∀ i, FiniteDimensional K (W i)]

theorem euler_add
    (hu : ∀ᶠ i in atTop, Subsingleton (U i))
    (hv : ∀ᶠ i in atTop, Subsingleton (V i))
    (hw : ∀ᶠ i in atTop, Subsingleton (W i))
    (f : ∀ i, U i →ₗ[K] V i) (g : ∀ i, V i →ₗ[K] W i) (h : ∀ i, W i →ₗ[K] U (i+1))
    (h0 : Function.Injective (f 0))
    (hfg : ∀ i, Function.Exact (f i) (g i))
    (hgh : ∀ i, Function.Exact (g i) (h i))
    (hhf : ∀ i, Function.Exact (h i) (f (i+1))) :
    euler K V = euler K U + euler K W := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hu.and (hv.and hw))
  let r (i : ℕ) := (-1 : ℝ) ^ i * (finrank K (LinearMap.ker (f i)) : ℝ)
  have rn : r n = 0 := by
    have := (hn n le_rfl).1
    dsimp only [r]
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  have r0 : r 0 = 0 := by
    dsimp only [r]
    rw [LinearMap.ker_eq_bot.mpr h0]
    simp
  rw [euler_sum K V n (fun i hi => (hn i hi).2.1),
    euler_sum K U n (fun i hi => (hn i hi).1),
    euler_sum K W n (fun i hi => (hn i hi).2.2),
    ← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have ht : (∑ i ∈ Finset.range n, (r (i+1) - r i)) = 0 := by
    rw [Finset.sum_range_sub, rn, r0, sub_self]
  refine (Finset.sum_congr rfl ?_).trans ht
  intro i _
  dsimp only [r]
  rw [← (f i).finrank_range_add_finrank_ker, ← (g i).finrank_range_add_finrank_ker,
    ← (h i).finrank_range_add_finrank_ker, (hfg i).linearMap_ker_eq,
    (hgh i).linearMap_ker_eq, (hhf i).linearMap_ker_eq, pow_succ]
  simp only [Nat.cast_add]
  ring

end Conjectures.Bsd.SeedEcTower.RRAux

end

end


/- Adapted from EC/RR/Split.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory

variable {A : Type} [CommRing A] {ι : Type}

variable (X : ι → Space A) (j : ι)

variable {R : LR A}

abbrev piRest : Space A := pi (fun i : {i // i ≠ j} => X i.val)

def piDrop : pi X ⟶ piRest X j := Hom.pi fun i => proj X i.val

@[simp] lemma piDrop_apply (x : pi X R) (i : {i // i ≠ j}) :
    piDrop X j x i = x i.val := rfl

lemma pi_ext {x y : pi X R} (h : x j = y j)
    (h' : piDrop X j x = piDrop X j y) : x = y := by
  funext i
  by_cases hi : i = j
  · exact hi ▸ h
  · exact congrFun h' ⟨i,hi⟩

variable {Y : Space A}

def piLift (f : Y ⟶ X j) (g : Y ⟶ piRest X j) : Y ⟶ pi X := by
  classical
  exact Hom.pi fun i =>
    if h : i = j then Eq.ndrec (motive := fun i => Y ⟶ X i) f h.symm
    else g ≫ proj (fun k : {i // i ≠ j} => X k.val) ⟨i,h⟩

@[simp] lemma piLift_same (f : Y ⟶ X j) (g : Y ⟶ piRest X j) (y : Y R) :
    piLift X j f g y j = f y := by simp [piLift]

lemma piLift_ne (f : Y ⟶ X j) (g : Y ⟶ piRest X j) (y : Y R)
    {i} (hi : i ≠ j) : piLift X j f g y i = g y ⟨i,hi⟩ := by simp [piLift, hi]

@[simp] lemma piDrop_piLift (f : Y ⟶ X j) (g : Y ⟶ piRest X j) (y : Y R) :
    piDrop X j (piLift X j f g y) = g y :=
  funext fun i => piLift_ne _ _ _ _ _ i.property

def piSplit : pi X ≅ (X j).prod (piRest X j) where
  hom := (proj X j).pair (piDrop X j)
  inv := piLift X j (fst ..) (snd ..)
  hom_inv_id := Hom.ext _ _ fun _ => pi_ext X j (piLift_same ..) (piDrop_piLift ..)
  inv_hom_id := Hom.ext _ _ fun _ => Prod.ext (piLift_same ..) (piDrop_piLift ..)

@[simp] lemma piSplit_apply (x : pi X R) :
    (piSplit X j).hom x = (x j,piDrop X j x) := rfl

@[simp] lemma piSplit_inv_same (x : (X j).prod (piRest X j) R) :
    (piSplit X j).inv x j = x.1 := piLift_same X j (fst ..) (snd ..) x

lemma piSplit_inv_ne (x : (X j).prod (piRest X j) R) {i} (hi : i ≠ j) :
    (piSplit X j).inv x i = x.2 ⟨i,hi⟩ := piLift_ne X j (fst ..) (snd ..) x hi

@[simp] lemma piDrop_piSplit_inv (x : (X j).prod (piRest X j) R) :
    piDrop X j ((piSplit X j).inv x) = x.2 := piDrop_piLift X j (fst ..) (snd ..) x

variable (f : piRest X j ⟶ X j)

def piInsert : piRest X j ⟶ pi X := piLift X j f (𝟙 _)

@[simp] lemma piInsert_same (x : piRest X j R) :
    piInsert X j f x j = f x := piLift_same ..

lemma piInsert_ne (x : piRest X j R) {i} (hi : i ≠ j) :
    piInsert X j f x i = x ⟨i,hi⟩ := piLift_ne X j f (𝟙 _) x hi

@[simp] lemma piDrop_piInsert (x : piRest X j R) :
    piDrop X j (piInsert X j f x) = x := piDrop_piLift ..

lemma injective_piInsert :
    Function.Injective (fun x : piRest X j R => piInsert X j f x) :=
  Function.LeftInverse.injective (piDrop_piInsert X j f)

lemma range_piInsert (x : pi X R) :
    (∃ y, piInsert X j f y = x) ↔ x j = f (piDrop X j x) := by
  constructor
  · rintro ⟨y,rfl⟩; simp
  · intro h; exact ⟨_,pi_ext X j ((piInsert_same ..).trans h.symm) (piDrop_piInsert ..)⟩

variable [Space.Group (X := X j)]

def piDiff : pi X ⟶ X j := proj X j - piDrop X j ≫ f

@[simp] lemma piDiff_apply (x : pi X R) :
    piDiff X j f x = x j - f (piDrop X j x) := rfl

lemma piDiff_zero_iff (x : pi X R) :
    piDiff X j f x = 0 ↔ ∃ y, piInsert X j f y = x := by
  rw [range_piInsert, piDiff_apply, sub_eq_zero]

def piDiffIso : pi X ≅ (X j).prod (piRest X j) where
  hom := (piDiff X j f).pair (piDrop X j)
  inv := piLift X j (fst .. + snd .. ≫ f) (snd ..)
  hom_inv_id := Hom.ext _ _ fun x => by
    apply pi_ext X j
    · refine (piLift_same ..).trans ?_
      exact sub_add_cancel (x j) (f (piDrop X j x))
    · exact piDrop_piLift ..
  inv_hom_id := Hom.ext _ _ fun x => by
    apply Prod.ext
    · change piDiff X j f (piLift X j (fst .. + snd .. ≫ f) (snd ..) x) = x.1
      rw [piDiff_apply, piLift_same, piDrop_piLift]
      exact add_sub_cancel_right x.1 (f x.2)
    · exact piDrop_piLift ..

@[simp] lemma piDiffIso_apply (x : pi X R) :
    (piDiffIso X j f).hom x = (piDiff X j f x,piDrop X j x) := rfl

lemma cartier_piDiff {s : (X j).Fn}
    (h : ((X j).prod (piRest X j)).Cartier ((fst ..).comap s)) :
    (pi X).Cartier ((piDiff X j f).comap s) :=
  h.iso (piDiffIso X j f)

lemma piDiff_cuts {s : (X j).Fn}
    (h : ∀ {S} (y : X j S), s y = 0 ↔ y = 0)
    (x : pi X R) :
    (piDiff X j f).comap s x = 0 ↔ ∃ y, piInsert X j f y = x := by
  rw [Hom.comap_apply, h, piDiff_zero_iff]

end Conjectures.Bsd.SeedEcTower.AG.Space

end

end

end


/- Adapted from EC/Metric/ValProper.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Space

open CategoryTheory Function

variable {A : Type} [CommRing A]

variable {X Y : Space A}

class ValProper (X : Space A) : Prop where
  bijective {K : Type} [Field K] (O : ValuationSubring K)
    [Algebra A O] [Algebra A K] (f : O →ₐ[A] K) (hf : ∀ x, f x = x) :
    Bijective (X.mapOne (R := LR.of A O) (S := LR.of A K) f)

instance : (pt A).ValProper where
  bijective _ _ _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩

instance [X.ValProper] [Y.ValProper] : (X.prod Y).ValProper where
  bijective O _ _ f hf := (ValProper.bijective (X := X) O f hf).prodMap
    (ValProper.bijective (X := Y) O f hf)

instance {ι : Type} {F : ι → Space A} [∀ i, (F i).ValProper] :
    (pi F).ValProper where
  bijective O _ _ f hf := by
    have h i := ValProper.bijective (X := F i) O f hf
    constructor
    · intro _ _ he
      exact funext fun i => (h i).1 (congrFun he i)
    · intro y
      choose x hx using fun i => (h i).2 (y i)
      exact ⟨x, funext hx⟩

instance [X.ValProper] {B : Type} [CommRing B] (φ : A →+* B) :
    (X.base φ).ValProper where
  bijective {K} _ O _ _ f hf := by
    let : Algebra A O := ((LR.of B O).restrict φ).alg
    let : Algebra A K := ((LR.of B K).restrict φ).alg
    let g : O →ₐ[A] K := ⟨f.toRingHom, fun x => f.commutes (φ x)⟩
    exact ValProper.bijective (X := X) O g hf

end Conjectures.Bsd.SeedEcTower.AG.Space

end

end

end


/- Adapted from EC/Jet/Arc.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

open PowerSeries

instance {R : Type} [Ring R] : IsLocalHom (constantCoeff (R := R)) :=
  ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩

private def chartPoly (E : Curve) (z : A) : Polynomial A :=
  Polynomial.X ^ 3 + (- Polynomial.X ^ 2 +
    Polynomial.C (E.a * z ^ 4) * Polynomial.X + Polynomial.C (E.b * z ^ 6))

omit [IsLocalRing A] in

private theorem chart_eval (E : Curve) (z x : A) :
    (chartPoly E z).eval x = x^3 + E.a * x * z^4 + E.b * z^6 - x^2 := by
  simp only [chartPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C]
  ring

omit [IsLocalRing A] in

private theorem chart_deriv (E : Curve) (z x : A) :
    (Polynomial.derivative (chartPoly E z)).eval x = 3*x^2 + E.a * z^4 - 2*x := by
  simp [chartPoly, Polynomial.derivative_pow]
  ring

omit [IsLocalRing A] in

private theorem chart_monic (E : Curve) (z : A) : (chartPoly E z).Monic := by
  apply Polynomial.monic_X_pow_add
  compute_degree!

namespace Proj

open IsLocalRing

theorem residue_x (P : E.Proj A) (h : ¬ IsUnit P.z) : residue A P.x = 1 := by
  have hz : residue A P.z = 0 := by rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  have hz' : (P.map (residue A)).z = 0 := by rw [P.toRaw_map_of_local (residue A)]; exact hz
  have hx : (P.map (residue A)).x = 1 := by rw [(z_eq_zero _).mp hz', x_zero]
  rw [P.toRaw_map_of_local (residue A)] at hx
  exact hx

theorem eq_of_z {P Q : E.Proj A} (h : ¬ IsUnit P.z) (e : P.z = Q.z) : P = Q := by
  have hq : ¬ IsUnit Q.z := e ▸ h
  have hz : residue A P.z = 0 := by rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  have hx : P.x = Q.x := by
    apply eq_of_eval_eq_zero_of_not_isUnit_sub (f := chartPoly E P.z)
    · rw [chart_eval, ← P.eqn, (P.near h).2, sub_self]
    · rw [chart_eval, e, ← Q.eqn, (Q.near hq).2, sub_self]
    · rw [← residue_ne_zero_iff_isUnit, root_map_sub, P.residue_x h, Q.residue_x hq, sub_self]
      exact not_not.mpr rfl
    · rw [← residue_ne_zero_iff_isUnit, chart_deriv]
      simp [P.residue_x h, hz, map_ofNat, show (3: ResidueField A) - 2 = 1 by ring]
  exact ext hx (by rw [(P.near h).2, (Q.near hq).2, hx]) e

omit [IsLocalRing A] in

theorem factor_of_nonunit (f : A →+* B) (P : E.Proj A) (h : ¬ IsUnit (f P.z)) :
    P.factor f = 1 := by
  have h' : ¬ IsUnit P.z := fun hu => h (hu.map f)
  let Q : E.Proj B :=
    ⟨P.toRaw.map f, (P.good.map f).eqn, .inr ⟨h, (P.near h').1.map f, congrArg f (P.near h').2⟩⟩
  exact Units.ext (P.map_eq' _ (Q := Q) rfl).2

omit [IsLocalRing A] in

theorem z_map_of_nonunit (f : A →+* B) (P : E.Proj A) (h : ¬ IsUnit (f P.z)) :
    (P.map f).z = f P.z := by
  rw [P.map_z f, P.factor_of_nonunit f h, Units.val_one, mul_one]

end Proj

variable (E)

theorem existsUnique_of_constantCoeff (z : A⟦X⟧) (hz : constantCoeff z = 0) :
    ∃! P : E.Proj A⟦X⟧, P.z = z := by
  have hn : ¬ IsUnit z := by simp [isUnit_iff_constantCoeff, hz]
  let I : Ideal A⟦X⟧ := Ideal.span {PowerSeries.X}
  have hr : (chartPoly E z).eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff, chart_eval]
    simp [hz]
  have hu : IsUnit ((Polynomial.derivative (chartPoly E z)).eval 1) := by
    rw [isUnit_iff_constantCoeff, chart_deriv]
    simp [hz, map_ofNat, show (3:A)-2 = 1 by ring]
  obtain ⟨x,e,h⟩ := HenselianRing.is_henselian _ (chart_monic E z) 1 hr (hu.map _)
  rw [Polynomial.IsRoot, chart_eval, sub_eq_zero] at e
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, map_one] at h
  have hx : IsUnit x := by simp [isUnit_iff_constantCoeff, h]
  let P : E.Proj A⟦X⟧ := ⟨⟨x, x, z⟩, e.symm, .inr ⟨hn,hx,rfl⟩⟩
  exact ⟨P,rfl,fun _ e => (Proj.eq_of_z (P := P) hn e.symm).symm⟩

theorem Proj.map_constantCoeff_eq_zero {E : Curve} (P : E.Proj A⟦X⟧) :
    P.map constantCoeff = 0 ↔ constantCoeff P.z = 0 := by
  rw [← Proj.z_eq_zero, P.toRaw_map_of_local constantCoeff]
  rfl

variable (A)

def arc : E.Proj A⟦X⟧ :=
  (E.existsUnique_of_constantCoeff PowerSeries.X constantCoeff_X).exists.choose

@[simp] theorem arc_z : (E.arc A).z = PowerSeries.X :=
  (E.existsUnique_of_constantCoeff PowerSeries.X constantCoeff_X).exists.choose_spec

private theorem arc_near : ¬ IsUnit (E.arc A).z := by
  simp [isUnit_iff_constantCoeff]

theorem arc_y : (E.arc A).y = (E.arc A).x := ((E.arc A).near (arc_near E A)).2

@[simp] theorem map_constantCoeff_arc : (E.arc A).map constantCoeff = 0 := by
  simp [Proj.map_constantCoeff_eq_zero]

@[simp] theorem constantCoeff_arc_x : constantCoeff (E.arc A).x = 1 := by
  rw [← Raw.map_x constantCoeff, ← (E.arc A).toRaw_map_of_local constantCoeff, map_constantCoeff_arc,
    Proj.x_zero]

@[simp] theorem constantCoeff_arc_y : constantCoeff (E.arc A).y = 1 := by
  rw [arc_y, constantCoeff_arc_x]

variable {A}

theorem map_arc_of_z (f : A⟦X⟧ →+* B) (P : E.Proj B)
    (hn : ¬ IsUnit P.z) (e : f PowerSeries.X = P.z) :
    (E.arc A).map f = P := by
  symm
  apply Proj.eq_of_z hn
  rw [Proj.z_map_of_nonunit, arc_z, e]
  rwa [arc_z,e]

@[simp] theorem map_map_arc (f : A →+* B) :
    (E.arc A).map (PowerSeries.map f) = E.arc B :=
  E.map_arc_of_z _ _ (arc_near E B) (by simp)

@[simp] theorem factor_map_arc (f : A →+* B) :
    (E.arc A).factor (PowerSeries.map f) = 1 :=
  Proj.factor_of_nonunit _ _ (by simp [isUnit_iff_constantCoeff])

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Jet/Pencil.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Line Space Function Module

variable {F : Type} [Field F] {X : Space F} {L M N : Line X} {s t : X.Fn}

theorem Bpf.split_dim (h : Bpf s t) (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    [Module.Finite F N.sects] [Module.Finite F (N-L).sects] [Module.Finite F (N-M).sects]
    [Module.Finite F (N-L-M).sects]
    (hd : finrank F N.sects + finrank F (N-L-M).sects =
      finrank F (N-L).sects + finrank F (N-M).sects)
    {x} (hx : x ∈ N.sects) :
    ∃ a ∈ (N-L).sects, ∃ b ∈ (N-M).sects, x = s*a + t*b := by
  let p : (N-L).sects × (N-M).sects →ₗ[F] N.sects :=
    { toFun := fun v => ⟨s*v.1.val - t*v.2.val, by
        apply Submodule.sub_mem
        · simpa using mul_mem hs v.1.property
        · simpa using mul_mem ht v.2.property⟩
      map_add' := by intros; apply Subtype.ext; simp [mul_add]; abel
      map_smul' := by intros; apply Subtype.ext; simp [smul_sub] }
  let g : (N-L-M).sects →ₗ[F] (N-L).sects × (N-M).sects :=
    { toFun := fun c => (⟨t*c.val, by simpa using mul_mem ht c.property⟩,
          ⟨s*c.val, by
            simpa only [show L+(N-L-M)=N-M by abel] using mul_mem hs c.property⟩)
      map_add' := by intros; exact Prod.ext (Subtype.ext (mul_add ..)) (Subtype.ext (mul_add ..))
      map_smul' := by
        intros
        exact Prod.ext (Subtype.ext (mul_smul_comm ..)) (Subtype.ext (mul_smul_comm ..)) }
  have hker : LinearMap.ker p ≤ LinearMap.range g := by
    rintro ⟨a,b⟩ e
    have e' : s*a.val = t*b.val := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp e))
    have ha : a.val ∈ (M+(N-L-M)).sects := by simp
    have hb : b.val ∈ (L+(N-L-M)).sects := by
      rw [show L+(N-L-M)=N-M by abel]
      exact b.property
    obtain ⟨c,hc,ea,eb⟩ := h.symm.kernel ht hs ha hb e'
    exact ⟨⟨c,hc⟩, Prod.ext (Subtype.ext ea.symm) (Subtype.ext eb.symm)⟩
  have hsurj : Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have hk := (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le g)
    have hp := p.finrank_range_add_finrank_ker
    rw [finrank_prod] at hp
    omega
  obtain ⟨⟨a,b⟩,e⟩ := hsurj ⟨x,hx⟩
  refine ⟨a.val,a.property,-b.val,neg_mem b.property,?_⟩
  rw [mul_neg, ← sub_eq_add_neg]
  exact congrArg Subtype.val e.symm

end Conjectures.Bsd.SeedEcTower.AG

end

end


/- Adapted from EC/Jet/Rational.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.AG

open IsLocalRing Space

variable {A : Type} [CommRing A] {X : Space A} [X.ValProper]

omit [X.ValProper] in

private theorem zero_test {R S : LR A} {x : X R} (f : R →ₐ[A] S)
    {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) :
    s (X.mapOne f x) = 0 ↔ f (s x) = 0 := by
  rw [Space.mapOne, Line.mem_sects_grid.mp hs]
  exact Units.mul_right_eq_zero _

section Local

variable [IsLocalRing A]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] [IsLocalHom (algebraMap A k)]

theorem Space.exists_section_specialization {R : LR A} (x : X R) :
    ∃ y : X (LR.of A k), ∀ (L : Line X) (s : X.Fn), s ∈ L.sects →
      ¬ IsUnit (s x) → s y = 0 := by
  let r : R →ₐ[A] ResidueField R := Ideal.Quotient.mkₐ _ _
  let z : X (LR.of A (ResidueField R)) := X.mapOne r x
  obtain ⟨V,i,p,hi,hp⟩ :=
    Place.exists_place (algebraMap A (ResidueField R)) (algebraMap A k)
  let := i.toAlgebra
  let f : V →ₐ[A] ResidueField R := ⟨V.subtype, hi⟩
  let g : V →ₐ[A] k := ⟨p, hp⟩
  obtain ⟨u,e⟩ := (ValProper.bijective (X := X) V f fun _ => rfl).2 z
  refine ⟨X.mapOne g u, ?_⟩
  intro L s hs hn
  have hz : s z = 0 := by
    unfold z
    rw [zero_test _ hs]
    change residue R (s x) = 0
    rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  rw [← e, zero_test _ hs] at hz
  have hu : s u = 0 := V.subtype_injective hz
  rw [zero_test _ hs, hu, map_zero]

theorem Line.unit_iff_closed_point {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) :
    IsUnit s ↔ ∀ x : X (LR.of A k), s x ≠ 0 := by
  rw [Fn.isUnit_iff]
  constructor
  · exact fun h x => (h x).ne_zero
  intro h R x
  by_contra hn
  obtain ⟨y,hy⟩ := Space.exists_section_specialization k x
  exact h y (hy _ _ hs hn)

theorem bpf_iff_closed_point {L M : Line X} {s t : X.Fn}
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    Bpf s t ↔ ∀ x : X (LR.of A k), s x = 0 → t x ≠ 0 := by
  constructor
  · rw [bpf_iff_no_common_zero hs ht]
    exact fun h x => h x
  intro h R x
  by_contra! hn
  obtain ⟨y,hy⟩ := Space.exists_section_specialization k x
  exact h y (hy _ _ hs hn.1) (hy _ _ ht hn.2)

end Local

variable {K : Type} [Field K] [IsAlgClosed K] {Y : Space K} [Y.ValProper]

theorem Line.unit_iff_point {L : Line Y} {s : Y.Fn} (hs : s ∈ L.sects) :
    IsUnit s ↔ ∀ x : Y (LR.of K K), s x ≠ 0 :=
  Line.unit_iff_closed_point K hs

theorem bpf_iff_point {L M : Line Y} {s t : Y.Fn}
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    Bpf s t ↔ ∀ x : Y (LR.of K K), s x = 0 → t x ≠ 0 :=
  bpf_iff_closed_point K hs ht

end Conjectures.Bsd.SeedEcTower.AG

end

end


/- Adapted from EC/Tower/Build/Framed.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space

variable {K : Type} [Field K] (X : Space K) [X.Group]

structure Framed where
  val : X (.self K)
  basis : Line X → K
  basis_add : ∀ L M, basis (L + M) = basis L * basis M
  basis_rigid {L : Line X} {s : X.Fn} : L.Rigid 0 s → basis L = s val

namespace Framed

variable {X} {Y Z : Space K} [Y.Group] [Z.Group] {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ext {p q : Framed X} (h : p.val = q.val) (h' : ∀ L, p.basis L = q.basis L) :
    p = q := by
  have := funext h'
  cases p; cases q; congr

variable (p : Framed X)

lemma basis_zero : p.basis 0 = 1 := p.basis_rigid .one

lemma basis_ne_zero (L : Line X) : p.basis L ≠ 0 := by
  have h := p.basis_add L (-L)
  rw [add_neg_cancel, basis_zero] at h
  exact left_ne_zero_of_mul (h ▸ one_ne_zero)

def map (hf : f.Additive) : Framed Y where
  val := f p.val
  basis L := p.basis (L.pull f)
  basis_add _ _ := by rw [Line.pull_add, p.basis_add]
  basis_rigid hs := p.basis_rigid (hs.comap f hf.zero_comp)

lemma map_map (hf : f.Additive) (hg : g.Additive) :
    (p.map hf).map hg = p.map (hf.comp hg) := rfl

lemma map_congr {f' : X ⟶ Y} {hf : f.Additive} {hf' : f'.Additive} (e : f = f') :
    p.map hf = p.map hf' := by cases e; rfl

lemma map_id : p.map .id = p := rfl

def eval (L : Line X) : X.Fn →ₗ[K] K where
  toFun s := s p.val / p.basis L
  map_add' _ _ := add_div _ _ _
  map_smul' _ _ := mul_div_assoc _ _ _

lemma eval_apply (L : Line X) (s : X.Fn) : p.eval L s = s p.val / p.basis L := rfl

lemma eval_one : p.eval 0 1 = 1 := by
  rw [eval_apply, basis_zero, div_one]
  rfl

lemma eval_mul (L M : Line X) (s t : X.Fn) :
    p.eval (L + M) (s * t) = p.eval L s * p.eval M t := by
  rw [eval_apply, eval_apply, eval_apply, basis_add, div_mul_div_comm]
  rfl

lemma eval_rigid {L : Line X} {s : X.Fn} (hs : L.Rigid 0 s) :
    p.eval L s = 1 := by
  rw [eval_apply, ← p.basis_rigid hs, div_self (p.basis_ne_zero L)]

lemma eval_map (hf : f.Additive) (L : Line Y) (s : Y.Fn) :
    (p.map hf).eval L s = p.eval (L.pull f) (f.comap s) := rfl

end Framed

structure Compatible where
  get : ∀ D : ℕ, 0 < D → Framed X
  compatible {D n : ℕ} (hD : 0 < D) (hn : 0 < n) :
    get D hD = (get (D*n) (Nat.mul_pos hD hn)).map (.nsmul .id n)

abbrev Large := Compatible X → K

variable {X} {L M : Line X} {D n : ℕ}

lemma Compatible.ext {p q : Compatible X} (h : ∀ D hD, p.get D hD = q.get D hD) :
    p = q := by
  have : p.get = q.get := funext fun D => funext (h D)
  cases p; cases q; congr

def emb (D : ℕ) (L : Line X) : X.Fn →ₗ[K] Large X :=
  if h : 0 < D then LinearMap.pi fun p => (p.get D h).eval L else 0

lemma emb_apply (hD : 0 < D) (L : Line X) (s : X.Fn) (p : Compatible X) :
    emb D L s p = (p.get D hD).eval L s := by
  rw [emb, dite_eq_left hD]
  rfl

lemma emb_one (hD : 0 < D) : emb D (0 : Line X) 1 = 1 := by
  funext p
  rw [Pi.one_apply, emb_apply hD, Framed.eval_one]

lemma emb_mul (hD : 0 < D) (L M : Line X) (s t : X.Fn) :
    emb D (L + M) (s * t) = emb D L s * emb D M t := by
  funext p
  rw [Pi.mul_apply, emb_apply hD, emb_apply hD, emb_apply hD, Framed.eval_mul]

lemma emb_rigid (hD : 0 < D) {s : X.Fn} (hs : L.Rigid 0 s) :
    emb D L s = 1 := by
  funext p
  rw [Pi.one_apply, emb_apply hD, Framed.eval_rigid _ hs]

lemma emb_canon (hD : 0 < D) (h : (M - L).Ready 0) (s : X.Fn) :
    emb D M ((M - L).canon 0 * s) = emb D L s := by
  have := emb_mul hD (M - L) L ((M - L).canon 0) s
  rwa [sub_add_cancel, emb_rigid hD h.rigid, one_mul] at this

lemma emb_transition (hD : 0 < D) (hn : 0 < n) (L : Line X) (s : X.Fn) :
    emb (D*n) (L.pull (n • 𝟙 X)) (Hom.comap (n • 𝟙 X) s) = emb D L s := by
  funext p
  rw [emb_apply (Nat.mul_pos hD hn), emb_apply hD, p.compatible hD hn, Framed.eval_map]

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end
