import Mathlib
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.Reduction
import Conjectures.LanglandsBridges.V4OnePlaceSiegelCover

/-!
Finite determination by one Hecke algebra

For each rank, maximize the degree of a rational row space in the adelic
lattice. For points in Siegel form these maxima differ by a bounded amount
from the corresponding sums of largest torus weights. Outside a finite
exceptional set, thinning finitely many integer linear forms produces a
nonzero cocharacter aligned with all large gaps between minor weights.

Shifting backwards along this cocharacter decreases the sum of complementary
widths, or decreases the absolute degree while preserving that sum. In the
forward Hecke correspondence, an equality of every height forces the original
coset. Indeed the only maximizing spaces at a strict weight cut are the
coordinate subspaces. Expanding the determinant with a replaced column at
each such cut proves integrality after conjugation. The Hecke equation then
forces vanishing by descent.
-/

section
namespace EisFlag

open Filter
open scoped Classical

variable {P : Type} {H : P → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]

abbrev ProdA (K : ∀ v, Subgroup (H v)) :=
  RestrictedProduct H (fun v => (K v : Set (H v))) cofinite

def Detect {K₀ : ∀ v, Subgroup (H v)} (Q : Subgroup (ProdA K₀))
    (K : ∀ v, Subgroup (H v)) (v : P) : Prop :=
  ∀ J : Subgroup (ProdA K₀), IsOpen (J : Set (ProdA K₀)) →
    (∀ a ∈ K v, RestrictedProduct.mulSingle K₀ v a ∈ J) →
    ∃ T : Finset (ProdA K₀), ∀ (Y : Type) [AddCommGroup Y] (f : ProdA K₀ → Y),
      (∀ b ∈ Q, ∀ x, f (b*x) = f x) →
      (∀ a ∈ J, ∀ x, f (x*a) = f x) →
      (∀ b : H v, ∃ R : Finset (H v),
        ((∀ a ∈ R, a ∈ DoubleCoset.doubleCoset b (K v) (K v)) ∧
         ∀ a : H v, a ∈ DoubleCoset.doubleCoset b (K v) (K v) →
           ∃! y : ↥R, y.val⁻¹*a ∈ K v) ∧
        ∀ x, f x = 0 → (∑ y ∈ R, f (x*RestrictedProduct.mulSingle K₀ v y)) = 0) →
      (∀ x ∈ T, f x = 0) → ∀ x, f x = 0

end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

abbrev Family (F : Type) [Field F] (n : ℕ) := ∀ v : Place F, MatGroup n (LocalField v)

def Almost (x : Family F n) : Prop :=
  ∀ᶠ v in cofinite, x v ∈ integralGL (LocalIntegers v) n

def minor {R : Type} [CommRing R] (Y : Matrix I (Fin n) R) (t : I → Fin n) := (Y.submatrix id t).det

def Full {R : Type} [CommRing R] (Y : Matrix I (Fin n) R) := ∃ t, minor Y t ≠ 0

def vo (v : Place F) (a : LocalField v) : ℤ :=
  if h : a ≠ 0 then (Order.order v k (Units.mk0 a h)).toAdd else 0

def mn (v : Place F) (Y : Matrix I (Fin n) (LocalField v)) : ℤ :=
  sInf ((fun t => vo k v (minor Y t)) '' {t | minor Y t ≠ 0})

def entry (Y : Matrix I (Fin n) F) (x : Family F n) (v : Place F) :=
  Y.map (embedLocal v) * (x v).val

def vall (Y : Matrix I (Fin n) F) (x : Family F n) (v : Place F) :=
  mn k v (entry Y x v)

def height (Y : Matrix I (Fin n) F) (x : Family F n) :=
  ∑ᶠ v, vall k Y x v * (Order.curve v k).deg

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

section Linear
variable {R S : Type} [CommRing R] [CommRing S]

theorem minor_map (f : R →+* S) (Y : Matrix I (Fin n) R) (t : I → Fin n) :
    minor (Y.map f) t = f (minor Y t) := by
  rw [minor,minor,f.map_det]
  rfl

theorem minor_left (T : Matrix I I R) (Y : Matrix I (Fin n) R) (t : I → Fin n) :
    minor (T*Y) t = T.det * minor Y t := by
  rw [minor,Matrix.submatrix_mul _ _ id id t Function.bijective_id,Matrix.det_mul]
  rfl

theorem minor_diag (Y : Matrix I (Fin n) R) (z : Fin n → R) (t : I → Fin n) :
    minor (Y * Matrix.diagonal z) t = (∏ i, z (t i)) * minor Y t := by
  rw [minor,minor,← Matrix.det_mul_row (fun i => z (t i))]
  congr 1
  ext i j
  simp [Matrix.mul_diagonal,mul_comm]

theorem minor_injective {Y : Matrix I (Fin n) R} {t : I → Fin n}
    (h : minor Y t ≠ 0) : Function.Injective t := by
  intro i j e
  by_contra ne
  apply h
  rw [minor,← Matrix.det_transpose]
  apply Matrix.det_zero_of_row_eq ne
  ext a
  simp [e]

/-- Column expansion of the product determinant. This version allows repeated
choices of columns and is valid in arbitrary characteristic. Adapted from
CartanLeviRadical's row expansion. -/
theorem expand (Y : Matrix I (Fin n) R) (B : Matrix (Fin n) I R) :
    (Y*B).det = ∑ t : I → Fin n, minor Y t * ∏ i, B (t i) i := by
  have hg (σ : Equiv.Perm I) :
      ∏ i, (Y*B) (σ i) i = ∑ t : I → Fin n,
        (∏ i, Y (σ i) (t i)) * (∏ i, B (t i) i) := by
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum (fun i u => Y (σ i) u * B u i)]
    exact Finset.sum_congr rfl fun t _ => Finset.prod_mul_distrib
  rw [Matrix.det_apply]
  simp_rw [hg, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [minor,Matrix.det_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def,zsmul_eq_mul,Matrix.submatrix_apply,id_eq,mul_assoc]

theorem expand_minor (Y : Matrix I (Fin n) R) (B : Matrix (Fin n) (Fin n) R) (u : I → Fin n) :
    minor (Y*B) u = ∑ t : I → Fin n, minor Y t * ∏ i, B (t i) (u i) := by
  rw [minor,Matrix.submatrix_mul _ _ id id u Function.bijective_id,expand]
  rfl

theorem Full.right {Y : Matrix I (Fin n) R} (h : Full Y) (B : (Matrix (Fin n) (Fin n) R)ˣ) :
    Full (Y * B.val) := by
  by_contra hbad
  obtain ⟨u,hu⟩ := h
  apply hu
  have e : (Y * B.val) * B.inv = Y := by rw [Matrix.mul_assoc,B.val_inv,Matrix.mul_one]
  rw [←e,expand_minor]
  exact Finset.sum_eq_zero fun t _ => mul_eq_zero_of_left
    (Classical.byContradiction (fun h0 => hbad ⟨t,h0⟩)) _

theorem Full.map {Y : Matrix I (Fin n) R} (h : Full Y) (f : R →+* S)
    (hf : Function.Injective f) : Full (Y.map f) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t, by rw [minor_map]; exact fun h => ht (hf (h.trans (map_zero f).symm))⟩

theorem Full.entry {Y : Matrix I (Fin n) F} (h : Full Y) (x : Family F n) (v : Place F) :
    Full (EisFlag.entry Y x v) :=
  (h.map (embedLocal v) (embedLocal v).injective).right (x v)

end Linear

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {v : Place F}

theorem vo_unit (a : (LocalField v)ˣ) : vo k v a.val = (Order.order v k a).toAdd := by
  rw [vo,dite_eq_left a.ne_zero]
  rfl

theorem vo_one : vo k v 1 = 0 := by
  rw [← Units.val_one (α := LocalField v),vo_unit,map_one]
  rfl

theorem vo_emb (x : F) : vo k v (embedLocal v x) = (Order.curve v k).ord x := by
  by_cases h : x = 0
  · rw [h,map_zero,vo,dite_eq_right (not_not.mpr rfl),(Order.curve v k).ord_zero]
  let z := Units.map (Order.emb v).toMonoidHom (Units.mk0 x h)
  exact (vo_unit k z).trans (Order.order_emb v k (Units.mk0 x h))

theorem vo_mul {a b : LocalField v} (ha : a ≠ 0) (hb : b ≠ 0) :
    vo k v (a*b) = vo k v a + vo k v b := by
  let x := Units.mk0 a ha
  let y := Units.mk0 b hb
  change vo k v (x*y).val = vo k v x.val + vo k v y.val
  rw [vo_unit,vo_unit,vo_unit,map_mul,toAdd_mul]

theorem vo_zpow (a : (LocalField v)ˣ) (m : ℤ) :
    vo k v (a^m).val = m * vo k v a.val := by
  rw [vo_unit,vo_unit,map_zpow,toAdd_zpow,zsmul_eq_mul,Int.cast_id]

theorem vo_prod {J : Type} [Fintype J] (u : J → LocalField v) (hu : ∀ j, u j ≠ 0) :
    vo k v (∏ j, u j) = ∑ j, vo k v (u j) := by
  let z := fun j => Units.mk0 (u j) (hu j)
  change vo k v (∏ j, (z j).val) = ∑ j, vo k v (z j).val
  rw [← Units.coe_prod,vo_unit,map_prod,toAdd_prod]
  simp only [vo_unit]

theorem vo_nonneg {a : LocalField v} (ha : a ≠ 0) :
    0 ≤ vo k v a ↔ a ∈ LocalIntegers v := by
  rw [vo,dite_eq_left ha]
  exact Order.order_integral v k (Units.mk0 a ha)

theorem vo_div {a b : LocalField v} (ha : a ≠ 0) (hb : b ≠ 0) :
    vo k v (a / b) = vo k v a - vo k v b := by
  rw [eq_sub_iff_add_eq,←vo_mul k (div_ne_zero ha hb) hb,div_mul_cancel₀ _ hb]

theorem vo_sum {J : Type} [Fintype J] (u : J → LocalField v) {d : ℤ}
    (h : ∀ j, u j ≠ 0 → d ≤ vo k v (u j)) (hne : ∑ j, u j ≠ 0) :
    d ≤ vo k v (∑ j, u j) := by
  obtain ⟨z,hz⟩ := Order.order_surjective v k (Multiplicative.ofAdd d)
  have he : vo k v z.val = d := by rw [vo_unit,hz]; rfl
  have hdiv : (∑ j, u j) / z.val ∈ LocalIntegers v := by
    rw [Finset.sum_div]
    refine Subring.sum_mem _ fun j _ => ?_
    by_cases hj : u j = 0
    · rw [hj,zero_div];exact zero_mem _
    change u j / z.val ∈ LocalIntegers v
    rw [← vo_nonneg k (div_ne_zero hj z.ne_zero),vo_div k hj z.ne_zero,he,sub_nonneg]
    exact h j hj
  rwa [← vo_nonneg k (div_ne_zero hne z.ne_zero),vo_div k hne z.ne_zero,he,sub_nonneg] at hdiv

theorem mn_attained {Y : Matrix I (Fin n) (LocalField v)} (h : Full Y) :
    ∃ t, minor Y t ≠ 0 ∧ mn k v Y = vo k v (minor Y t) := by
  let S := (fun t => vo k v (minor Y t)) '' {t | minor Y t ≠ 0}
  have hne : S.Nonempty := by obtain ⟨t,ht⟩ := h; exact ⟨_,t,ht,rfl⟩
  have hfin : S.Finite := (Set.toFinite _).image _
  obtain ⟨t,ht,e⟩ := Int.csInf_mem hne hfin.bddBelow
  exact ⟨t,ht,e.symm⟩

theorem mn_le {Y : Matrix I (Fin n) (LocalField v)} {t : I → Fin n}
    (h : minor Y t ≠ 0) : mn k v Y ≤ vo k v (minor Y t) :=
  csInf_le ((Set.toFinite _).image _).bddBelow ⟨t,h,rfl⟩

theorem le_mn {Y : Matrix I (Fin n) (LocalField v)} (h : Full Y) {d : ℤ}
    (ht : ∀ t, minor Y t ≠ 0 → d ≤ vo k v (minor Y t)) : d ≤ mn k v Y := by
  obtain ⟨t,hu,e⟩ := mn_attained k h
  exact e.symm ▸ ht t hu

theorem vall_one_le (Y : Matrix I (Fin n) F) (v : Place F) (t : I → Fin n)
    (h : minor Y t ≠ 0) : vall k Y 1 v ≤ (Order.curve v k).ord (minor Y t) := by
  have he : minor (entry Y 1 v) t = embedLocal v (minor Y t) := by
    change minor (Y.map (embedLocal v) * 1) t = _
    rw [Matrix.mul_one,minor_map]
  rw [← vo_emb k,← he]
  exact mn_le k (by rw [he];exact (map_ne_zero _).mpr h)

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {v : Place F}

theorem mn_lower {Y : Matrix I (Fin n) (LocalField v)} (h : Full Y)
    (B : MatGroup n (LocalField v)) {d : ℤ}
    (hd : ∀ (t u : I → Fin n), (∏ i, B.val (t i) (u i)) ≠ 0 →
      d ≤ vo k v (∏ i, B.val (t i) (u i))) :
    mn k v Y + d ≤ mn k v (Y * B.val) := by
  apply le_mn k (h.right B)
  intro t ht
  rw [expand_minor] at ht ⊢
  apply vo_sum k _ _ ht
  intro u hu
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hu
  rw [vo_mul k h₁ h₂]
  exact add_le_add (mn_le k h₁) (hd _ _ h₂)

theorem mn_integral {Y : Matrix I (Fin n) (LocalField v)} (h : Full Y)
    {B : MatGroup n (LocalField v)} (hB : B ∈ integralGL (LocalIntegers v) n) :
    mn k v (Y * B.val) = mn k v Y := by
  have lower {X : Matrix I (Fin n) (LocalField v)} (hX : Full X)
      {T : MatGroup n (LocalField v)} (hi : T ∈ integralGL (LocalIntegers v) n) :
      mn k v X ≤ mn k v (X * T.val) := by
    rw [← add_zero (mn k v X)]
    apply mn_lower k hX T
    intro t u hu
    rw [vo_nonneg k hu]
    exact (LocalIntegers v).prod_mem fun i _ => hi.1 _ _
  have h' := lower (h.right B) ((integralGL (LocalIntegers v) n).inv_mem hB)
  rw [Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one] at h'
  exact le_antisymm h' (lower h hB)

theorem mn_uniform (B : MatGroup n (LocalField v)) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ d : ℤ, (B ∈ integralGL (LocalIntegers v) n → d = 0) ∧
      ∀ (Y : Matrix I (Fin n) (LocalField v)), Full Y →
        mn k v (Y * B.val) ≤ d + mn k v Y := by
  by_cases hi : B ∈ integralGL (LocalIntegers v) n
  · exact ⟨0,fun _ => rfl,fun Y h => by rw [mn_integral k h hi, zero_add]⟩
  let b := fun tt : (I → Fin n) × (I → Fin n) =>
    vo k v (∏ i, B.inv (tt.1 i) (tt.2 i))
  obtain ⟨a,ha⟩ := (Set.finite_range b).bddBelow
  refine ⟨-a,fun h => (hi h).elim,fun Y h => ?_⟩
  have e := mn_lower k (h.right B) B⁻¹ (d:=a) (fun t u _ => ha (Set.mem_range_self
    (f:=b) (t,u)))
  rw [Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one] at e
  omega

theorem vall_single (Y : Matrix I (Fin n) F) (x : Family F n)
    (v : Place F) (t : I → Fin n) (h : minor Y t ≠ 0)
    (hi : x v ∈ integralGL (LocalIntegers v) n) :
    vall k Y x v ≤ (Order.curve v k).ord (minor Y t) := by
  have hh : Full Y := ⟨t,h⟩
  have h₁ := vall_one_le k Y v t h
  unfold vall entry at h₁ ⊢
  rw [mn_integral k (hh.map _ (embedLocal v).injective) hi]
  change mn k v (Y.map (embedLocal v) * 1) ≤ _ at h₁
  rwa [Matrix.mul_one] at h₁

theorem vall_eq_one (Y : Matrix I (Fin n) F) (x : Family F n)
    (v : Place F) (h : Full Y) (hi : x v ∈ integralGL (LocalIntegers v) n) :
    vall k Y x v = vall k Y 1 v := by
  change mn k v (_ * (x v).val) = mn k v (Y.map (embedLocal v) * 1)
  rw [Matrix.mul_one,mn_integral k (h.map _ (embedLocal v).injective) hi]

theorem vall_attained_one (Y : Matrix I (Fin n) F) (h : Full Y) (v : Place F) :
    ∃ t, minor Y t ≠ 0 ∧ vall k Y 1 v = (Order.curve v k).ord (minor Y t) := by
  obtain ⟨t,ht,e⟩ := mn_attained k (h.map _ (embedLocal v).injective)
  rw [minor_map] at ht e
  change ∃ t, minor Y t ≠ 0 ∧ mn k v (Y.map (embedLocal v) * 1) = _
  exact ⟨t, (map_ne_zero _).mp ht, by rw [Matrix.mul_one,e,vo_emb]⟩

theorem Almost.one : Almost (1 : Family F n) :=
  Eventually.of_forall fun _ => Subgroup.one_mem _

theorem Almost.mul {x y : Family F n} (hx : Almost x) (hy : Almost y) : Almost (x*y) := by
  filter_upwards [hx,hy] with v hv hv'
  exact Subgroup.mul_mem _ hv hv'

theorem Almost.inv {x : Family F n} (hx : Almost x) : Almost x⁻¹ := by
  filter_upwards [hx] with v hv
  exact Subgroup.inv_mem _ hv

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable [AlgebraicCurve.IsCurveOver k F]

theorem order_finite (x : F) : Function.HasFiniteSupport
    (fun v : Place F => (Order.curve v k).ord x) :=
  (GRSingle.Scalar.order_support (k:=k) x).preimage (Scalar.curveEquiv k F).injective.injOn

omit [AlgebraicCurve.IsCurveOver k F] in
theorem finite_weight {f : Place F → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport (fun v => f v * (Order.curve v k).deg) :=
  hf.subset (fun _ h => (mul_ne_zero_iff.mp h).1)

theorem vall_finite (Y : Matrix I (Fin n) F) (x : Family F n) (h : Full Y) (hx : Almost x) :
    Function.HasFiniteSupport (vall k Y x) := by
  have h₀ : ∀ᶠ v : Place F in cofinite, ∀ t : I → Fin n, (Order.curve v k).ord (minor Y t) = 0 := by
    exact eventually_all.mpr fun t => eventually_cofinite.mpr (order_finite k _)
  apply (eventually_cofinite (p:=fun v => vall k Y x v = 0)).mp
  filter_upwards [hx,h₀] with v hv ht
  obtain ⟨t,_,e⟩ := vall_attained_one k Y h v
  rw [vall_eq_one k Y x v h hv,e,ht]

theorem prod_formula (x : F) (hx : x ≠ 0) :
    (∑ᶠ v : Place F, (Order.curve v k).ord x * (Order.curve v k).deg) = 0 := by
  have : AlgebraicCurve.HasPrincipalDivisors k F := inferInstance
  obtain ⟨D,hD,hd⟩ := this.exists_divisor x hx
  rw [←hd,AlgebraicCurve.Divisor.degree_eq_sum]
  have he : (∑ᶠ v : Place F, (Order.curve v k).ord x * (Order.curve v k).deg) =
      ∑ᶠ w : AlgebraicCurve.Place k F, D w * w.deg := by
    rw [← finsum_comp_equiv (Scalar.curveEquiv k F)]
    simp_rw [hD]
    rfl
  rw [he]
  apply finsum_eq_sum_of_support_subset
  exact fun _ h => Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp h).1

theorem height_one_nonpos (Y : Matrix I (Fin n) F) (h : Full Y) : height k Y 1 ≤ 0 := by
  obtain ⟨t,ht⟩ := h
  rw [height,←prod_formula k _ ht]
  exact finsum_le_finsum (finite_weight k (vall_finite k Y _ ⟨t,ht⟩ Almost.one))
    (finite_weight k (order_finite k _)) (fun v => mul_le_mul_of_nonneg_right
      (vall_one_le k Y v t ht) (Int.natCast_nonneg _))

theorem height_shift (B : Family F n) (hb : Almost B) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ C : ℤ, ∀ (Y : Matrix I (Fin n) F) (x : Family F n), Full Y → Almost x →
      height k Y (x*B) ≤ C + height k Y x := by
  choose d hd hl using fun v => mn_uniform k (B v) I
  have fs : Function.HasFiniteSupport d :=
    (eventually_cofinite (p:=fun v => d v = 0)).mp (hb.mono hd)
  refine ⟨∑ᶠ v, d v * (Order.curve v k).deg,fun Y x h hx => ?_⟩
  have hX := finite_weight k (vall_finite k Y _ h hx)
  have hD := finite_weight k fs
  rw [height,height,←finsum_add_distrib hD hX]
  refine finsum_le_finsum (finite_weight k (vall_finite k Y _ h (hx.mul hb))) (hD.add hX) ?_
  intro v
  simp only [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  have e : entry Y (x*B) v = entry Y x v * (B v).val := by
    simp only [entry,Pi.mul_apply,Units.val_mul,Matrix.mul_assoc]
  rw [vall,e]
  exact hl v _ (h.entry x v)

theorem height_bound (x : Family F n) (hx : Almost x) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ C : ℤ, ∀ (Y : Matrix I (Fin n) F), Full Y → height k Y x ≤ C + height k Y 1 := by
  obtain ⟨C,hC⟩ := height_shift k x hx I
  exact ⟨C,fun Y h => by simpa only [one_mul] using hC Y 1 h Almost.one⟩

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

section Rows
variable {R : Type} [CommRing R]

def rows (R : Type) [CommRing R] (t : I → Fin n) := (1 : Matrix (Fin n) (Fin n) R).submatrix t id

omit [Fintype I] [DecidableEq I] in
theorem rows_apply (t : I → Fin n) (i : I) (j : Fin n) :
    rows R t i j = if t i = j then 1 else 0 := Matrix.one_apply

theorem rows_same (t : I → Fin n) (ht : Function.Injective t) :
    minor (rows R t) t = 1 := by
  have he : (rows R t).submatrix id t = 1 := by
    ext i j
    simp [rows_apply,ht.eq_iff,Matrix.one_apply]
  rw [minor,he,Matrix.det_one]

theorem rows_full [Nontrivial R] (t : I → Fin n) (ht : Function.Injective t) :
    Full (rows R t) := ⟨t, by rw [rows_same t ht];exact one_ne_zero⟩

omit [Fintype I] [DecidableEq I] in
theorem rows_mul (t : I → Fin n) (A : Matrix (Fin n) (Fin n) R) :
    rows R t * A = A.submatrix t id := by
  ext i j
  simp [Matrix.mul_apply,rows_apply]

omit [Fintype I] [DecidableEq I] in
theorem map_rows (t : I → Fin n) (f : F →+* R) : (rows F t).map f = rows R t := by
  ext i j
  simp [rows_apply]

theorem minor_perm {Y : Matrix I (Fin n) R} (t : I → Fin n) (σ : Equiv.Perm I) :
    minor Y (t ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : R) * minor Y t :=
  Matrix.det_permute' σ (Y.submatrix id t)

theorem full_support {Y : Matrix I (Fin n) R} {u : I → Fin n} (h : minor Y u ≠ 0)
    (j : I) : ∃ i : I, Y i (u j) ≠ 0 := by
  by_contra! hz
  apply h
  rw [minor,Matrix.det_apply]
  exact Finset.sum_eq_zero fun σ _ => by
    rw [Finset.prod_eq_zero (f:=fun i => Y.submatrix id u (σ i) i) (Finset.mem_univ j)
      (show Y.submatrix id u (σ j) j = 0 from hz _),smul_zero]

omit [DecidableEq I] in
theorem exists_perm {t u : I → Fin n} (hu : Function.Injective u)
    (h : ∀ i, ∃ j, t j = u i) : ∃ σ : Equiv.Perm I, u = t ∘ σ := by
  choose f hf using h
  have hi : Function.Injective f := fun i j h => hu ((hf i).symm.trans ((congrArg t h).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),funext fun i => (hf i).symm⟩

theorem rows_perm {t u : I → Fin n} (h : minor (rows R t) u ≠ 0) :
    ∃ σ : Equiv.Perm I, u = t ∘ σ := by
  refine exists_perm (minor_injective h) fun i => ?_
  obtain ⟨j,hj⟩ := full_support h i
  exact ⟨j,by_contradiction fun h => hj (by rw [rows_apply,ite_eq_right h])⟩

omit [DecidableEq I] in
theorem all_perm {t u : I → Fin n} (ht : Function.Bijective t) (hu : Function.Injective u) :
    ∃ σ : Equiv.Perm I, u = t ∘ σ :=
  exists_perm hu fun i => ht.2 (u i)

end Rows

theorem vo_neg_one (v : Place F) : vo k v (-1) = 0 := by
  have he := vo_mul k (v:=v) (a:=-1) (b:=-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg,one_mul,vo_one] at he
  omega

theorem vo_minor_perm {v : Place F} {Y : Matrix I (Fin n) (LocalField v)}
    {t : I → Fin n} (h : minor Y t ≠ 0) (σ : Equiv.Perm I) :
    vo k v (minor Y (t ∘ σ)) = vo k v (minor Y t) := by
  rw [minor_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simp [hs]
  · rw [hs,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,vo_mul k (a:=(-1 : LocalField v)) (neg_ne_zero.mpr one_ne_zero) h,
      vo_neg_one,zero_add]

theorem vo_rows {v : Place F} {t u : I → Fin n} (ht : Function.Injective t)
    (hu : minor (rows (LocalField v) t) u ≠ 0) :
    vo k v (minor (rows (LocalField v) t) u) = 0 := by
  obtain ⟨σ,rfl⟩ := rows_perm hu
  rw [vo_minor_perm k (by rw [rows_same t ht];exact one_ne_zero), rows_same t ht,vo_one]

theorem mn_rows (v : Place F) (t : I → Fin n) (ht : Function.Injective t) :
    mn k v (rows (LocalField v) t) = 0 := by
  obtain ⟨u,hu,e⟩ := mn_attained k (v:=v) (rows_full t ht)
  exact e.trans (vo_rows k ht hu)

theorem height_rows (t : I → Fin n) (ht : Function.Injective t) :
    height k (rows F t) 1 = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  change mn k v ((rows F t).map _ * 1) * _ = 0
  rw [Matrix.mul_one,map_rows,mn_rows k v t ht,zero_mul]

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

theorem height_right (Y : Matrix I (Fin n) F) (x : Family F n) (T : MatGroup n F) :
    height k (Y*T.val) x = height k Y ((fun v => atLocal v T) * x) := by
  apply finsum_congr
  intro v
  have e : entry (Y*T.val) x v = entry Y ((fun v => atLocal v T) * x) v := by
    unfold entry
    rw [Matrix.map_mul,Matrix.mul_assoc]
    rfl
  rw [vall,vall,e]

variable [AlgebraicCurve.IsCurveOver k F]

theorem height_left (Y : Matrix I (Fin n) F) (x : Family F n) (hY : Full Y) (hx : Almost x)
    (T : Matrix I I F) (hT : T.det ≠ 0) : height k (T*Y) x = height k Y x := by
  have he (v : Place F) : vall k (T*Y) x v = (Order.curve v k).ord T.det + vall k Y x v := by
    have em (t : I → Fin n) :
        minor (entry (T*Y) x v) t = embedLocal v T.det * minor (entry Y x v) t := by
      unfold entry
      rw [Matrix.map_mul,Matrix.mul_assoc,minor_left,(embedLocal v).map_det]
      rfl
    have hv : Full (entry (T*Y) x v) := by
      obtain ⟨t,ht⟩ := hY.entry x v
      exact ⟨t,by rw [em];exact mul_ne_zero ((map_ne_zero _).mpr hT) ht⟩
    apply le_antisymm
    · obtain ⟨u,hu,e⟩ := mn_attained k (hY.entry x v)
      have h := mn_le k (Y:=entry (T*Y) x v) (t:=u)
        (by rw [em];exact mul_ne_zero ((map_ne_zero _).mpr hT) hu)
      rwa [em,vo_mul k ((map_ne_zero _).mpr hT) hu,vo_emb,←e] at h
    · apply le_mn k hv
      intro t ht
      rw [em] at ht ⊢
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ht
      rw [vo_mul k a b,vo_emb]
      exact add_le_add_right (mn_le k b) _
  unfold height
  simp_rw [he,add_mul]
  rw [finsum_add_distrib (finite_weight k (order_finite k _))
    (finite_weight k (vall_finite k Y x hY hx)),prod_formula k _ hT,zero_add]

theorem height_change (Y : Matrix I (Fin n) F) (x y : Family F n)
    (hY : Full Y) (hy : Almost y) (w : Place F) (hxy : ∀ v, v ≠ w → x v = y v) :
    height k Y x = height k Y y + (vall k Y x w - vall k Y y w) * (Order.curve w k).deg := by
  let a := (vall k Y x w - vall k Y y w) * (Order.curve w k).deg
  let f := fun v : Place F => if v = w then a else 0
  have h : Function.HasFiniteSupport f := (Set.finite_singleton w).subset (fun v hv =>
    by_contradiction fun e => hv (ite_eq_right e))
  have he : (∑ᶠ v, f v) = a := by
    rw [finsum_eq_sum_of_support_subset _ (s:={w}) (fun v hv => Finset.mem_singleton.mpr
      (by_contradiction fun e => hv (ite_eq_right e)))]
    simp
  change _ = height k Y y + a
  rw [←he,height,height,←finsum_add_distrib (finite_weight k (vall_finite k _ _ hY hy)) h]
  apply finsum_congr
  intro v
  by_cases hv : v = w
  · subst v; simp [f,a,sub_mul]
  · simp [f,hv,vall,entry,hxy v hv]

omit [AlgebraicCurve.IsCurveOver k F] in
theorem almost_scaled (w : Place F) (u : Fin n → Fˣ) : Almost (scaled w u) := by
  filter_upwards [(Set.finite_singleton w).eventually_cofinite_notMem] with v h
  rw [scaled,ite_eq_right (show v ≠ w from h)]
  exact Subgroup.one_mem _

omit [AlgebraicCurve.IsCurveOver k F] in
theorem scaled_val (w : Place F) (u : Fin n → Fˣ) :
    (scaled w u w).val = Matrix.diagonal fun i => embedLocal w (u i).val := by
  rw [scaled,ite_eq_left rfl]
  ext i j
  change embedLocal w ((Matrix.diagonal (fun i => (u i).val)) i j) = _
  by_cases e : i = j <;> simp [e]

omit [AlgebraicCurve.IsCurveOver k F] in
theorem scaled_minor (Y : Matrix I (Fin n) F) (w : Place F) (u : Fin n → Fˣ)
    (t : I → Fin n) (ht : minor Y t ≠ 0) :
    let M := entry Y (scaled w u) w
    minor M t ≠ 0 ∧ vo k w (minor M t) =
      (∑ i, (Order.curve w k).ord (u (t i)).val) + (Order.curve w k).ord (minor Y t) := by
  dsimp only [entry]
  rw [scaled_val,minor_diag,minor_map]
  have hn (i : I) := (map_ne_zero (embedLocal w)).mpr (u (t i)).ne_zero
  have hp : (∏ i, embedLocal w (u (t i)).val) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hm := (map_ne_zero (embedLocal w)).mpr ht
  refine ⟨mul_ne_zero hp hm,?_⟩
  rw [vo_mul k hp hm,vo_prod k _ hn]
  simp_rw [vo_emb]

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable [AlgebraicCurve.IsCurveOver k F]

theorem height_scaled_le (Y : Matrix I (Fin n) F) (w : Place F) (u : Fin n → Fˣ)
    (t : I → Fin n) (ht : minor Y t ≠ 0) :
    height k Y (scaled w u) ≤ (∑ i, (Order.curve w k).ord (u (t i)).val) * (Order.curve w k).deg := by
  let a := (∑ i, (Order.curve w k).ord (u (t i)).val) * (Order.curve w k).deg
  let f := fun v : Place F => if v = w then a else 0
  have hf : Function.HasFiniteSupport f := (Set.finite_singleton w).subset (fun v hv =>
    by_contradiction fun e => hv (ite_eq_right e))
  have he : (∑ᶠ v, f v) = a := by
    rw [finsum_eq_sum_of_support_subset _ (s:={w}) (fun v hv => Finset.mem_singleton.mpr
      (by_contradiction fun e => hv (ite_eq_right e)))]
    simp
  have hs := finite_weight k (order_finite k (minor Y t))
  change _ ≤ a
  rw [←he,←add_zero (∑ᶠ v, f v),←prod_formula k _ ht,←finsum_add_distrib hf hs]
  refine finsum_le_finsum (finite_weight k (vall_finite k Y _ ⟨t,ht⟩ (almost_scaled w u))) (hf.add hs) ?_
  intro v
  by_cases hv : v = w
  · subst v
    obtain ⟨hn,hq⟩ := scaled_minor k Y w u t ht
    have h := mn_le k hn
    rw [hq] at h
    simp only [f,ite_true,a,←add_mul]
    exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  · simp only [f,ite_eq_right hv,zero_add]
    exact mul_le_mul_of_nonneg_right (vall_single k Y (scaled w u) v t ht (by
      rw [scaled,ite_eq_right hv]
      exact Subgroup.one_mem _)) (Int.natCast_nonneg _)

theorem height_rows_scaled (w : Place F) (u : Fin n → Fˣ)
    (t : I → Fin n) (ht : Function.Injective t) :
    height k (rows F t) (scaled w u) =
      (∑ i, (Order.curve w k).ord (u (t i)).val) * (Order.curve w k).deg := by
  have hv : vall k (rows F t) 1 w = 0 := by
    change mn k w ((rows F t).map _ * 1) = 0
    rw [Matrix.mul_one,map_rows,mn_rows k w t ht]
  have hx : ∀ v, v ≠ w → scaled w u v = (1 : Family F n) v := by
    intro v e
    rw [scaled,ite_eq_right e]
    rfl
  rw [height_change k _ _ _ (rows_full t ht) Almost.one w hx,height_rows k t ht,
    hv,sub_zero,zero_add]
  congr 1
  obtain ⟨r,hr,e⟩ := mn_attained k ((rows_full t ht).entry (scaled w u) w)
  have hi : minor ((rows F t).map (embedLocal w)) r ≠ 0 := by
    rw [entry,scaled_val,minor_diag] at hr
    exact (mul_ne_zero_iff.mp hr).2
  rw [map_rows] at hi
  obtain ⟨σ,rfl⟩ := rows_perm hi
  obtain ⟨hn,he⟩ := scaled_minor k (rows F t) w u t (by rw [rows_same t ht];exact one_ne_zero)
  rw [vall,e,vo_minor_perm k hn,he,rows_same t ht,(Order.curve w k).ord_one,add_zero]

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical

variable {F : Type} [Field F] {n : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {c : MatGroup n (TMA.B F)}
  {V : Place F → ValuationSubring (TMA.B F)}
  {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}

set_option maxHeartbeats 620000 in
theorem transport (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (Q : Subgroup (USieg.Ad K))
    (hQ : ∀ x, x ∈ Q ↔ ∃ y, RadA.desc σ y ∧
      ∀ v i j, (x v).val.val i j = TMA.coeV (V v) (y i j)) :
    ∃ R : USieg.Ad K →* Family F n,
      (∀ x, Almost (R x)) ∧
      (∀ (x : USieg.Ad K) v, SieD.changeBasis c v (V v) (hv v) (R x v) = (x v).val) ∧
      ∀ q ∈ Q, ∃ T : MatGroup n F, ∀ v, R q v = atLocal v T := by
  choose b hb using fun (x : USieg.Ad K) (v : Place F) =>
    SieD.change_lift v (V v) (hv v) hs hc (GroupModel.compact_localIntegers (ZMod p) v)
      (x v).val (((ULevel.local_eq hl v _).mp (x v).property).2)
  let R : USieg.Ad K →* Family F n :=
    { toFun := b
      map_one' := by
        funext v
        apply SieD.change_inj c v (V v) (hv v)
        rw [hb,Pi.one_apply,map_one]
        rfl
      map_mul' := by
        intro x y
        funext v
        apply SieD.change_inj c v (V v) (hv v)
        rw [hb,Pi.mul_apply,map_mul,hb,hb]
        rfl }
  refine ⟨R,?_,hb,?_⟩
  · intro x
    unfold Almost
    filter_upwards [SieD.change_integral c p V hv,x.property] with v h hv'
    change b x v ∈ _
    rw [h,hb]
    have hg := (hk v _).mp hv'
    exact ⟨fun i j => (hg i j).1,fun i j => (hg i j).2⟩
  intro q hq
  by_cases hh : Nonempty (Place F)
  · obtain ⟨v₀⟩ := hh
    obtain ⟨y,hy,hq'⟩ := (hQ q).mp hq
    obtain ⟨z,hz⟩ := (SieD.rational_iff hs hc y).mp ((RadA.fix_eq _).mpr hy)
    have hn : z.det ≠ 0 := by
      intro he
      have h := Matrix.GeneralLinearGroup.det_ne_zero (q v₀).val
      have hy' : (q v₀).val.val = (TMA.coeV (V v₀)).mapMatrix y := Matrix.ext (hq' v₀)
      rw [hy',←RingHom.map_det,hz,Matrix.det_mul,Matrix.det_mul,←RingHom.map_det,
        he,map_zero,mul_zero,zero_mul,map_zero] at h
      exact h rfl
    let T := Matrix.GeneralLinearGroup.mkOfDetNeZero z hn
    refine ⟨T,fun v => SieD.change_inj c v (V v) (hv v) ?_⟩
    change SieD.changeBasis c v (V v) (hv v) (b q v) = _
    rw [hb,SieD.change_at]
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [hq',hz]
    rfl
  exact ⟨1,fun v => (hh ⟨v⟩).elim⟩

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open scoped Classical
variable {n : ℕ}

abbrev idx (s : Finset (Fin n)) : ↥s → Fin n := Subtype.val

def mass (s : Finset (Fin n)) (a : Fin n → ℤ) := ∑ i : ↥s, a i

def peak (s : Finset (Fin n)) (a : Fin n → ℤ) :=
  sSup ((fun t : ↥s → Fin n => ∑ i, a (t i)) '' {t | Function.Injective t})

theorem peak_le (s : Finset (Fin n)) (a : Fin n → ℤ) (m : ℤ)
    (h : ∀ t : ↥s → Fin n, Function.Injective t → ∑ i, a (t i) ≤ m) :
    peak s a ≤ m := by
  apply csSup_le
  · exact ⟨_,idx s,Subtype.val_injective,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

theorem le_peak (s : Finset (Fin n)) (a : Fin n → ℤ)
    {t : ↥s → Fin n} (ht : Function.Injective t) : ∑ i, a (t i) ≤ peak s a :=
  le_csSup ((Set.toFinite _).image _).bddAbove ⟨t,ht,rfl⟩

theorem peak_attained (s : Finset (Fin n)) (a : Fin n → ℤ) :
    ∃ t : ↥s → Fin n, Function.Injective t ∧ peak s a = ∑ i, a (t i) := by
  let S := (fun t : ↥s → Fin n => ∑ i, a (t i)) '' {t | Function.Injective t}
  have hne : S.Nonempty := ⟨_,idx s,Subtype.val_injective,rfl⟩
  obtain ⟨t,ht,e⟩ := Int.csSup_mem hne ((Set.toFinite _).image _).bddAbove
  exact ⟨t,ht,e.symm⟩

theorem mass_le_peak (s : Finset (Fin n)) (a : Fin n → ℤ) :
    mass s a ≤ peak s a := le_peak s a (t:=idx s) Subtype.val_injective

theorem mass_eq_sum (s : Finset (Fin n)) (a : Fin n → ℤ) :
    mass s a = ∑ i ∈ s, a i := Finset.sum_attach _ _

theorem mass_compl (s : Finset (Fin n)) (a : Fin n → ℤ) :
    mass s a + mass sᶜ a = ∑ i, a i := by
  rw [mass_eq_sum,mass_eq_sum,Finset.sum_add_sum_compl]

theorem mass_le_cut (a : Fin n → ℤ) (b : ℤ) (s : Finset (Fin n))
    (hs : ∀ i, i ∈ s ↔ b ≤ a i) (t : ↥s → Fin n) (ht : Function.Injective t) :
    (∑ i, a (t i)) + (∑ i, max (b - a (t i)) 0) ≤ mass s a := by
  let P := fun i => max (a i - b) 0
  have h₁ : ∑ i, P (t i) ≤ ∑ i, P i := by
    rw [← Finset.sum_image (s:=Finset.univ) (f:=P) ht.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => le_max_right _ _)
  have h₂ : ∑ i, P i = ∑ i : ↥s, (a i - b) := by
    have hr : ∑ i, P i = ∑ i ∈ s, P i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact max_eq_right (sub_nonpos.mpr (le_of_not_ge (fun h => hi ((hs i).mpr h))))
    rw [hr,← Finset.sum_attach]
    exact Finset.sum_congr rfl fun i _ => max_eq_left (sub_nonneg.mpr ((hs i).mp i.property))
  rw [h₂,Finset.sum_sub_distrib] at h₁
  rw [←Finset.sum_add_distrib]
  have e : (∑ i, (a (t i) + max (b - a (t i)) 0)) =
      (∑ i, P (t i)) + (∑ _i : ↥s, b) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold P
    omega
  rw [e]
  exact le_sub_iff_add_le.mp h₁

theorem peak_cut (a : Fin n → ℤ) (b : ℤ) (s : Finset (Fin n))
    (hs : ∀ i, i ∈ s ↔ b ≤ a i) :
    peak s a = mass s a := by
  refine le_antisymm (peak_le s a _ (fun t ht => ?_)) (mass_le_peak _ _)
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => le_max_right _ _))).trans
    (mass_le_cut a b s hs t ht)

theorem mass_gap (a : Fin n → ℤ) (b : ℤ) (s : Finset (Fin n))
    (hs : ∀ i, i ∈ s ↔ b ≤ a i) (t : ↥s → Fin n) (ht : Function.Injective t)
    (j : ↥s) : (∑ i, a (t i)) + (b - a (t j)) ≤ mass s a := by
  refine le_trans ?_ (mass_le_cut a b s hs t ht)
  apply add_le_add le_rfl
  exact (le_max_left _ _).trans (Finset.single_le_sum (f:=fun i => max (b - a (t i)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ j))

theorem cut_of_peak (a : Fin n → ℤ) (b : ℤ) (s : Finset (Fin n))
    (hs : ∀ i, i ∈ s ↔ b ≤ a i) (t : ↥s → Fin n) (ht : Function.Injective t)
    (he : peak s a = ∑ i, a (t i)) : ∀ j, t j ∈ s := by
  intro j
  rw [hs,←sub_nonpos]
  have h := mass_gap a b s hs t ht j
  rw [←he,peak_cut a b s hs] at h
  omega

theorem peak_univ (a : Fin n → ℤ) :
    peak Finset.univ a = ∑ i, a i := by
  obtain ⟨b,hb⟩ := (Set.finite_range a).bddBelow
  rw [peak_cut a b _ (fun i => iff_of_true (Finset.mem_univ i) (hb (Set.mem_range_self i))),
    mass_eq_sum]

theorem peak_singleton (a : Fin n → ℤ) (i j : Fin n) :
    a j ≤ peak {i} a := by
  let t := fun _ : ↥({i} : Finset (Fin n)) => j
  have h : Function.Injective t := by
    intro x y _
    exact Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
  simpa [t] using le_peak {i} a h

theorem exists_peak_strict (a : Fin n → ℤ) (ha : a ≠ 0) (hs : ∑ i, a i = 0) :
    ∃ s, mass s a < peak s a := by
  by_contra! h
  apply ha
  ext i
  have ec (j : Fin n) : a j ≤ a i := by
    have e := (peak_singleton a i j).trans (h {i})
    simpa [mass_eq_sum] using e
  have hc (j : Fin n) : a i ≤ a j := by
    have e := (peak_singleton a j i).trans (h {j})
    simpa [mass_eq_sum] using e
  have he : ∑ j, a j = ∑ _j : Fin n, a i :=
    Finset.sum_congr rfl fun j _ => le_antisymm (ec j) (hc j)
  rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)))

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open scoped Classical
variable {V : Type}

def Tame (p : V → ℤ) (T : Set V) :=
  (∀ x ∈ T, {y ∈ T | p x < p y}.Finite) ∨ (∀ b : ℤ, {y ∈ T | p y ≤ b}.Finite)

theorem Tame.subset {p : V → ℤ} {T S : Set V} (h : Tame p S) (hT : T ⊆ S) : Tame p T := by
  rcases h with h|h
  · exact Or.inl fun x hx => (h x (hT hx)).subset (fun _ hy => ⟨hT hy.1,hy.2⟩)
  · exact Or.inr fun b => (h b).subset (fun _ hy => ⟨hT hy.1,hy.2⟩)

theorem thin_one (p : V → ℤ) (S : Set V) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ Tame p T := by
  by_cases hr : ∀ b, {y ∈ S | p y ≤ b}.Finite
  · exact ⟨S,Set.Subset.rfl,hS,Or.inr hr⟩
  push Not at hr
  obtain ⟨b,hb⟩ := hr
  by_cases h : ∀ c, {y ∈ S | p y = c}.Finite
  · refine ⟨{y ∈ S | p y ≤ b},fun _ hy => hy.1,hb,Or.inl ?_⟩
    intro x _
    exact ((Set.finite_Icc (p x) b).biUnion (fun c _ => h c)).subset fun y hy =>
      Set.mem_biUnion ⟨hy.2.le,hy.1.2⟩ ⟨hy.1.1,rfl⟩
  push Not at h
  obtain ⟨c,hc⟩ := h
  refine ⟨{y ∈ S | p y = c},fun _ hy => hy.1,hc,Or.inl ?_⟩
  intro x hx
  refine Set.finite_empty.subset (fun y hy => ?_)
  exact False.elim (hy.2.ne (hx.2.trans hy.1.2.symm))

theorem thin_set (P : Set (V → ℤ)) (hP : P.Finite) (S : Set V) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ p ∈ P, Tame p T := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨S,Set.Subset.rfl,hS,by simp⟩
  | @insert p P _ _ ih =>
    obtain ⟨T,ht,hi,h⟩ := ih
    obtain ⟨U,hu,hj,hm⟩ := thin_one p T hi
    refine ⟨U,hu.trans ht,hj,fun q hq => ?_⟩
    rcases Set.mem_insert_iff.mp hq with rfl|hq
    · exact hm
    · exact (h q hq).subset hu

variable [AddCommGroup V]

theorem thin_gaps (P : Set (V → ℤ)) (hP : P.Finite)
    (hL : ∀ p ∈ P, ∀ x y, p (x - y) = p x - p y) (cost : V → ℤ)
    (S : Set V) (hs : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) :
    ∃ T : Finset V, ∀ a ∈ S, a ∉ T →
      ∃ d ∈ S, d ≠ 0 ∧ ∀ p ∈ P, 0 < p d → cost d < p a := by
  let C := {a ∈ S | ¬ ∃ d ∈ S, d ≠ 0 ∧ ∀ p ∈ P, 0 < p d → cost d < p a}
  suffices h : C.Finite from ⟨h.toFinset,fun a ha hb => by_contradiction fun he =>
    hb (h.mem_toFinset.mpr ⟨ha,he⟩)⟩
  by_contra hinf
  obtain ⟨T,hT,hi,ht⟩ := thin_set P hP C hinf
  obtain ⟨x,hx⟩ := hi.nonempty
  let B := {p ∈ P | ∀ z ∈ T, {y ∈ T | p z < p y}.Finite}
  have bFin : B.Finite := hP.subset fun _ h => h.1
  obtain ⟨y,hy,hy'⟩ := ((hi.sdiff (Set.finite_singleton x)).sdiff
    (bFin.biUnion (fun _ hp => hp.2 x hx))).nonempty
  let d := y - x
  have hd : d ∈ S := hs y (hT hy.1).1 x (hT hx).1
  have hn : d ≠ 0 := sub_ne_zero.mpr hy.2
  let A := {p ∈ P | 0 < p d}
  have aFin : A.Finite := hP.subset fun _ h => h.1
  have hh : ∀ p ∈ A, {z ∈ T | p z ≤ cost d}.Finite := by
    intro p hp
    rcases ht p hp.1 with h|h
    · have e := hp.2
      rw [show d = y - x from rfl,hL p hp.1] at e
      exact False.elim (hy' (Set.mem_biUnion (show p ∈ B from ⟨hp.1,h⟩) ⟨hy.1,sub_pos.mp e⟩))
    · exact h _
  obtain ⟨z,hz,hz'⟩ := (hi.sdiff (aFin.biUnion hh)).nonempty
  exact (hT hz).2 ⟨d,hd,hn,fun p hp hp' => lt_of_not_ge fun e =>
    hz' (Set.mem_biUnion (show p ∈ A from ⟨hp,hp'⟩) ⟨hz,e⟩)⟩

variable {n : ℕ}

def Aligned (M D : ℤ) (a d : Fin n → ℤ) : Prop :=
  d ≠ 0 ∧
  (0 < ∑ i, d i → M + |∑ i, d i| * D < ∑ i, a i) ∧
  ((∑ i, d i) < 0 → M + |∑ i, d i| * D < -(∑ i, a i)) ∧
  ∀ (s : Finset (Fin n)) (u t : ↥s → Fin n), (∑ i, d (t i)) < ∑ i, d (u i) →
    2*M + (peak s d + peak s (-d))*D < (∑ i, a (u i)) - ∑ i, a (t i)

theorem exists_aligned (M D : ℤ) (S : Set (Fin n → ℤ))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) :
    ∃ T : Finset (Fin n → ℤ), ∀ a ∈ S, a ∉ T → ∃ d ∈ S, Aligned M D a d := by
  let B := fun (d : Fin n → ℤ) (s : Finset (Fin n)) => 2*M + (peak s d + peak s (-d))*D
  have hb (d : Fin n → ℤ) : ∃ c : ℤ, ∀ s, B d s ≤ c := by
    obtain ⟨c,hc⟩ := (Set.finite_range (B d)).bddAbove
    exact ⟨c,fun s => hc (Set.mem_range_self _)⟩
  choose c hc using hb
  let cost := fun d : Fin n → ℤ => max (M + |∑ i, d i| * D) (c d)
  let f := fun z : (Σ s : Finset (Fin n), (↥s → Fin n) × (↥s → Fin n)) =>
    fun x : Fin n → ℤ => (∑ i, x (z.2.1 i)) - ∑ i, x (z.2.2 i)
  let t := fun x : Fin n → ℤ => ∑ i, x i
  let P := insert t (insert (-t) (Set.range f))
  have hp := ((Set.finite_range f).insert (-t)).insert t
  have hl (p) (h : p ∈ P) (x y) : p (x-y) = p x - p y := by
    rcases h with rfl|rfl|⟨z,rfl⟩
    · simp [t,Finset.sum_sub_distrib]
    · simp [t,Finset.sum_sub_distrib]; ring
    · simp only [f,Pi.sub_apply,Finset.sum_sub_distrib]; ring
  obtain ⟨T,hT⟩ := thin_gaps P hp hl cost S hs
  refine ⟨T,fun a ha h => ?_⟩
  obtain ⟨d,hd,hn,he⟩ := hT a ha h
  refine ⟨d,hd,hn,fun h₁ => (le_max_left _ _).trans_lt
    (he t (Set.mem_insert _ _) h₁),fun h₂ => (le_max_left _ _).trans_lt
    (he (-t) (by simp [P]) (neg_pos.mpr h₂)),?_⟩
  intro s u r h₃
  have hm : f ⟨s,u,r⟩ ∈ P := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self _))
  exact ((hc d s).trans (le_max_right _ _)).trans_lt (he _ hm (sub_pos.mpr h₃))

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

abbrev Profile (n : ℕ) := Finset (Fin n) → ℤ

def profile (x : Family F n) : Profile n := fun s =>
  sSup ((fun Y : Matrix ↥s (Fin n) F => height k Y x) '' {Y | Full Y})

def Fits (M : ℤ) (x : Family F n) (a : Fin n → ℤ) :=
  ∀ (s : Finset (Fin n)), peak s a - M ≤ profile k x s ∧
    ∀ (Y : Matrix ↥s (Fin n) F) (t : ↥s → Fin n), minor Y t ≠ 0 →
      height k Y x ≤ M + ∑ i, a (t i)

theorem profile_rational (x : Family F n) (T : MatGroup n F) :
    profile k ((fun v => atLocal v T)*x) = profile k x := by
  ext s
  unfold profile
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨Y,hY,rfl⟩
    exact ⟨Y*T.val,Full.right hY T,height_right k Y x T⟩
  · rintro _ ⟨Y,hY,rfl⟩
    refine ⟨Y*T.inv,Full.right hY T⁻¹,?_⟩
    dsimp only
    rw [←height_right k (Y*T.inv) x T,Matrix.mul_assoc,T.inv_val,Matrix.mul_one]

theorem profile_integral (x y : Family F n)
    (hy : ∀ v, y v ∈ integralGL (LocalIntegers v) n) :
    profile k (x*y) = profile k x := by
  ext s
  unfold profile
  congr 1
  apply Set.image_congr
  intro Y hY
  apply finsum_congr
  intro v
  have he : entry Y (x*y) v = entry Y x v * (y v).val := by
    simp only [entry,Pi.mul_apply,Units.val_mul,Matrix.mul_assoc]
  rw [vall,he,mn_integral k (Full.entry hY _ _) (hy v)]
  rfl

variable [AlgebraicCurve.IsCurveOver k F]
variable {x : Family F n}

theorem height_bdd (hx : Almost x) (s : Finset (Fin n)) :
    BddAbove ((fun Y : Matrix ↥s (Fin n) F => height k Y x) '' {Y | Full Y}) := by
  obtain ⟨C,hC⟩ := height_bound k x hx ↥s
  refine ⟨C,?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact (hC _ hY).trans (add_le_of_nonpos_right (height_one_nonpos k _ hY))

theorem profile_attained (hx : Almost x) (s : Finset (Fin n)) :
    ∃ Y : Matrix ↥s (Fin n) F, Full Y ∧ profile k x s = height k Y x := by
  have h : ((fun Y : Matrix ↥s (Fin n) F => height k Y x) '' {Y | Full Y}).Nonempty :=
    ⟨_,rows F (idx s),rows_full _ Subtype.val_injective,rfl⟩
  obtain ⟨Y,hY,e⟩ := Int.csSup_mem h (height_bdd k hx s)
  exact ⟨Y,hY,e.symm⟩

theorem le_profile (hx : Almost x) (s : Finset (Fin n)) {Y : Matrix ↥s (Fin n) F}
    (hY : Full Y) : height k Y x ≤ profile k x s :=
  le_csSup (height_bdd k hx s) ⟨Y,hY,rfl⟩

theorem Fits.top_le {M : ℤ} {a : Fin n → ℤ} (h : Fits k M x a) (hx : Almost x)
    (s : Finset (Fin n)) : profile k x s ≤ M + peak s a := by
  obtain ⟨Y,hY,e⟩ := profile_attained k hx s
  obtain ⟨t,ht⟩ := hY
  rw [e]
  exact ((h s).2 Y t ht).trans (add_le_add_right (le_peak s a (minor_injective ht)) _)

def slope (w : Place F) (u : Fin n → Fˣ) : Fin n → ℤ :=
  fun i => (Order.curve w k).ord (u i).val * (Order.curve w k).deg

theorem fits_compact (C : Finset (Family F n)) (hC : ∀ c ∈ C, Almost c) :
    ∃ M : ℤ, ∀ c ∈ C, ∀ w (u : Fin n → Fˣ), Fits k M (scaled w u * c) (slope k w u) := by
  let B := fun j : ↥C × Finset (Fin n) =>
    (height_shift k j.1.val (hC _ j.1.property) ↥j.2).choose
  let E := fun j : ↥C × Finset (Fin n) =>
    (height_shift k j.1.val⁻¹ (hC _ j.1.property).inv ↥j.2).choose
  obtain ⟨M,hM⟩ := ((Set.finite_range B).union (Set.finite_range E)).bddAbove
  refine ⟨M,fun c hc w u s => ?_⟩
  have hb : B (⟨c,hc⟩,s) ≤ M := hM (Or.inl (Set.mem_range_self _))
  have he : E (⟨c,hc⟩,s) ≤ M := hM (Or.inr (Set.mem_range_self _))
  have hx := almost_scaled w u
  have hi := hx.mul (hC c hc)
  constructor
  · obtain ⟨t,ht,e⟩ := peak_attained s (slope k w u)
    have hy := rows_full (R:=F) t ht
    have h := (height_shift k c⁻¹ (hC c hc).inv ↥s).choose_spec _ _ hy hi
    rw [mul_inv_cancel_right,height_rows_scaled k w u t ht,Finset.sum_mul] at h
    rw [e]
    apply le_trans _ (le_profile k hi s hy)
    unfold E at he
    dsimp only [slope] at *
    omega
  · intro Y t ht
    have h := (height_shift k c (hC c hc) ↥s).choose_spec Y _ ⟨t,ht⟩ hx
    have ha := height_scaled_le k Y w u t ht
    rw [Finset.sum_mul] at ha
    exact h.trans (add_le_add hb ha)

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

theorem of_cut {s : Finset (Fin n)} (Y : Matrix ↥s (Fin n) F) (hY : Full Y)
    (h : ∀ t, minor Y t ≠ 0 → ∀ j, t j ∈ s) :
    ∃ A : Matrix ↥s ↥s F, A.det ≠ 0 ∧ Y = A * rows F (idx s) := by
  let A := Y.submatrix id (idx s)
  have hA : A.det ≠ 0 := by
    obtain ⟨u,hu⟩ := hY
    obtain ⟨σ,rfl⟩ := exists_perm (t:=idx s) (minor_injective hu) fun j => ⟨⟨_,h u hu j⟩,rfl⟩
    rw [minor_perm] at hu
    exact (mul_ne_zero_iff.mp hu).2
  refine ⟨A,hA,?_⟩
  ext i j
  by_cases hj : j ∈ s
  · have ee : ∀ r : ↥s, idx s r = j ↔ r = ⟨j,hj⟩ := fun r => ⟨fun h => Subtype.ext h,fun h => by rw [h]⟩
    simp [Matrix.mul_apply,rows_apply,ee,A,idx]
  have e : A.cramer (Y.col j) = 0 := by
    ext r
    rw [Matrix.cramer_apply]
    let t := Function.update (idx s) r j
    have ee : A.updateCol r (Y.col j) = Y.submatrix id t := by
      ext a b
      by_cases hh : b = r <;> simp [A,t,hh]
    rw [ee]
    exact by_contradiction fun hh => hj (by simpa [t] using h t hh r)
  have he := Matrix.mulVec_cramer A (Y.col j)
  rw [e,Matrix.mulVec_zero] at he
  have hz : Y.col j = 0 := (smul_eq_zero.mp he.symm).resolve_left hA
  have ee : ∀ r : ↥s, idx s r ≠ j := fun r h => hj (h ▸ r.property)
  rw [show Y i j = 0 from congrFun hz i,Matrix.mul_apply]
  simp [rows_apply,ee]

section Integral

variable {v : Place F}

theorem integral_det (A : Matrix (Fin n) (Fin n) (LocalField v))
    (hA : ∀ i j, A i j ∈ LocalIntegers v) : A.det ∈ LocalIntegers v := by
  rw [Matrix.det_apply]
  exact (LocalIntegers v).sum_mem fun σ _ => (LocalIntegers v).zsmul_mem
    ((LocalIntegers v).prod_mem fun i _ => hA _ _) _

theorem integral_adjugate (A : Matrix (Fin n) (Fin n) (LocalField v))
    (hA : ∀ i j, A i j ∈ LocalIntegers v) :
    ∀ i j, A.adjugate i j ∈ LocalIntegers v := by
  let B : Matrix (Fin n) (Fin n) (LocalIntegers v) := Matrix.of (fun i j => ⟨A i j,hA i j⟩)
  have e : (LocalIntegers v).subtype.mapMatrix B = A := rfl
  rw [←e,←RingHom.map_adjugate]
  exact fun i j => (B.adjugate i j).property

theorem integral_conj {B : MatGroup n (LocalField v)}
    (hB : B ∈ integralGL (LocalIntegers v) n) (T : MatGroup n (LocalField v))
    (h : ∀ i j, (T⁻¹*B*T).val i j ∈ LocalIntegers v) :
    T⁻¹*B*T ∈ integralGL (LocalIntegers v) n := by
  let A := T⁻¹*B*T
  have he : A.inv = B.inv.det • A.val.adjugate := by
    have hd : A.val.det = B.val.det := by
      change (T.inv * B.val * T.val).det = _
      rw [Matrix.det_mul,Matrix.det_mul,mul_comm T.inv.det,mul_assoc,←Matrix.det_mul,
        T.inv_val,Matrix.det_one,mul_one]
    have hm := congrArg Matrix.det B.inv_val
    rw [Matrix.det_mul,Matrix.det_one] at hm
    have ha := Matrix.adjugate_mul A.val
    rw [hd] at ha
    calc
      A.inv = (1 : LocalField v) • A.inv := (one_smul _ _).symm
      _ = B.inv.det • (B.val.det • A.inv) := by rw [←mul_smul,hm]
      _ = B.inv.det • A.val.adjugate := by
        rw [←Matrix.one_mul A.inv,← Matrix.smul_mul,←ha,Matrix.mul_assoc,
          A.val_inv,Matrix.mul_one]
  refine ⟨h,fun i j => ?_⟩
  change A.inv i j ∈ LocalIntegers v
  rw [he,Matrix.smul_apply]
  exact mul_mem (integral_det _ hB.2) (integral_adjugate A.val h i j)

end Integral

variable {v : Place F}

theorem test_col {B : MatGroup n (LocalField v)}
    (hB : B ∈ integralGL (LocalIntegers v) n)
    (s : Finset (Fin n)) (i : ↥s) (j : Fin n) :
    ∃ V : Matrix (Fin n) ↥s (LocalField v),
      (rows (LocalField v) (idx s) * B.val * V).det = B.val i j ∧
      (∀ a b, V a b ∈ LocalIntegers v) ∧
      (∀ t : ↥s → Fin n, (∏ b, V (t b) b) ≠ 0 → t i = j) := by
  let Z := B.inv.submatrix id (idx s)
  let V := Z.updateCol i (Pi.single j 1)
  refine ⟨V,?_,?_,?_⟩
  · let X := rows (LocalField v) (idx s) * B.val
    have e : X * Z = 1 := by
      unfold X Z
      rw [rows_mul,←Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,B.val_inv]
      ext a b
      simp [Matrix.one_apply,idx]
    change (X * (Z.updateCol i _)).det = _
    rw [Matrix.mul_updateCol,e,←Matrix.cramer_apply,Matrix.cramer_one,Matrix.mulVec_single]
    simp [X,rows_mul,idx]
  · intro a b
    unfold V
    rw [Matrix.updateCol_apply]
    split
    · by_cases h : a = j <;> simp [h]
    · exact hB.2 _ _
  · intro t ht
    by_contra hh
    exact ht (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [V,hh]))

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {v : Place F}

def DiagAt (v : Place F) (T : MatGroup n (LocalField v)) (d : Fin n → ℤ) : Prop :=
  ∃ z : Fin n → (LocalField v)ˣ, T.val = Matrix.diagonal (fun i => (z i).val) ∧
    ∀ i, vo k v (z i).val = d i

theorem vo_inv (z : (LocalField v)ˣ) : vo k v z.inv = -vo k v z.val := by
  change vo k v (z⁻¹).val = _
  rw [vo_unit,vo_unit,map_inv,toAdd_inv]

variable {T : MatGroup n (LocalField v)} {d : Fin n → ℤ}
variable {k}

theorem DiagAt.inv (h : DiagAt k v T d) : DiagAt k v T⁻¹ (-d) := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨fun i => (z i)⁻¹,?_,fun i => (vo_inv k _).trans (congrArg Neg.neg (he i))⟩
  let D := Matrix.diagonal fun i => (z i).inv
  have hD : T.val * D = 1 := by
    rw [hz,Matrix.diagonal_mul_diagonal]
    simp
  change T.inv = D
  rw [←Matrix.one_mul D,←T.inv_val,Matrix.mul_assoc,hD,Matrix.mul_one]

theorem DiagAt.shift_minor {Y : Matrix I (Fin n) (LocalField v)}
    (h : DiagAt k v T d) {t : I → Fin n} (ht : EisFlag.minor Y t ≠ 0) :
    EisFlag.minor (Y*T.val) t ≠ 0 ∧
    vo k v (EisFlag.minor (Y*T.val) t) = (∑ i, d (t i)) + vo k v (EisFlag.minor Y t) := by
  obtain ⟨z,hz,he⟩ := h
  rw [hz,minor_diag]
  have hn : (∏ i, (z (t i)).val) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (z _).ne_zero
  refine ⟨mul_ne_zero hn ht,?_⟩
  rw [vo_mul k hn ht,vo_prod k _ (fun i => (z _).ne_zero)]
  simp_rw [he]

theorem DiagAt.mn_le {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) (LocalField v)}
    (h : DiagAt k v T d) (hY : Full Y) :
    mn k v (Y*T.val) ≤ mn k v Y + peak s d := by
  obtain ⟨t,ht,e⟩ := mn_attained k hY
  obtain ⟨hu,hv⟩ := h.shift_minor ht
  have hh := EisFlag.mn_le k hu
  rw [hv,←e,add_comm] at hh
  exact hh.trans (add_le_add_right (le_peak _ _ (minor_injective ht)) _)

theorem DiagAt.mn_sub {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) (LocalField v)}
    (h : DiagAt k v T d) (hY : Full Y)
    (hs : ∀ t, minor Y t ≠ 0 → peak s d = ∑ i, d (t i)) :
    mn k v (Y*T.inv) ≤ mn k v Y - peak s d := by
  obtain ⟨t,ht,e⟩ := mn_attained k hY
  obtain ⟨hu,hv⟩ := h.inv.shift_minor ht
  have hh := EisFlag.mn_le k hu
  rw [hv,←e] at hh
  simp only [Pi.neg_apply,Finset.sum_neg_distrib] at hh
  rwa [hs t ht,sub_eq_add_neg,add_comm]

theorem DiagAt.mn_double {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) (LocalField v)}
    (h : DiagAt k v T d) (hY : Full Y) {B C : MatGroup n (LocalField v)}
    (hB : B ∈ integralGL (LocalIntegers v) n) (hC : C ∈ integralGL (LocalIntegers v) n) :
    mn k v (Y*(B*T*C).val) ≤ mn k v Y + peak s d := by
  rw [Units.val_mul,Units.val_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
    mn_integral k ((hY.right B).right T) hC]
  have hh := h.mn_le (hY.right B)
  rwa [mn_integral k hY hB] at hh

theorem DiagAt.entry_bound (h : DiagAt k v T d) {B : MatGroup n (LocalField v)}
    (hB : B ∈ integralGL (LocalIntegers v) n) (s : Finset (Fin n)) (i : ↥s)
    (hs : ∀ j, j ∈ s ↔ d i ≤ d j)
    (hm : mass s d ≤ mn k v (rows (LocalField v) (idx s) * B.val * T.val))
    (j : Fin n) (hij : B.val i j ≠ 0) :
    d i - d j ≤ vo k v (B.val i j) := by
  obtain ⟨V,hV,hi,he⟩ := test_col hB s i j
  let X := rows (LocalField v) (idx s) * B.val
  change (X*V).det = _ at hV
  rw [expand] at hV
  rw [←hV] at hij ⊢
  apply vo_sum k _ _ hij
  intro t ht
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
  have hz := (vo_nonneg k hb).mpr ((LocalIntegers v).prod_mem (fun a _ => hi _ _))
  obtain ⟨hn,hq⟩ := h.shift_minor ha
  have hh := hm.trans (EisFlag.mn_le k hn)
  rw [hq] at hh
  have hg := mass_gap d (d i) s hs t (minor_injective ha) i
  rw [he t hb] at hg
  rw [vo_mul k ha hb]
  omega

theorem DiagAt.rigid (h : DiagAt k v T d) {B C : MatGroup n (LocalField v)}
    (hB : B ∈ integralGL (LocalIntegers v) n) (hC : C ∈ integralGL (LocalIntegers v) n)
    (hm : ∀ (s : Finset (Fin n)) (b : ℤ), (∀ i, i ∈ s ↔ b ≤ d i) →
      peak s d ≤ mn k v (rows (LocalField v) (idx s) * (B*T*C).val)) :
    T⁻¹*(B*T*C) ∈ integralGL (LocalIntegers v) n := by
  rw [←mul_assoc,←mul_assoc]
  refine Subgroup.mul_mem _ (integral_conj hB T ?_) hC
  intro i j
  let s := Finset.univ.filter (fun a => d i ≤ d a)
  have hs (a : Fin n) : a ∈ s ↔ d i ≤ d a := by simp [s]
  let e : ↥s := ⟨i,(hs i).mpr le_rfl⟩
  have hh := hm s (d i) hs
  have hy := rows_full (R:=LocalField v) (idx s) Subtype.val_injective
  rw [Units.val_mul,Units.val_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
    mn_integral k ((hy.right B).right T) hC,peak_cut d (d i) s hs] at hh
  have hb := h.entry_bound hB s e hs hh j
  obtain ⟨z,hz,he⟩ := h
  have ht : T.inv = Matrix.diagonal (fun i => (z i).inv) := by
    let D := Matrix.diagonal fun i => (z i).inv
    have hD : T.val * D = 1 := by rw [hz,Matrix.diagonal_mul_diagonal]; simp
    change T.inv = D
    rw [←Matrix.one_mul D,←T.inv_val,Matrix.mul_assoc,hD,Matrix.mul_one]
  change (T.inv * B.val * T.val) i j ∈ LocalIntegers v
  rw [ht,hz,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h0 : B.val i j = 0
  · rw [h0,mul_zero,zero_mul]; exact zero_mem _
  have hn : (z i).inv ≠ 0 := ((z i)⁻¹).ne_zero
  rw [←vo_nonneg k (mul_ne_zero (mul_ne_zero hn h0) (z j).ne_zero),
    vo_mul k (mul_ne_zero hn h0) (z j).ne_zero,vo_mul k hn h0,vo_inv,he,he]
  change B.val i j ≠ 0 → d i - d j ≤ vo k v (B.val i j) at hb
  specialize hb h0
  omega

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {v : Place F}

def Move (v : Place F) (x y : Family F n) (T : MatGroup n (LocalField v)) : Prop :=
  (∀ u, u ≠ v → y u = x u) ∧ y v = x v * T

variable {x y z : Family F n} {T B C : MatGroup n (LocalField v)} {d : Fin n → ℤ}
variable {k}

omit [Fintype I] [DecidableEq I] in
theorem Move.entry (h : Move v x y T) (Y : Matrix I (Fin n) F) :
    EisFlag.entry Y y v = EisFlag.entry Y x v * T.val := by
  rw [EisFlag.entry,EisFlag.entry,h.2,Units.val_mul,Matrix.mul_assoc]

theorem Move.inv (h : Move v x y T⁻¹) : Move v y x T := by
  refine ⟨fun u e => (h.1 u e).symm,?_⟩
  rw [h.2,inv_mul_cancel_right]

theorem Move.one (h : Move v x y T) (he : x v = 1) :
    y v = T := by rw [h.2,he,one_mul]

omit [Fintype I] [DecidableEq I] in
theorem Move.entry_one (he : x v = 1) (Y : Matrix I (Fin n) F) :
    EisFlag.entry Y x v = Y.map (embedLocal v) := by
  rw [EisFlag.entry,he,Units.val_one,Matrix.mul_one]

variable [AlgebraicCurve.IsCurveOver k F]

theorem Move.bound (hx : Almost x) {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) F}
    (hY : Full Y) (h : Move v x y T) (p : ℤ)
    (hp : mn k v (EisFlag.entry Y x v * T.val) ≤ mn k v (EisFlag.entry Y x v) + p) :
    height k Y y ≤ height k Y x + p * (Order.curve v k).deg := by
  rw [height_change k _ _ _ hY hx v h.1]
  gcongr
  rw [vall,vall,h.entry]
  omega

theorem Move.diag_bound (hx : Almost x) {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) F}
    (hY : Full Y) (h : Move v x y T) (ht : DiagAt k v T d) :
    height k Y y ≤ height k Y x + peak s d * (Order.curve v k).deg :=
  h.bound hx hY _ (ht.mn_le (hY.entry x v))

theorem Move.double_bound (hx : Almost x) {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) F}
    (hY : Full Y) (h : Move v x y (B*T*C)) (ht : DiagAt k v T d)
    (hB : B ∈ integralGL (LocalIntegers v) n) (hC : C ∈ integralGL (LocalIntegers v) n) :
    height k Y y ≤ height k Y x + peak s d * (Order.curve v k).deg :=
  h.bound hx hY _ (ht.mn_double (hY.entry x v) hB hC)

theorem Move.double_lower (hy : Almost y) {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) F}
    (hY : Full Y) (h : Move v x y (B*T*C)) (ht : DiagAt k v T d)
    (hB : B ∈ integralGL (LocalIntegers v) n) (hC : C ∈ integralGL (LocalIntegers v) n) :
    height k Y x ≤ height k Y y + peak s (-d) * (Order.curve v k).deg := by
  have hi : Move v y x (C⁻¹*T⁻¹*B⁻¹) := by
    rw [mul_assoc,←mul_inv_rev,←mul_inv_rev]
    exact ⟨fun u hu => (h.1 u hu).symm,by rw [h.2,mul_inv_cancel_right]⟩
  exact hi.double_bound hy hY ht.inv (Subgroup.inv_mem _ hC) (Subgroup.inv_mem _ hB)

theorem Move.lower (hy : Almost y) (h : Move v x y T⁻¹) (ht : DiagAt k v T d)
    (hx : Almost x) (s : Finset (Fin n)) :
    profile k x s ≤ profile k y s + peak s d * (Order.curve v k).deg := by
  obtain ⟨Y,hY,e⟩ := profile_attained k hx s
  rw [e]
  exact (h.inv.diag_bound hy hY ht).trans (add_le_add_left (le_profile k hy s hY) _)

variable {M : ℤ} {a : Fin n → ℤ}

theorem Move.attaining (hx : Almost x) (hy : Almost y)
    (h : Move v x y T⁻¹) (ht : DiagAt k v T d)
    (hf : Fits k M x a) (ha : Aligned M (Order.curve v k).deg a d)
    {s : Finset (Fin n)} {Y : Matrix ↥s (Fin n) F}
    (hY : Full Y) (hE : profile k y s = height k Y y) :
    ∀ t, minor Y t ≠ 0 → peak s d = ∑ i, d (t i) := by
  intro t ht'
  obtain ⟨u,hu,e⟩ := peak_attained s d
  apply le_antisymm _ (le_peak s d (minor_injective ht'))
  by_contra! hh
  have hg := ha.2.2.2 s u t (e ▸ hh)
  rw [add_mul] at hg
  have h₁ := h.lower hy ht hx s
  have h₂ := le_peak s a hu
  have h₃ := (hf s).1
  have h₄ := (hf s).2 Y t ht'
  have h₅ := h.diag_bound hx hY ht.inv
  omega

theorem Move.exact (hx : Almost x) (hy : Almost y) (he : x v = 1)
    (h : Move v x y T⁻¹) (ht : DiagAt k v T d)
    (hf : Fits k M x a) (ha : Aligned M (Order.curve v k).deg a d)
    (s : Finset (Fin n)) :
    profile k y s = profile k x s - peak s d * (Order.curve v k).deg := by
  refine le_antisymm ?_ (sub_le_iff_le_add.mpr (h.lower hy ht hx s))
  obtain ⟨Y,hY,e⟩ := profile_attained k hy s
  have hh := h.attaining hx hy ht hf ha hY e
  have hm := ht.mn_sub (hY.entry x v) (by
    rw [Move.entry_one he]
    intro t ht'
    rw [minor_map] at ht'
    exact hh t ((map_ne_zero _).mp ht'))
  rw [sub_eq_add_neg] at hm
  have hd := h.bound hx hY _ hm
  rw [neg_mul,←sub_eq_add_neg] at hd
  rw [e]
  exact hd.trans (sub_le_sub (le_profile k hx s hY) le_rfl)

theorem Move.after (hx : Almost x) (hy : Almost y) (hz : Almost z) (he : x v = 1)
    (h : Move v x y T⁻¹) (ht : DiagAt k v T d)
    (hf : Fits k M x a) (ha : Aligned M (Order.curve v k).deg a d)
    (h' : Move v y z (B*T*C))
    (hB : B ∈ integralGL (LocalIntegers v) n) (hC : C ∈ integralGL (LocalIntegers v) n) :
    profile k z ≤ profile k x ∧
      profile k z Finset.univ = profile k x Finset.univ := by
  have hb (s : Finset (Fin n)) : profile k z s ≤ profile k x s := by
    obtain ⟨Y,hY,e⟩ := profile_attained k hz s
    have hi := le_profile k hy s hY
    have h₁ := h.exact hx hy he ht hf ha s
    have h₂ := h'.double_bound hy hY ht hB hC
    omega
  refine ⟨hb,le_antisymm (hb _) ?_⟩
  obtain ⟨Y,hY,e⟩ := profile_attained k hy Finset.univ
  have hi := le_profile k hz Finset.univ hY
  have h₁ := h.exact hx hy he ht hf ha Finset.univ
  have h₂ := h'.double_lower hz hY ht hB hC
  simp only [peak_univ,Pi.neg_apply,Finset.sum_neg_distrib,neg_mul] at h₁ h₂
  omega

theorem Move.rigid_rows (hx : Almost x) (hy : Almost y) (hz : Almost z) (he : x v = 1)
    (h : Move v x y T⁻¹) (ht : DiagAt k v T d)
    (hf : Fits k M x a) (ha : Aligned M (Order.curve v k).deg a d)
    (h' : Move v y z (B*T*C))
    (hB : B ∈ integralGL (LocalIntegers v) n) (hC : C ∈ integralGL (LocalIntegers v) n)
    (hp : profile k z = profile k x)
    (s : Finset (Fin n)) (b : ℤ) (hs : ∀ i, i ∈ s ↔ b ≤ d i) :
    mn k v (EisFlag.entry (rows F (idx s)) y v * (B*T*C).val) =
      mn k v (EisFlag.entry (rows F (idx s)) y v) + peak s d := by
  obtain ⟨Y,hY,e⟩ := profile_attained k hz s
  have hi := le_profile k hy s hY
  have h₁ := h.exact hx hy he ht hf ha s
  have h₂ := h'.double_bound hy hY ht hB hC
  rw [hp] at e
  have hq : profile k y s = height k Y y := by omega
  have hh := h.attaining hx hy ht hf ha hY hq
  obtain ⟨A,hA,rfl⟩ := of_cut Y hY fun t hu =>
    cut_of_peak d b s hs t (minor_injective hu) (hh t hu)
  have hr := rows_full (R:=F) (idx s) Subtype.val_injective
  rw [height_left k _ z hr hz A hA,height_change k _ z y hr hy v h'.1] at e
  rw [height_left k _ y hr hy A hA] at hq
  rw [vall,vall,h'.entry] at e
  have hvr : (Order.curve v k).deg ≠ 0 := (Scalar.deg_pos _).ne'
  apply sub_eq_iff_eq_add'.mp
  apply mul_right_cancel₀ (show ((Order.curve v k).deg : ℤ) ≠ 0 by exact_mod_cast hvr)
  omega

omit [AlgebraicCurve.IsCurveOver k F] in
theorem mn_left (k : Type) [Field k] [Finite k] [Algebra k F]
    {Y : Matrix I (Fin n) (LocalField v)} (hY : Full Y)
    (A : Matrix I I (LocalField v)) (hA : A.det ≠ 0) :
    mn k v (A*Y) = vo k v A.det + mn k v Y := by
  obtain ⟨t,ht,e⟩ := mn_attained k hY
  have hn : minor (A*Y) t ≠ 0 := by rw [minor_left]; exact mul_ne_zero hA ht
  refine le_antisymm ((mn_le k hn).trans ?_) (le_mn k ⟨t,hn⟩ ?_)
  · rw [minor_left,vo_mul k hA ht,e]
  · intro r hr
    rw [minor_left] at hr ⊢
    have hb := (mul_ne_zero_iff.mp hr).2
    rw [vo_mul k hA hb]
    exact add_le_add_right (mn_le k hb) _

theorem Move.rigid (hx : Almost x) (hy : Almost y) (hz : Almost z) (he : x v = 1)
    (h : Move v x y T⁻¹) (ht : DiagAt k v T d)
    (hf : Fits k M x a) (ha : Aligned M (Order.curve v k).deg a d)
    (h' : Move v y z (B*T*C))
    (hB : B ∈ integralGL (LocalIntegers v) n) (hC : C ∈ integralGL (LocalIntegers v) n)
    (hp : profile k z = profile k x) :
    T⁻¹*(B*T*C) ∈ integralGL (LocalIntegers v) n := by
  apply ht.rigid hB hC
  intro s b hs
  have hm := h.rigid_rows hx hy hz he ht hf ha h' hB hC hp s b hs
  obtain ⟨u,hu,_⟩ := ht.inv
  let A := Matrix.diagonal (fun i : ↥s => (u i).val)
  have hA : A.det ≠ 0 := by
    unfold A
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (u i).ne_zero
  have ee : EisFlag.entry (rows F (idx s)) y v = A * rows (LocalField v) (idx s) := by
    rw [EisFlag.entry,h.one he,hu,map_rows]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,rows_apply]
    by_cases hij : idx s i = j
    · subst j; simp [idx]
    · rw [ite_eq_right hij,zero_mul,mul_zero]
  have hr := rows_full (R:=LocalField v) (idx s) Subtype.val_injective
  rw [ee,Matrix.mul_assoc,mn_left k (hr.right (B*T*C)) A hA,
    mn_left k hr A hA,mn_rows k v (idx s) Subtype.val_injective] at hm
  omega

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

def width (p : Profile n) (s : Finset (Fin n)) := p s + p sᶜ - p Finset.univ

def weight (p : Profile n) := ∑ s, width p s

def Descends (p q : Profile n) :=
  weight p < weight q ∨ (weight p ≤ weight q ∧ |p Finset.univ| < |q Finset.univ|)

theorem descends_of_le {p q : Profile n} (hp : p ≤ q) (he : p Finset.univ = q Finset.univ)
    (hn : p ≠ q) : Descends p q := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hn
  left
  apply Finset.sum_lt_sum
  · intro t _
    unfold width
    rw [he]
    exact sub_le_sub (add_le_add (hp t) (hp tᶜ)) le_rfl
  · refine ⟨s,Finset.mem_univ _,?_⟩
    unfold width
    rw [he]
    have h : p s ≤ q s := hp s
    have h' : p sᶜ ≤ q sᶜ := hp sᶜ
    omega

theorem descends_shift {p q : Profile n} {a d : Fin n → ℤ} {M D : ℤ}
    (hD : 0 < D) (ha : Aligned M D a d)
    (he : ∀ s, p s = q s - peak s d * D)
    (hl : (∑ i, a i) - M ≤ q Finset.univ) (hu : q Finset.univ ≤ M + ∑ i, a i) :
    Descends p q := by
  have hw (s : Finset (Fin n)) : width p s ≤ width q s := by
    have hs := add_le_add (mass_le_peak s d) (mass_le_peak sᶜ d)
    rw [mass_compl] at hs
    have hb := mul_le_mul_of_nonneg_right hs hD.le
    rw [add_mul] at hb
    simp only [width,he,peak_univ]
    omega
  by_cases h : ∑ i, d i = 0
  · obtain ⟨s,hs⟩ := exists_peak_strict d ha.1 h
    left
    apply Finset.sum_lt_sum (fun t _ => hw t)
    refine ⟨s,Finset.mem_univ _,?_⟩
    have h' := add_lt_add_of_lt_of_le hs (mass_le_peak sᶜ d)
    rw [mass_compl] at h'
    have hb := mul_lt_mul_of_pos_right h' hD
    rw [add_mul] at hb
    simp only [width,he,peak_univ]
    omega
  refine Or.inr ⟨Finset.sum_le_sum fun t _ => hw t,?_⟩
  rw [he,peak_univ]
  rcases lt_or_gt_of_ne h with h|h
  · have hg := ha.2.2.1 h
    rw [abs_of_neg h,neg_mul] at hg
    have h' := mul_neg_of_neg_of_pos h hD
    rw [abs_of_neg (by omega : q Finset.univ - (∑ i, d i) * D < 0),
      abs_of_neg (by omega : q Finset.univ < 0)]
    omega
  · have hg := ha.2.1 h
    rw [abs_of_pos h] at hg
    have h' := mul_pos h hD
    rw [abs_of_pos (by omega : 0 < q Finset.univ - (∑ i, d i) * D),
      abs_of_pos (by omega : 0 < q Finset.univ)]
    omega

variable [AlgebraicCurve.IsCurveOver k F]
variable {k} {x : Family F n} {M : ℤ} {a : Fin n → ℤ}

theorem Fits.weight_lower (hf : Fits k M x a) (hx : Almost x) :
    (∑ _s : Finset (Fin n), -(3*M)) ≤ weight (profile k x) := by
  apply Finset.sum_le_sum
  intro s _
  have h₁ := (mass_le_peak s a)
  have h₂ := (mass_le_peak sᶜ a)
  have h₃ := (hf s).1
  have h₄ := (hf sᶜ).1
  have h₅ := hf.top_le k hx Finset.univ
  rw [peak_univ] at h₅
  have h₆ := mass_compl s a
  unfold width
  omega

theorem Move.descends {y : Family F n} {v : Place F} {T : MatGroup n (LocalField v)}
    {d : Fin n → ℤ} (hx : Almost x) (hy : Almost y) (he : x v = 1)
    (h : Move v x y T⁻¹) (ht : DiagAt k v T d)
    (hf : Fits k M x a) (ha : Aligned M (Order.curve v k).deg a d) :
    Descends (profile k y) (profile k x) := by
  apply descends_shift (by exact_mod_cast Scalar.deg_pos (Order.curve v k)) ha
    (h.exact hx hy he ht hf ha)
  · rw [←peak_univ]
    exact (hf _).1
  · rw [←peak_univ]
    exact hf.top_le k hx _

theorem minimal {A : Type} (p : A → Profile n) (S : Set A)
    (hS : S.Nonempty) (hb : ∃ M, ∀ x ∈ S, M ≤ weight (p x)) :
    ∃ x ∈ S, ∀ y ∈ S, ¬Descends (p y) (p x) := by
  obtain ⟨M,hM⟩ := hb
  have hbound : BddBelow ((fun x => weight (p x)) '' S) := by
    refine ⟨M,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hM _ hx
  obtain ⟨x,hx,e⟩ := Int.csInf_mem (hS.image _) hbound
  let T := {z ∈ S | weight (p z) = weight (p x)}
  have hT : T.Nonempty := ⟨x,hx,rfl⟩
  have hb' : BddBelow ((fun z => |p z Finset.univ|) '' T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact abs_nonneg _
  obtain ⟨z,hz,ez⟩ := Int.csInf_mem (hT.image _) hb'
  refine ⟨z,hz.1,fun y hy hd => ?_⟩
  have hl : weight (p x) ≤ weight (p y) := e.trans_le (csInf_le hbound ⟨y,hy,rfl⟩)
  have he := hz.2
  rcases hd with hd|⟨hd,hg⟩
  · omega
  have hyt : y ∈ T := ⟨hy,by omega⟩
  exact hg.not_ge (ez.trans_le (csInf_le hb' ⟨y,hyt,rfl⟩))

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {H : Place F → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
variable {K : ∀ v, Subgroup (H v)} {Q J : Subgroup (ProdA K)} {v : Place F}
variable {Y : Type} [AddCommGroup Y] {f : ProdA K → Y}

def HeckeZeros (v : Place F) (f : ProdA K → Y) : Prop :=
  ∀ b : H v, ∃ R : Finset (H v),
    ((∀ a ∈ R, a ∈ DoubleCoset.doubleCoset b (K v) (K v)) ∧
     ∀ a : H v, a ∈ DoubleCoset.doubleCoset b (K v) (K v) →
       ∃! y : ↥R, y.val⁻¹*a ∈ K v) ∧
    ∀ x, f x = 0 → (∑ y ∈ R, f (x*RestrictedProduct.mulSingle K v y)) = 0

omit [∀ v, TopologicalSpace (H v)] in
theorem HeckeZeros.force (hf : HeckeZeros v f)
    (hj : ∀ a ∈ J, ∀ x, f (x*a) = f x)
    (hkv : ∀ a ∈ K v, RestrictedProduct.mulSingle K v a ∈ J)
    (x : ProdA K) (b : H v)
    (hy : f (x*RestrictedProduct.mulSingle K v b⁻¹) = 0)
    (hz : ∀ u ∈ DoubleCoset.doubleCoset b (K v) (K v), b⁻¹*u ∉ K v →
      f (x*RestrictedProduct.mulSingle K v b⁻¹*RestrictedProduct.mulSingle K v u) = 0) :
    f x = 0 := by
  obtain ⟨R,⟨hR,hU⟩,h⟩ := hf b
  obtain ⟨r,hr,hu⟩ := hU b (DoubleCoset.mem_doubleCoset_self _ _ _)
  have hsum := h _ hy
  have h' (u) (h₁ : u ∈ R) (hne : u ≠ r.val) :
      f (x*RestrictedProduct.mulSingle K v b⁻¹ * RestrictedProduct.mulSingle K v u) = 0 := by
    refine hz u (hR _ h₁) fun h₂ => hne (congrArg Subtype.val (hu ⟨u,h₁⟩ ?_))
    change u⁻¹*b ∈ K v
    simpa only [mul_inv_rev,inv_inv] using (K v).inv_mem h₂
  have h₃ : b⁻¹*r.val ∈ K v := by
    simpa only [mul_inv_rev,inv_inv] using (K v).inv_mem hr
  rwa [Finset.sum_eq_single_of_mem _ r.property h',mul_assoc,←RestrictedProduct.mulSingle_mul,
    hj _ (hkv _ h₃)] at hsum

variable [AlgebraicCurve.IsCurveOver k F]
variable {k} {R : ProdA K →* Family F n} {Rv : H v →* MatGroup n (LocalField v)}

omit [∀ v, TopologicalSpace (H v)] in
theorem hecke_lower (hR : ∀ x, Almost (R x))
    (hm : ∀ x b, Move v (R x) (R (x*RestrictedProduct.mulSingle K v b)) (Rv b))
    (hi : ∀ b, Rv b ∈ integralGL (LocalIntegers v) n ↔ b ∈ K v)
    (hf : HeckeZeros v f) (hj : ∀ a ∈ J, ∀ x, f (x*a) = f x)
    (hkv : ∀ a ∈ K v, RestrictedProduct.mulSingle K v a ∈ J)
    (x : ProdA K) (hx : R x v = 1)
    (hmin : ∀ y, Descends (profile k (R y)) (profile k (R x)) → f y = 0)
    {M : ℤ} {a d : Fin n → ℤ} (hfit : Fits k M (R x) a)
    (ha : Aligned M (Order.curve v k).deg a d)
    {b : H v} (hb : DiagAt k v (Rv b) d) : f x = 0 := by
  let y := x*RestrictedProduct.mulSingle K v b⁻¹
  have hxy : Move v (R x) (R y) (Rv b)⁻¹ := by rw [←map_inv]; exact hm _ _
  refine hf.force hj hkv x b (hmin y (hxy.descends (hR _) (hR _) hx hb hfit ha)) ?_
  intro u hu hne
  obtain ⟨B,hB,C,hC,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hu
  let z := y*RestrictedProduct.mulSingle K v (B*b*C)
  have hyz : Move v (R y) (R z) (Rv B*Rv b*Rv C) := by
    rw [←map_mul,←map_mul]
    exact hm _ _
  have hB' := (hi B).mpr hB
  have hC' := (hi C).mpr hC
  obtain ⟨hle,heq⟩ := hxy.after (hR _) (hR _) (hR _) hx hb hfit ha hyz hB' hC'
  apply hmin z
  apply descends_of_le hle heq
  intro e
  apply hne
  rw [←hi,map_mul,map_mul,map_mul,map_inv]
  exact hxy.rigid (hR _) (hR _) (hR _) hx hb hfit ha hyz hB' hC' e

def FiniteChart (k : Type) [Field k] [Finite k] [Algebra k F] (v : Place F)
    (R : ProdA K →* Family F n) (S : Set (Fin n → ℤ)) (Q J : Subgroup (ProdA K)) : Prop :=
  ∃ M : ℤ, ∀ A : Finset (Fin n → ℤ), ∃ E : Finset (ProdA K), ∀ x : ProdA K,
    ∃ a ∈ S, ∃ y : ProdA K, R y v = 1 ∧ Fits k M (R y) a ∧ (a ∈ A → y ∈ E) ∧
      profile k (R x) = profile k (R y) ∧ ∃ q ∈ Q, ∃ j ∈ J, x = q*y*j

theorem abstract_detect (k : Type) [Field k] [Finite k] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] (hR : ∀ x, Almost (R x))
    (hm : ∀ x b, Move v (R x) (R (x*RestrictedProduct.mulSingle K v b)) (Rv b))
    (hi : ∀ b, Rv b ∈ integralGL (LocalIntegers v) n ↔ b ∈ K v)
    (S : Set (Fin n → ℤ)) (hs : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S)
    (ht : ∀ d ∈ S, ∃ b : H v, DiagAt k v (Rv b) d)
    (hc : ∀ J : Subgroup (ProdA K), IsOpen (J : Set (ProdA K)) →
      (∀ a ∈ K v, RestrictedProduct.mulSingle K v a ∈ J) → FiniteChart k v R S Q J) :
    Detect Q K v := by
  intro J hJo hJ
  obtain ⟨M,hc'⟩ := hc J hJo hJ
  obtain ⟨A,hA⟩ := exists_aligned M (Order.curve v k).deg S hs
  obtain ⟨E,hE⟩ := hc' A
  refine ⟨E,?_⟩
  intro Y _ f hq hj hh hf x
  by_contra hx
  let U := {z | f z ≠ 0}
  let p := fun z => profile k (R z)
  have hb : ∃ m : ℤ, ∀ z ∈ U, m ≤ weight (p z) := by
    refine ⟨∑ _s : Finset (Fin n), -(3*M),fun z _ => ?_⟩
    obtain ⟨a,_,y,_,hfit,_,he,_⟩ := hE z
    unfold p
    rw [he]
    exact hfit.weight_lower (hR _)
  obtain ⟨z,hz,hmin⟩ := minimal p U ⟨x,hx⟩ hb
  obtain ⟨a,ha,y,hy,hfit,he,heq,q,hq',j,hj',h⟩ := hE z
  have hne : f y ≠ 0 := by
    change f z ≠ 0 at hz
    rwa [h,hj _ hj',hq _ hq'] at hz
  obtain ⟨d,hd,hm'⟩ := hA a ha fun h => hne (hf _ (he h))
  obtain ⟨b,hb⟩ := ht d hd
  refine hne (hecke_lower hR hm hi hh hj hJ y hy ?_ hfit hm' hb)
  intro u hu
  rw [←heq] at hu
  exact by_contradiction fun h => hmin u h hu

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {H : Place F → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
variable {K : ∀ v, Subgroup (H v)} {Q J : Subgroup (ProdA K)} {v : Place F}
variable {Y : Type} [AddCommGroup Y] {f : ProdA K → Y}

theorem compact_reps {A : Type} [Group A] [TopologicalSpace A] [ContinuousMul A]
    (C N : Set A) (hC : IsCompact C) (hN : IsOpen N) (ho : 1 ∈ N) :
    ∃ E : Finset A, (∀ e ∈ E, e ∈ C) ∧ ∀ c ∈ C, ∃ e ∈ E, ∃ j ∈ N, c = e*j := by
  let U := fun x : A => (fun y => x⁻¹*y) ⁻¹' N
  have hU (x) : IsOpen (U x) := hN.preimage (continuous_const.mul continuous_id)
  have hc : C ⊆ ⋃ x ∈ C, U x := fun c hc =>
    Set.mem_biUnion hc (by change c⁻¹*c ∈ N; rwa [inv_mul_cancel])
  obtain ⟨E,hE,hf,he⟩ := hC.elim_finite_subcover_image (fun x _ => hU x) hc
  refine ⟨hf.toFinset,fun _ h => hE (hf.mem_toFinset.mp h),fun c h => ?_⟩
  obtain ⟨e,hm,hj⟩ := Set.mem_iUnion₂.mp (he h)
  exact ⟨e,hf.mem_toFinset.mpr hm,_,hj,(mul_inv_cancel_left e c).symm⟩

variable [∀ v, IsTopologicalGroup (H v)]

theorem compact_eventually (hKo : ∀ u, IsOpen (K u : Set (H u)))
    {C : Set (ProdA K)} (hC : IsCompact C) :
    ∀ᶠ v in cofinite, ∀ c ∈ C, c v ∈ K v := by
  have : Fact (∀ u, IsOpen (K u : Set (H u))) := ⟨hKo⟩
  let N := {x : ProdA K | ∀ u, x u ∈ K u}
  have hN : IsOpen N := RestrictedProduct.isOpen_forall_mem hKo
  obtain ⟨E,_,he⟩ := compact_reps C N hC hN (fun u => Subgroup.one_mem _)
  have h : ∀ᶠ v in cofinite, ∀ e ∈ E, e v ∈ K v :=
    (eventually_all_finite E.finite_toSet).mpr (fun e _ => e.property)
  filter_upwards [h] with v hv
  intro c hc
  obtain ⟨e,he',j,hj,rfl⟩ := he _ hc
  exact Subgroup.mul_mem _ (hv e he') (hj v)

variable {R : ProdA K →* Family F n} {Rv : H v →* MatGroup n (LocalField v)}

theorem adjusted_reps (hKo : ∀ u, IsOpen (K u : Set (H u)))
    {C : Set (ProdA K)} (hC : IsCompact C) (hcv : ∀ c ∈ C, c v ∈ K v)
    (hm : ∀ x b, Move v (R x) (R (x*RestrictedProduct.mulSingle K v b)) (Rv b))
    (hc : ∀ x, R x v = Rv (x v))
    (hi : ∀ b, Rv b ∈ integralGL (LocalIntegers v) n ↔ b ∈ K v)
    (hn : ∃ N : Set (ProdA K), IsOpen N ∧ 1 ∈ N ∧
      ∀ j ∈ N, ∀ u, R j u ∈ integralGL (LocalIntegers u) n)
    (hJ : IsOpen (J : Set (ProdA K)))
    (hv : ∀ b ∈ K v, RestrictedProduct.mulSingle K v b ∈ J) :
    ∃ E : Finset (ProdA K), (∀ e ∈ E, R e v = 1) ∧
      ∀ c ∈ C, ∃ e ∈ E, ∃ j ∈ J, c = e*j ∧
        ∀ u, R j u ∈ integralGL (LocalIntegers u) n := by
  have : Fact (∀ u, IsOpen (K u : Set (H u))) := ⟨hKo⟩
  obtain ⟨N,hN,h1,hI⟩ := hn
  obtain ⟨E,hE,he⟩ := compact_reps C (N ∩ (J : Set (ProdA K))) hC
    (hN.inter hJ) ⟨h1,J.one_mem⟩
  let g := fun e : ProdA K => RestrictedProduct.mulSingle K v (e v)
  let f := fun e => e*(g e)⁻¹
  refine ⟨E.image f,?_,?_⟩
  · intro x hx
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
    have hh := (hm e ((e v)⁻¹)).2
    unfold f g
    rw [←RestrictedProduct.mulSingle_inv,hh,hc,map_inv,mul_inv_cancel]
  · intro c h
    obtain ⟨e,he',j,hj,rfl⟩ := he _ h
    have hk := hcv e (hE _ he')
    refine ⟨f e,Finset.mem_image_of_mem _ he',g e*j,J.mul_mem (hv _ hk) hj.2,
      by rw [show f e = e*(g e)⁻¹ from rfl,←mul_assoc,inv_mul_cancel_right],fun u => ?_⟩
    rw [map_mul,Pi.mul_apply]
    refine Subgroup.mul_mem _ ?_ (hI j hj.1 u)
    have hh := hm 1 (e v)
    rw [one_mul,map_one] at hh
    change R (RestrictedProduct.mulSingle K v (e v)) u ∈ _
    by_cases hu : u = v
    · subst u
      rw [hh.2,Pi.one_apply,one_mul]
      exact (hi _).mpr hk
    · rw [hh.1 u hu,Pi.one_apply]
      exact Subgroup.one_mem _

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {H : Place F → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
variable {K : ∀ v, Subgroup (H v)} {Q J : Subgroup (ProdA K)} {v : Place F}
variable {Y : Type} [AddCommGroup Y] {f : ProdA K → Y}

variable [AlgebraicCurve.IsCurveOver k F] {R : ProdA K →* Family F n}
variable [∀ v, IsTopologicalGroup (H v)]

omit [∀ v, TopologicalSpace (H v)] [∀ v, IsTopologicalGroup (H v)] in
theorem chart (hR : ∀ x, Almost (R x)) (hr : Function.Injective R)
    (hQ : ∀ q ∈ Q, ∃ T : MatGroup n F, ∀ v, R q v = atLocal v T)
    (S : Set (Fin n → ℤ)) (hs : ∀ d ∈ S, ∀ m : ℤ, (fun i => d i*m) ∈ S)
    (w : Place F) (hv : v ≠ w) (t : Fˣ) (ht : (t⁻¹).val ∉ w.val)
    (B : Finset (ProdA K)) (hB : ∀ e ∈ B, R e v = 1)
    (hc : ∀ x : ProdA K, ∃ q ∈ Q, ∃ d ∈ S, ∃ z : ProdA K,
      R z = scaled w (fun i => t ^ d i) ∧ ∃ e ∈ B, ∃ j ∈ J, x = q*z*(e*j) ∧
      ∀ u, R j u ∈ integralGL (LocalIntegers u) n) :
    FiniteChart k v R S Q J := by
  have hne : (Order.curve w k).ord t.val ≠ 0 := by
    intro h
    apply ht
    apply (Order.curve w k).mem_toValuationSubring_of_ord_nonneg
    rw [Units.val_inv_eq_inv_val,(Order.curve w k).ord_inv,h,neg_zero]
  let m := (Order.curve w k).ord t.val * (Order.curve w k).deg
  have hm : m ≠ 0 := mul_ne_zero hne (by exact_mod_cast (Scalar.deg_pos _).ne')
  have hu (d : Fin n → ℤ) : slope k w (fun i => t ^ d i) = fun i => d i*m := by
    funext i
    rw [slope,Units.val_zpow_eq_zpow_val,(Order.curve w k).ord_zpow,mul_assoc]
  obtain ⟨M,hM⟩ := fits_compact k (B.image R) (by
    intro c hc
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hc
    exact hR e)
  refine ⟨M,fun A => ?_⟩
  let φ := fun a : Fin n → ℤ => scaled w (fun i => t ^ (a i / m))
  let X := Set.image2 (fun a e => φ a * R e) (A : Set (Fin n → ℤ)) (B : Set (ProdA K))
  have hf : X.Finite := Set.Finite.image2 _ A.finite_toSet B.finite_toSet
  have hf' := hf.preimage hr.injOn
  refine ⟨hf'.toFinset,fun x => ?_⟩
  obtain ⟨q,hq,d,hd,z,hz,e,he,j,hj,hx,hint⟩ := hc x
  refine ⟨_,hs _ hd m,z*e,?_,?_,?_,?_,q,hq,j,hj,?_⟩
  · rw [map_mul,hz,Pi.mul_apply,scaled,ite_eq_right hv,hB _ he,one_mul]
  · rw [map_mul,hz,←hu d]
    exact hM _ (Finset.mem_image_of_mem _ he) w _
  · intro ha
    apply hf'.mem_toFinset.mpr
    apply Set.mem_image2.mpr
    refine ⟨_,ha,e,he,?_⟩
    rw [map_mul,hz]
    unfold φ
    simp only [Int.mul_ediv_cancel _ hm]
  · obtain ⟨T,hT⟩ := hQ _ hq
    rw [hx,←mul_assoc, mul_assoc q z e,map_mul,map_mul,profile_integral k _ _ hint,
      funext hT,profile_rational]
  · rw [hx,mul_assoc,mul_assoc,mul_assoc]

variable {k} {Rv : H v →* MatGroup n (LocalField v)}

theorem chart_compact (hKo : ∀ u, IsOpen (K u : Set (H u)))
    (hR : ∀ x, Almost (R x)) (hr : Function.Injective R)
    (hQ : ∀ q ∈ Q, ∃ T : MatGroup n F, ∀ v, R q v = atLocal v T)
    (S : Set (Fin n → ℤ)) (hs : ∀ d ∈ S, ∀ m : ℤ, (fun i => d i*m) ∈ S)
    (w : Place F) (hv : v ≠ w) (t : Fˣ) (ht : (t⁻¹).val ∉ w.val)
    (C : Set (ProdA K)) (hC : IsCompact C) (hcv : ∀ c ∈ C, c v ∈ K v)
    (hsieg : ∀ x : ProdA K, ∃ q ∈ Q, ∃ d ∈ S, ∃ z : ProdA K,
      R z = scaled w (fun i => t ^ d i) ∧ ∃ c ∈ C, x = q*z*c)
    (hm : ∀ x b, Move v (R x) (R (x*RestrictedProduct.mulSingle K v b)) (Rv b))
    (hc : ∀ x, R x v = Rv (x v))
    (hi : ∀ b, Rv b ∈ integralGL (LocalIntegers v) n ↔ b ∈ K v)
    (hn : ∃ N : Set (ProdA K), IsOpen N ∧ 1 ∈ N ∧
      ∀ j ∈ N, ∀ u, R j u ∈ integralGL (LocalIntegers u) n)
    (hJ : IsOpen (J : Set (ProdA K)))
    (hj : ∀ b ∈ K v, RestrictedProduct.mulSingle K v b ∈ J) :
    FiniteChart k v R S Q J := by
  obtain ⟨B,hB,h⟩ := adjusted_reps hKo hC hcv hm hc hi hn hJ hj
  apply chart k hR hr hQ S hs w hv t ht B hB
  intro x
  obtain ⟨q,hq,d,hd,z,hz,c,hc',hx⟩ := hsieg x
  obtain ⟨e,he,j,hj',rfl,hi'⟩ := h c hc'
  exact ⟨q,hq,d,hd,z,hz,e,he,j,hj',hx,hi'⟩

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable [AlgebraicCurve.IsCurveOver k F]

include k in
theorem infinitely_many_places (w : Place F) : Infinite (Place F) := by
  constructor
  intro hf
  let : Fintype (Place F) := Fintype.ofFinite _
  let W := fun v : Place F => Order.curve v k
  obtain ⟨u,hu⟩ := (W w).exists_ord_eq_one
  let t := u⁻¹
  have ht : (W w).ord t = -1 := by rw [show t = u⁻¹ from rfl,(W w).ord_inv,hu]
  have hn : t ≠ 0 := fun e => by rw [e,(W w).ord_zero] at ht; omega
  let q := fun v : Place F => Nat.card k ^ (W v).deg
  have hq (v) : 1 < q v := by
    have hk : 1 < Nat.card k := by
      let : Fintype k := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact one_lt_pow₀ hk (Scalar.deg_pos _).ne'
  let f := fun v => t ^ (q v) - t
  have neg (v) (hv : (W v).ord t < 0) (a) : (W v).ord (f a) < 0 := by
    have he : (W v).ord (t ^ q a) < (W v).ord t := by
      rw [←zpow_natCast,(W v).ord_zpow]
      simpa only [one_mul] using mul_lt_mul_of_neg_right (show (1 : ℤ) < q a by exact_mod_cast hq a) hv
    have hz : (W v).ord (-t) = (W v).ord t := by
      simp [AlgebraicCurve.Place.ord]
    unfold f
    rw [sub_eq_add_neg,(W v).ord_add_eq_of_lt (pow_ne_zero _ hn) (neg_ne_zero.mpr hn)
      (by rw [hz]; exact he)]
    exact he.trans hv
  have hfn (a) : f a ≠ 0 := by
    have h := neg w (by omega) a
    intro e
    rw [e,(W w).ord_zero] at h
    omega
  let b := ∏ a, f a
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hfn i)
  have prod (v) (S : Finset (Place F)) :
      (W v).ord (∏ a ∈ S, f a) = ∑ a ∈ S, (W v).ord (f a) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,
        (W v).ord_mul (hfn a) (Finset.prod_ne_zero_iff.mpr (fun i _ => hfn i)),ih]
  have hneg (v) (hv : (W v).ord t < 0) : (W v).ord (1+b) < 0 := by
    have h : (W v).ord b < 0 := by
      unfold b
      rw [prod]
      exact Finset.sum_neg (fun a _ => neg v hv a) ⟨v,Finset.mem_univ _⟩
    rw [add_comm,(W v).ord_add_eq_of_lt hb one_ne_zero (by rw [(W v).ord_one];exact h)]
    exact h
  have hpos (v) (hv : 0 ≤ (W v).ord t) : (W v).ord (1+b) = 0 := by
    have hmem := (W v).mem_toValuationSubring_of_ord_nonneg hv
    have hh : 0 < (W v).ord b := by
      unfold b
      rw [prod]
      refine Finset.sum_pos' (fun a _ => (W v).ord_nonneg_of_mem ?_) ⟨v,Finset.mem_univ _,?_⟩
      · exact sub_mem (pow_mem hmem _) hmem
      · exact (Scalar.residue_order (W v) t hmem).resolve_left (hfn v)
    rw [(W v).ord_add_eq_of_lt one_ne_zero hb (by rw [(W v).ord_one];exact hh),(W v).ord_one]
  have haw := hneg w (by omega)
  have hne : 1+b ≠ 0 := fun e => by rw [e,(W w).ord_zero] at haw; omega
  have H := prod_formula k _ hne
  rw [finsum_eq_sum_of_fintype] at H
  apply (ne_of_lt (a:=∑ v, (W v).ord (1+b) * (W v).deg) (b:=0) ?_) H
  refine Finset.sum_neg' ?_ ⟨w,Finset.mem_univ _,mul_neg_of_neg_of_pos haw
    (by exact_mod_cast Scalar.deg_pos _)⟩
  intro v _
  apply mul_nonpos_of_nonpos_of_nonneg _ (Int.natCast_nonneg _)
  exact (lt_or_ge ((W v).ord t) 0).elim (fun h => (hneg v h).le) (fun h => (hpos v h).le)

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable {H : Place F → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
variable {K : ∀ v, Subgroup (H v)} {Q J : Subgroup (ProdA K)} {v : Place F}
variable {Y : Type} [AddCommGroup Y] {f : ProdA K → Y}

variable {R : ProdA K →* Family F n}

def fibre (R : ProdA K →* Family F n) (v : Place F) :
    H v →* MatGroup n (LocalField v) where
  toFun y := R (RestrictedProduct.mulSingle K v y) v
  map_one' := by
    rw [RestrictedProduct.mulSingle_one,map_one]
    rfl
  map_mul' y z := by
    rw [RestrictedProduct.mulSingle_mul,map_mul]
    rfl

omit [∀ v, TopologicalSpace (H v)] in
theorem fibre_eq (hc : ∀ (u : Place F) (x y : ProdA K), x u = y u → R x u = R y u)
    (u : Place F) (x : ProdA K) :
    R x u = fibre R u (x u) :=
  hc u _ _ (RestrictedProduct.mulSingle_eq_same K u (x u)).symm

omit [∀ v, TopologicalSpace (H v)] in
theorem fibre_move (hc : ∀ (u : Place F) (x y : ProdA K), x u = y u → R x u = R y u)
    (x : ProdA K) (b : H v) :
    Move v (R x) (R (x*RestrictedProduct.mulSingle K v b)) (fibre R v b) := by
  refine ⟨fun u hu => hc _ _ _ ?_,?_⟩
  · change x u * RestrictedProduct.mulSingle K v b u = _
    rw [RestrictedProduct.mulSingle_eq_of_ne K _ hu,mul_one]
  · rw [map_mul]
    rfl

theorem open_lattice (hKo : ∀ u, IsOpen (K u : Set (H u)))
    (hi : ∀ᶠ u in cofinite, ∀ x : ProdA K, R x u ∈ integralGL (LocalIntegers u) n ↔ x u ∈ K u)
    (ho : ∀ u, IsOpen {x : ProdA K | R x u ∈ integralGL (LocalIntegers u) n}) :
    ∃ N : Set (ProdA K), IsOpen N ∧ 1 ∈ N ∧
      ∀ j ∈ N, ∀ u, R j u ∈ integralGL (LocalIntegers u) n := by
  let V := {u | ∀ x : ProdA K, R x u ∈ integralGL (LocalIntegers u) n ↔ x u ∈ K u}
  have hv : Vᶜ.Finite := mem_cofinite.mp hi
  let N := {x : ProdA K | ∀ u, x u ∈ K u}
  have hN : IsOpen N := RestrictedProduct.isOpen_forall_mem hKo
  let L := fun u => {x : ProdA K | R x u ∈ integralGL (LocalIntegers u) n}
  refine ⟨N ∩ ⋂ u ∈ Vᶜ, L u,hN.inter (hv.isOpen_biInter (fun u _ => ho u)),
    ⟨fun u => Subgroup.one_mem _,Set.mem_iInter₂.mpr (fun u _ => ?_)⟩,fun j hj u => ?_⟩
  · change R 1 u ∈ integralGL (LocalIntegers u) n
    rw [map_one]
    exact Subgroup.one_mem _
  · by_cases hu : u ∈ V
    · exact (hu j).mpr (hj.1 u)
    · exact Set.mem_iInter₂.mp hj.2 u hu

variable [AlgebraicCurve.IsCurveOver k F] [∀ v, IsTopologicalGroup (H v)]

include k in
theorem detect_reduction (hKo : ∀ u, IsOpen (K u : Set (H u)))
    (hR : ∀ x, Almost (R x)) (hr : Function.Injective R)
    (hQ : ∀ q ∈ Q, ∃ T : MatGroup n F, ∀ v, R q v = atLocal v T)
    (S : Set (Fin n → ℤ)) (hs : ∀ d ∈ S, ∀ m : ℤ, (fun i => d i*m) ∈ S)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S)
    (w : Place F) (t : Fˣ) (ht : (t⁻¹).val ∉ w.val)
    (C : Set (ProdA K)) (hC : IsCompact C)
    (hsieg : ∀ x : ProdA K, ∃ q ∈ Q, ∃ d ∈ S, ∃ z : ProdA K,
      R z = scaled w (fun i => t ^ d i) ∧ ∃ c ∈ C, x = q*z*c)
    (hc : ∀ (u : Place F) (x y : ProdA K), x u = y u → R x u = R y u)
    (hi : ∀ᶠ u in cofinite, ∀ x : ProdA K, R x u ∈ integralGL (LocalIntegers u) n ↔ x u ∈ K u)
    (ho : ∀ u, IsOpen {x : ProdA K | R x u ∈ integralGL (LocalIntegers u) n})
    (hd : ∀ v, ∀ d ∈ S, ∃ x : ProdA K, DiagAt k v (R x v) d)
    (U : Set (Place F)) (hU : Uᶜ.Finite) :
    ∃ v ∈ U, Detect Q K v := by
  have : Infinite (Place F) := infinitely_many_places k w
  have hg : ∀ᶠ u : Place F in cofinite, u ∈ U ∧ u ≠ w :=
    (eventually_mem_set.mpr (mem_cofinite.mpr hU)).and
      (Set.finite_singleton w).eventually_cofinite_notMem
  obtain ⟨v,⟨hvu,hvw⟩,hcv,hiv⟩ := (hg.and ((compact_eventually hKo hC).and hi)).exists
  have hm := fibre_move (v:=v) hc
  have hv (b : H v) : fibre R v b ∈ integralGL (LocalIntegers v) n ↔ b ∈ K v := by
    have h := hiv (RestrictedProduct.mulSingle K v b)
    rw [RestrictedProduct.mulSingle_eq_same] at h
    exact h
  refine ⟨v,hvu,abstract_detect k hR hm hv S hS ?_ ?_⟩
  · intro d h
    obtain ⟨x,hx⟩ := hd _ _ h
    exact ⟨x v,by rwa [←fibre_eq hc]⟩
  · intro J hJ hJv
    exact chart_compact hKo hR hr hQ S hs w hvw t ht C hC hcv hsieg hm
      (fibre_eq hc v) hv (open_lattice hKo hi ho) hJ hJv

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

open SatakeData
variable {r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {V : Place F → ValuationSubring (TMA.B F)}
  {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}
  {c : MatGroup n (TMA.B F)}
  {R : USieg.Ad K →* Family F n}

theorem open_integral_at (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (he : ∀ x u, SieD.changeBasis c u (V u) (hv u) (R x u) = (x u).val) (v : Place F) :
    IsOpen {x : USieg.Ad K | R x v ∈ integralGL (LocalIntegers v) n} := by
  let b := Matrix.GeneralLinearGroup.map (TMA.coeV (V v)) c
  let f := fun x : USieg.Ad K => b⁻¹*(x v).val*b
  have hc : Continuous f :=
    (continuous_const.mul (continuous_subtype_val.comp (RestrictedProduct.continuous_eval v))).mul
      continuous_const
  have h (x : USieg.Ad K) :
      f x = Matrix.GeneralLinearGroup.map (SieD.inc v (V v) (hv v)) (R x v) := by
    unfold f b
    rw [←he x v,SieD.change_eq,←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  let T := TMA.O (V v)
  have hopen : IsOpen (T : Set (TMA.E (V v))) := Valued.isOpen_valuationSubring _
  have op (g : USieg.Ad K → MatGroup n (TMA.E (V v))) (hg : Continuous g) :
      IsOpen {x | ∀ i j, (g x).val i j ∈ T} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hopen.preimage ((Units.continuous_val.comp hg).matrix_elem i j)
  have eq : {x : USieg.Ad K | R x v ∈ integralGL (LocalIntegers v) n} =
      {x | ∀ i j, (f x).val i j ∈ T} ∩ {x | ∀ i j, ((f x)⁻¹).val i j ∈ T} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,h,←map_inv]
    change ((_ ∧ _) ↔ (∀ i j, SieD.inc v (V v) (hv v) ((R x v).val i j) ∈ T) ∧
      (∀ i j, SieD.inc v (V v) (hv v) ((R x v).inv i j) ∈ T))
    simp only [T,SieD.inc_int]
    rfl
  rw [eq]
  exact (op f hc).inter (op _ hc.inv)

theorem transport_good (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (he : ∀ x u, SieD.changeBasis c u (V u) (hv u) (R x u) = (x u).val)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v)) :
    ∀ᶠ u in cofinite, ∀ x : USieg.Ad K, R x u ∈ integralGL (LocalIntegers u) n ↔ x u ∈ K u := by
  filter_upwards [SieD.change_integral c p V hv] with u hu
  intro x
  rw [hu,he,hk]
  exact ⟨fun h i j => ⟨h.1 i j,h.2 i j⟩,fun h =>
    ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩⟩

theorem transport_at (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (he : ∀ x u, SieD.changeBasis c u (V u) (hv u) (R x u) = (x u).val) :
    ∀ u (x y : USieg.Ad K), x u = y u → R x u = R y u := by
  intro u x y h
  apply SieD.change_inj c u (V u) (hv u)
  rw [he,he,h]

theorem transport_injective (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (he : ∀ x u, SieD.changeBasis c u (V u) (hv u) (R x u) = (x u).val) :
    Function.Injective R := by
  intro x y e
  apply RestrictedProduct.ext _ _
  intro u
  apply Subtype.ext
  rw [←he,←he,e]

def directions (σ : TMA.G F →* Equiv.Perm (Fin n))
    (w : Fin n → Lattice r) : Set (Fin n → ℤ) :=
  {d | (∃ b, d = grade w b) ∧ ∀ g i, d (σ g i) = d i}

theorem dir_smul (d : Fin n → ℤ) (hd : d ∈ directions σ w) (m : ℤ) :
    (fun i => d i * m) ∈ directions σ w := by
  refine ⟨?_,fun g i => congrArg (fun z => z * m) (hd.2 g i)⟩
  obtain ⟨b,rfl⟩ := hd.1
  refine ⟨fun j => b j * m,funext fun i => ?_⟩
  simp only [SatakeData.grade,SatakeData.pairing,Finset.sum_mul,mul_assoc]

theorem dir_sub (d : Fin n → ℤ) (hd : d ∈ directions σ w)
    (e : Fin n → ℤ) (he : e ∈ directions σ w) :
    d-e ∈ directions σ w := by
  refine ⟨?_,fun g i => by rw [Pi.sub_apply,Pi.sub_apply,hd.2,he.2]⟩
  obtain ⟨b,rfl⟩ := hd.1
  obtain ⟨a,rfl⟩ := he.1
  refine ⟨b-a,funext fun i => ?_⟩
  simp only [SatakeData.grade,SatakeData.pairing,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem step_grade (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (he : ∀ x u, SieD.changeBasis c u (V u) (hv u) (R x u) = (x u).val)
    (hcs : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
    {v : Place F} {s : Fˣ} {b : Lattice r} {t : USieg.Ad K}
    (hb : ∀ g i, grade w b (σ g i) = grade w b i)
    (ht : USieg.step w v s (-b) t) :
    R t = scaled v (fun i => s ^ grade w b i) := by
  funext u
  apply SieD.change_inj c u (V u) (hv u)
  rw [he,SieD.step_at V hv hcs hb ht u]

theorem choose_step (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val) (hl : USieg.Local S σ V L)
    (he : ∀ x u, SieD.changeBasis c u (V u) (hv u) (R x u) = (x u).val)
    (hcs : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i) (v : Place F)
    (d : Fin n → ℤ) (hd : d ∈ directions σ w) :
    ∃ x : USieg.Ad K, DiagAt k v (R x v) d := by
  obtain ⟨u,hu⟩ := (Order.curve v k).exists_ord_eq_one
  have hn : u ≠ 0 := fun e => by rw [e,(Order.curve v k).ord_zero] at hu;omega
  let s := Units.mk0 u hn
  obtain ⟨⟨b,rfl⟩,hb⟩ := hd
  have hb' (g : TMA.G F) (i) : grade w (-b) (σ g i) = grade w (-b) i := by
    rw [USieg.grade_neg',USieg.grade_neg',hb]
  obtain ⟨t,ht⟩ := USieg.step_exists hG hm hl K v s (-b) hb'
  refine ⟨t,fun i => Units.map (embedLocal v).toMonoidHom (s ^ grade w b i),?_,?_⟩
  · rw [step_grade hv he hcs hb ht,scaled_val]
    rfl
  · intro i
    change vo k v (embedLocal v (s ^ grade w b i).val) = _
    rw [vo_emb,Units.val_zpow_eq_zpow_val,(Order.curve v k).ord_zpow,
      show s.val = u from rfl,hu,mul_one]

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

open SatakeData
variable {r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {V : Place F → ValuationSubring (TMA.B F)}
  {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}
  {c : MatGroup n (TMA.B F)}
  {R : USieg.Ad K →* Family F n}

set_option maxHeartbeats 1300000 in
theorem detect (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hp : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hreg : ∃ h, (∀ g i, grade w h (σ g i) = grade w h i) ∧ ∀ d ∈ D, SatakeData.pairing d.1 h ≠ 0)
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hK : ∀ v, IsCompact (K v : Set (L v))) (Q : Subgroup (USieg.Ad K))
    (hQ : ∀ x, x ∈ Q ↔ ∃ y, RadA.desc σ y ∧
      ∀ v i j, (x v).val.val i j = TMA.coeV (V v) (y i j))
    (hKo : ∀ v, IsOpen (K v : Set (L v))) (U : Set (Place F)) (hU : Uᶜ.Finite) :
    ∃ v ∈ U, Detect Q K v := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  obtain ⟨c,hs,hc,hcs⟩ := SieD.basis p σ ho
  obtain ⟨R,hR,he,hq⟩ := transport p hv hl hk hs hc Q hQ
  obtain ⟨v₀,s,hs₀,C,hC,hsieg⟩ := ULevel.siegelRaw p hG hm ho hp hreg hv hl hk hK Q hQ
  let k := ZMod p
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨u,hu,hf,hu'⟩ := Parameter.coordinate k F
  have := AlgebraicCurve.isCurveOver_of_transcendental hu hf hu'
  refine detect_reduction k (K:=K) (Q:=Q) (R:=R) hKo hR (transport_injective hv he)
    hq (directions σ w) dir_smul dir_sub v₀ s hs₀ C hC ?_ (transport_at hv he)
    (transport_good p hv he hk) (open_integral_at hv he)
    (choose_step k hG hm hv hl he hcs) U hU
  intro x
  obtain ⟨q,hq',a,ha,t,ht,y,hy,hx⟩ := hsieg x
  have ha' (g : TMA.G F) (i) : grade w (-a) (σ g i) = grade w (-a) i := by
    rw [USieg.grade_neg',USieg.grade_neg',ha]
  have ht' : USieg.step w v₀ s (-(-a)) t := by rwa [neg_neg]
  exact ⟨q,hq',grade w (-a),⟨⟨-a,rfl⟩,ha'⟩,t,step_grade hv he hcs ha' ht',y,hy,hx⟩

end
end EisFlag
end
