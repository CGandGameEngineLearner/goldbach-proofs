import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Widths
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAlgebra

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Width/Scalar.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

section

variable {q r : ℍ}

@[simp] theorem gaussRe_zero : gaussRe 0 = 0 := by simp [gaussRe]

@[simp] theorem gaussIm_zero : gaussIm 0 = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_one : gaussRe 1 = 1 := by simp [gaussRe]

@[simp] theorem gaussIm_one : gaussIm 1 = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_intCast (n : ℤ) : gaussRe n = n := by simp [gaussRe]

@[simp] theorem gaussIm_intCast (n : ℤ) : gaussIm n = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_natCast (n : ℕ) : gaussRe n = n := by simp [gaussRe]

@[simp] theorem gaussIm_natCast (n : ℕ) : gaussIm n = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_qi : gaussRe qi = 0 := by simp [gaussRe]

@[simp] theorem gaussIm_qi : gaussIm qi = 1 := by simp [gaussIm]

@[simp] theorem gaussRe_star (q : ℍ) : gaussRe (star q) = gaussRe q := by simp [gaussRe]

theorem gaussIm_of_qInt (hq : q ∈ qInt) : gaussIm q = 0 := by
  obtain ⟨n, rfl⟩ := mem_qInt.mp hq
  exact gaussIm_intCast n

theorem cast_gaussRe (hq : q ∈ qIntI) : (gaussRe q : ℝ) = q.re := by
  obtain ⟨a, b, rfl⟩ := mem_qIntI.mp hq
  simp [gaussRe]

theorem cast_gaussIm (hq : q ∈ qIntI) : (gaussIm q : ℝ) = q.imI := by
  obtain ⟨a, b, rfl⟩ := mem_qIntI.mp hq
  simp [gaussIm]

theorem gaussRe_add_gaussIm (hq : q ∈ qIntI) :
    (gaussRe q : ℍ) + gaussIm q * qi = q := by
  obtain ⟨a, b, rfl⟩ := mem_qIntI.mp hq
  simp [gaussRe, gaussIm]

theorem gaussIm_star (hq : q ∈ qIntI) :
    gaussIm (star q) = -gaussIm q := by
  unfold gaussIm
  rw [Quaternion.imI_star, ← cast_gaussIm hq, ← Int.cast_neg,
    Int.floor_intCast, Int.floor_intCast]

theorem gaussRe_add (hr : r ∈ qIntI) :
    gaussRe (q + r) = gaussRe q + gaussRe r := by
  rw [gaussRe, Quaternion.re_add, ← cast_gaussRe hr, Int.floor_add_intCast]
  rfl

theorem gaussIm_add (hr : r ∈ qIntI) :
    gaussIm (q + r) = gaussIm q + gaussIm r := by
  rw [gaussIm, Quaternion.imI_add, ← cast_gaussIm hr, Int.floor_add_intCast]
  rfl

theorem gaussRe_mul (hq : q ∈ qIntI) (hr : r ∈ qIntI) :
    gaussRe (q*r) = gaussRe q * gaussRe r - gaussIm q * gaussIm r := by
  apply_fun ((↑) : ℤ → ℝ)
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, cast_gaussRe (mul_mem hq hr),
      cast_gaussRe hq, cast_gaussRe hr, cast_gaussIm hq, cast_gaussIm hr,
      Quaternion.re_mul]
    obtain ⟨_,_,hj,hk⟩ := mem_qIntI_iff.mp hq
    simp [hj, hk]
  · exact Int.cast_injective

theorem gaussIm_mul (hq : q ∈ qIntI) (hr : r ∈ qIntI) :
    gaussIm (q*r) = gaussRe q * gaussIm r + gaussIm q * gaussRe r := by
  apply_fun ((↑) : ℤ → ℝ)
  · rw [Int.cast_add, Int.cast_mul, Int.cast_mul, cast_gaussIm (mul_mem hq hr),
      cast_gaussRe hq, cast_gaussRe hr, cast_gaussIm hq, cast_gaussIm hr,
      Quaternion.imI_mul]
    obtain ⟨_,_,hj,hk⟩ := mem_qIntI_iff.mp hq
    simp [hj, hk]
  · exact Int.cast_injective

end

namespace Curve

open AG AG.Space CategoryTheory

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
  {B : Type} [CommRing B] [E.Smooth B]

section

variable (A)

@[simp] theorem colorId_self (a : Color) : E.colorId A a a = 𝟙 _ := by simp [colorId]

theorem colorId_of_ne {a b : Color} (h : a ≠ b) : E.colorId A a b = 0 := by
  simp [colorId, Ne.symm h]

theorem colorId_additive (a b : Color) : (E.colorId A a b).Additive := by
  rcases eq_or_ne a b with rfl|h
  · rw [colorId_self]; exact .id
  · rw [colorId_of_ne _ _ h]; exact .zero

theorem base_colorId (a b : Color) (f : A →+* B) :
    (E.colorId A a b).base f = E.colorId B a b := by
  rcases eq_or_ne a b with rfl|h
  · rw [colorId_self, colorId_self]; rfl
  · rw [colorId_of_ne _ _ h, colorId_of_ne _ _ h]; rfl

end

variable (I : OptI A)

@[simp] theorem colorI_E : E.colorI I .E = 0 := rfl

theorem colorI_M (h : I.isSome) : E.colorI I .M = (I.get h).hom := by simp [colorI, h]

@[simp] theorem colorI_some_M (i : RootI A) : E.colorI (.some i) .M = i.hom :=
  E.colorI_M _ trivial

theorem colorI_of_not (h : ¬I.isSome) (a : Color) : E.colorI I a = 0 := by
  cases a <;> simp [colorI, h] <;> rfl

@[simp] theorem colorI_none (a : Color) : E.colorI (.none : OptI A) a = 0 :=
  E.colorI_of_not _ OptI.isSome_none _

@[simp] theorem colorI_neg (a : Color) : E.colorI (-I) a = - E.colorI I a := by
  cases I using OptI.cases with
  | none => rw [OptI.neg_none, colorI_none, neg_zero]
  | some i =>
    have := E.smooth_aux (R := A)
    cases a
    · rw [colorI_E, colorI_E, neg_zero]
    rw [OptI.neg_some, colorI_some_M, colorI_some_M]
    exact i.neg_hom

theorem colorI_additive (a : Color) : (E.colorI I a).Additive := by
  cases a
  · exact .zero
  by_cases h : I.isSome
  · have := E.smooth_aux (R := A)
    rw [colorI_M E I h]; exact (I.get h).additive
  rw [colorI_of_not E I h]; exact .zero

theorem colorI_sq (h : I.isSome) :
    E.colorI I .M ≫ E.colorI I .M = -𝟙 _ := by
  rw [colorI_M E I h]
  have := E.smooth_aux (R := A)
  exact (I.get h).hom_hom

theorem base_colorI (a : Color) (f : A →+* B) :
    (E.colorI I a).base f = E.colorI (I.map f) a := by
  cases a
  · rfl
  by_cases h : I.isSome
  · rw [colorI_M E I h, colorI_M E (I.map f) h]
    exact (I.get h).base_hom f
  rw [colorI_of_not E I h, colorI_of_not E (I.map f) h]
  rfl

variable (a b : Color)

theorem scalar_additive (q : ℍ) : (E.scalar I a b q).Additive :=
  .add ((E.colorId_additive A a b).zsmul _)
    (((E.colorId_additive A a b).comp (E.colorI_additive I a)).zsmul _)

theorem scalar_of_ne {a b : Color} (h : a ≠ b) (q : ℍ) : E.scalar I a b q = 0 := by
  rw [scalar, colorId_of_ne _ _ h, (E.colorI_additive I a).zero_comp]
  simp

theorem scalar_self (q : ℍ) :
    E.scalar I a a q = gaussRe q • 𝟙 _ + gaussIm q • E.colorI I a := by
  rw [scalar, colorId_self, Category.id_comp]

@[simp] theorem scalar_zero : E.scalar I a b 0 = 0 := by simp [scalar]

@[simp] theorem scalar_one : E.scalar I a b 1 = E.colorId A a b := by simp [scalar]

@[simp] theorem scalar_intCast (n : ℤ) : E.scalar I a b n = n • E.colorId A a b := by
  simp [scalar]

@[simp] theorem scalar_natCast (n : ℕ) : E.scalar I a b n = n • E.colorId A a b := by
  simp [scalar]

theorem scalar_qi : E.scalar I a b qi = E.colorId A a b ≫ E.colorI I a := by
  simp [scalar]

@[simp] theorem scalar_same_qi : E.scalar I a a qi = E.colorI I a := by simp [scalar_qi]

theorem base_scalar (q : ℍ) (f : A →+* B) :
    (E.scalar I a b q).base f = E.scalar (I.map f) a b q := by
  rw [scalar, scalar, ← E.base_colorId A a b f, ← E.base_colorI I a f]
  rfl

variable {q r : ℍ}

theorem scalar_indep (J : OptI A) (hq : q ∈ qInt) :
    E.scalar I a b q = E.scalar J a b q := by
  simp [scalar, gaussIm_of_qInt hq]

theorem scalar_neg_star (hq : q ∈ qIntI) :
    E.scalar (-I) a b (star q) = E.scalar I a b q := by
  simp [scalar, gaussIm_star hq]

theorem scalar_add (hr : r ∈ qIntI) :
    E.scalar I a b (q+r) = E.scalar I a b q + E.scalar I a b r := by
  simp only [scalar, gaussRe_add hr, gaussIm_add hr, add_smul]
  exact add_add_add_comm ..

theorem scalar_neg (hq : q ∈ qIntI) :
    E.scalar I a b (-q) = - E.scalar I a b q := by
  rw [eq_neg_iff_add_eq_zero, ← scalar_add _ _ _ _ hq, neg_add_cancel, scalar_zero]

theorem scalar_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ) (hf : ∀ i ∈ s, f i ∈ qIntI) :
    E.scalar I a b (∑ i ∈ s, f i) = ∑ i ∈ s, E.scalar I a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht : ∀ j ∈ s, _ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, scalar_add _ _ _ _ (sum_mem ht), ih ht]

theorem scalar_mul_same (hq : q ∈ a.intCoeff I.isSome) (hr : r ∈ qIntI) :
    E.scalar I a a (q*r) = E.scalar I a a r ≫ E.scalar I a a q := by
  obtain ⟨hm, him⟩ := Color.mem_intCoeff.mp hq
  have add := E.colorI_additive I a
  simp only [scalar_self, gaussRe_mul hm hr, gaussIm_mul hm hr, Hom.comp_add,
    Hom.comp_zsmul, Category.comp_id, add.add_comp, add.zsmul_comp, Category.id_comp]
  rw [add_smul, sub_smul, smul_add, mul_smul]
  by_cases h : q.imI = 0
  · have hz : gaussIm q = 0 := by simp [gaussIm, h]
    simp only [hz, zero_mul, zero_smul, sub_zero, add_zero, mul_smul]
  · have hs : E.colorI I a ≫ E.colorI I a = -𝟙 _ := by
      obtain ⟨rfl, hI⟩ := him h
      exact E.colorI_sq I hI
    simp only [hs, smul_neg, smul_add, mul_smul]
    abel

theorem scalar_mul (c : Color) (hq : q ∈ a.intCoeff I.isSome)
    (hc : q ≠ 0 → a = b) (hr : r ∈ qIntI) :
    E.scalar I a c (q*r) = E.scalar I b c r ≫ E.scalar I a b q := by
  by_cases hz : q = 0
  · simp [hz]
  obtain rfl := hc hz
  rcases eq_or_ne a c with rfl|h
  · exact E.scalar_mul_same I a hq hr
  rw [scalar_of_ne _ _ h, scalar_of_ne _ _ h, (E.scalar_additive ..).zero_comp]

end Curve

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Width/Lin.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

open scoped Quaternion

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
  (I : OptI A) {A' : Type} [CommRing A'] [E.Smooth A']
  {ι κ μ : Type} (a : Color) (c : ι → Color) (d : κ → Color) {e : μ → Color}
  {B B' : QMat ι κ} {g : Prop}

section

variable (A)

theorem axis_additive (i : ι) : (E.axis A c i).Additive := .proj

theorem axes_additive (f : κ → ι) : (E.axes A c f).Additive := .pi fun _ => .proj

theorem axisAt_additive (i : ι) : (E.axisAt A a c i).Additive :=
  (E.axis_additive A c i).comp (E.colorId_additive ..)

@[simp] theorem axisAt_self (i : ι) : E.axisAt A (c i) c i = E.axis A c i := by
  simp [axisAt]

theorem axisAt_of_ne {a : Color} {i : ι} (h : a ≠ c i) : E.axisAt A a c i = 0 := by
  simp [axisAt, colorId_of_ne _ _ h]

theorem axes_axisAt (f : κ → ι) (a : Color) (j : κ) :
    E.axes A c f ≫ E.axisAt A a (c ∘ f) j = E.axisAt A a c (f j) := rfl

end

theorem base_axisAt (i : ι) (f : A →+* A') :
    (E.axisAt A a c i).base f = E.axisAt A' a c i := by
  rw [axisAt, axisAt, ← E.base_colorId A _ _ f]; rfl

theorem lin_axis_of_cols {s : Finset κ} (h : B.Cols s) (i : ι) :
    E.lin I c d B ≫ E.axis A c i =
      ∑ j ∈ s, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) := by
  rw [lin_axis]
  refine finsum_eq_sum_of_support_subset _ fun j hj => h (i := i) fun hz => hj ?_
  simp [hz]

theorem lin_axis_fintype [Fintype κ] (B : QMat ι κ) (i : ι) :
    E.lin I c d B ≫ E.axis A c i =
      ∑ j, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) :=
  E.lin_axis_of_cols I c d (B.cols_univ) i

theorem lin_apply {s : Finset κ} (h : B.Cols s) {R} (x : E.powX A d R) (i : ι) :
    E.lin I c d B x i =
      ∑ j ∈ s, E.scalar I (c i) (d j) (B i j) (x j) := by
  change (E.lin I c d B ≫ E.axis A c i) x = _
  rw [lin_axis_of_cols _ _ _ _ h, Hom.sum_apply]; rfl

theorem additive_axes_iff {c : ι → Color} {Y : Space A} [Space.Group (X := Y)]
    {f : Y ⟶ E.powX A c} :
    f.Additive ↔ ∀ i, (f ≫ E.axis A c i).Additive :=
  ⟨fun h i => h.comp (E.axis_additive A c i), fun h _ x y => funext fun i => h i x y⟩

theorem lin_additive (B : QMat ι κ) : (E.lin I c d B).Additive := by
  obtain ⟨s, hs⟩ := B.exists_cols
  refine (E.additive_axes_iff).2 fun i => ?_
  rw [lin_axis_of_cols _ _ _ _ hs]
  exact .sum fun j _ => (E.axis_additive ..).comp (E.scalar_additive ..)

@[simp] theorem lin_zero : E.lin I c d 0 = 0 := by
  apply axes_ext; intro i
  rw [lin_axis, (E.axis_additive ..).zero_comp]
  simp

theorem lin_axis_of_notMem {s : Finset ι} (h : B.Rows s) {i : ι} (hi : i ∉ s) :
    E.lin I c d B ≫ E.axis A c i = 0 := by
  simp [lin_axis, h.eq_zero hi]

theorem base_lin (B : QMat ι κ) (f : A →+* A') :
    (E.lin I c d B).base f = E.lin (I.map f) c d B := by
  obtain ⟨s, hs⟩ := B.exists_cols
  change (show E.powX A' d ⟶ E.powX A' c from (E.lin I c d B).base f) = _
  apply axes_ext; intro i
  rw [lin_axis_of_cols _ _ _ _ hs]
  change ((E.lin I c d B ≫ E.axis A c i).base f) = _
  rw [lin_axis_of_cols _ _ _ _ hs, Hom.base_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← E.base_scalar I _ _ _ f]; rfl

section

variable {c d}

theorem lin_indep (J : OptI A) (h : B.Integral False c d) :
    E.lin I c d B = E.lin J c d B := by
  apply axes_ext; intro i
  rw [lin_axis, lin_axis]
  refine finsum_congr fun j => ?_
  rw [E.scalar_indep I _ _ J (by simpa using h.mem i j)]

theorem comp_lin_eq {Y : Space A} {x y : Y ⟶ E.powX A d}
    {s} (h : B.Cols s)
    (he : ∀ j ∈ s, x ≫ E.axis A d j = y ≫ E.axis A d j) :
    x ≫ E.lin I c d B = y ≫ E.lin I c d B := by
  apply axes_ext; intro i
  rw [Category.assoc, Category.assoc, lin_axis_of_cols _ _ _ _ h, Hom.comp_sum, Hom.comp_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [← Category.assoc, he _ hj, Category.assoc]

theorem lin_add (h : B'.Integral g c d) :
    E.lin I c d (B+B') = E.lin I c d B + E.lin I c d B' := by
  classical
  obtain ⟨s, hs⟩ := B.exists_cols
  obtain ⟨t, ht⟩ := B'.exists_cols
  have hs' := hs.mono (Finset.subset_union_left (s₂ := t))
  have ht' := ht.mono (Finset.subset_union_right (s₁ := s))
  apply axes_ext; intro i
  rw [(E.axis_additive ..).add_comp, lin_axis_of_cols _ _ _ _ (hs'.add ht'),
    lin_axis_of_cols _ _ _ _ hs', lin_axis_of_cols _ _ _ _ ht', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QMat.add_apply, scalar_add _ _ _ _ (Color.intCoeff_le _ (h.mem i j)), Hom.comp_add]

theorem lin_neg (h : B.Integral g c d) :
    E.lin I c d (-B) = - E.lin I c d B := by
  rw [eq_neg_iff_add_eq_zero, ← E.lin_add I h, neg_add_cancel, lin_zero]

theorem lin_sub (h : B'.Integral g c d) :
    E.lin I c d (B-B') = E.lin I c d B - E.lin I c d B' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, E.lin_add I h.neg, E.lin_neg I h]

theorem lin_nsmul (h : B.Integral g c d) (n : ℕ) :
    E.lin I c d (n • B) = n • E.lin I c d B := by
  induction n with
  | zero => rw [zero_smul, lin_zero, zero_smul]
  | succ n ih => rw [succ_nsmul, succ_nsmul, E.lin_add I h, ih]

theorem lin_zsmul (h : B.Integral g c d) (n : ℤ) :
    E.lin I c d (n • B) = n • E.lin I c d B := by
  cases n with
  | ofNat n => simpa using E.lin_nsmul I h n
  | negSucc n =>
    simp only [negSucc_zsmul, E.lin_neg I (h.nsmul _), E.lin_nsmul I h]

theorem lin_mul {C : QMat κ μ} (h : B.Integral I.isSome c d) (k : C.Integral I.isSome d e) :
    E.lin I c e (B * C) = E.lin I d e C ≫ E.lin I c d B := by
  obtain ⟨s, hs⟩ := B.exists_cols
  obtain ⟨t, ht⟩ := C.exists_cols
  apply axes_ext; intro i
  rw [lin_axis_of_cols _ _ _ _ (ht.mul B), Category.assoc, lin_axis_of_cols _ _ _ _ hs,
    Hom.comp_sum]
  calc
    _ = ∑ l ∈ t, ∑ j ∈ s, (E.axis A e l ≫ E.scalar I (d j) (e l) (C j l)) ≫
            E.scalar I (c i) (d j) (B i j) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hB j := Color.intCoeff_le _ (h.mem i j)
      have hC j := Color.intCoeff_le _ (k.mem j l)
      rw [QMat.mul_apply_of_cols hs, scalar_sum, Hom.comp_sum]
      · exact Finset.sum_congr rfl fun j _ => by
          rw [scalar_mul _ _ _ _ _ (h.mem i j) (fun nz => h.color nz) (hC j), Category.assoc]
      · exact fun j _ => mul_mem (hB j) (hC j)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Category.assoc, lin_axis_of_cols _ _ _ _ ht, (E.scalar_additive ..).sum_comp]

end

theorem lin_axis_of_zero {i} (hz : ∀ j, B i j = 0) :
    E.lin I c d B ≫ E.axis A c i = 0 := by simp [lin_axis, hz]

theorem lin_axis_of_unique {i} (j : κ) (hz : ∀ k ≠ j, B i k = 0) :
    E.lin I c d B ≫ E.axis A c i =
      E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) := by
  rw [lin_axis, finsum_eq_single _ j]
  intro k hk; simp [hz k hk]

theorem lin_axis_proj {i j} (h : B i j = 1) (hz : ∀ k ≠ j, B i k = 0) :
    E.lin I c d B ≫ E.axis A c i = E.axisAt A (c i) d j := by
  rw [lin_axis_of_unique _ _ _ _ j hz, h, scalar_one, axisAt]

theorem lin_axis_select [Finite ι] (f : ι → κ) (i : ι) :
    E.lin I c d (QMat.select f) ≫ E.axis A c i = E.axisAt A (c i) d (f i) := by
  classical
  apply lin_axis_proj
  · simp [QMat.select_apply]
  · intro j hj; simp [QMat.select_apply, Ne.symm hj]

theorem lin_select [Finite κ] (f : κ → ι) :
    E.lin I (c ∘ f) c (QMat.select f) = E.axes A c f :=
  axes_ext fun j => E.lin_axis_select I _ _ f j |>.trans (E.axisAt_self A c _)

@[simp] theorem lin_one [Finite ι] : E.lin I c c 1 = 𝟙 _ := E.lin_select I c id

theorem lin_axis_diagId [DecidableEq ι] (s : Finset ι) (i : ι) :
    E.lin I c c (QMat.diagId s) ≫ E.axis A c i =
      if i ∈ s then E.axis A c i else 0 := by
  split
  · next hi =>
      rw [E.lin_axis_proj I c c (j := i), axisAt_self]
      · simp [QMat.diagId_apply, hi]
      · intro j hj; simp [QMat.diagId_apply, Ne.symm hj]
  · next hi => exact E.lin_axis_of_zero I _ _ fun j => by simp [QMat.diagId_apply, hi]

section

theorem row_of_cols {v : QRow ι} {s : Finset ι} (h : v.Cols s) :
    E.row I a c v = ∑ i ∈ s, E.axis A c i ≫ E.scalar I a (c i) (v () i) :=
  E.lin_axis_of_cols I (fun _ => a) _ h ()

theorem row_additive (v : QRow ι) : (E.row I a c v).Additive :=
  (E.lin_additive ..).comp (E.axis_additive ..)

@[simp] theorem row_zero : E.row I a c 0 = 0 := by simp [row_eq]

theorem base_row (v : QRow ι) (f : A →+* A') :
    (E.row I a c v).base f = E.row (I.map f) a c v := by
  rw [row, row, ← E.base_lin I ..]; rfl

theorem row_unitRow_any (i : ι) :
    E.row I a c (QMat.unitRow i) = E.axisAt A a c i := by
  classical
  unfold row
  apply lin_axis_proj
  · simp [QMat.unitRow_apply]
  · intro j hj; simp [QMat.unitRow_apply, hj]

@[simp] theorem row_unitRow (i : ι) : E.row I (c i) c (QMat.unitRow i) = E.axis A c i := by
  simp [row_unitRow_any]

theorem lin_axis_row (B : QMat ι κ) (i : ι) :
    E.lin I c d B ≫ E.axis A c i = E.row I (c i) d (QMat.unitRow i * B) := by
  simp [row_eq, lin_axis]

variable {a c d} {u v : QRow ι}

theorem row_indep (J : OptI A) (h : v.Integral False (fun _ => a) c) :
    E.row I a c v = E.row J a c v := by
  rw [row, row, E.lin_indep I J h]

theorem row_add (h : v.Integral g (fun _ => a) c) :
    E.row I a c (u+v) = E.row I a c u + E.row I a c v := by
  unfold row
  rw [E.lin_add I h, (E.axis_additive ..).add_comp]

theorem row_neg (h : v.Integral g (fun _ => a) c) :
    E.row I a c (-v) = - E.row I a c v := by
  unfold row
  rw [E.lin_neg I h, (E.axis_additive ..).neg_comp]

theorem row_sub (h : v.Integral g (fun _ => a) c) :
    E.row I a c (u-v) = E.row I a c u - E.row I a c v := by
  unfold row
  rw [E.lin_sub I h, (E.axis_additive ..).sub_comp]

theorem row_nsmul (h : v.Integral g (fun _ => a) c) (n : ℕ) :
    E.row I a c (n • v) = n • E.row I a c v := by
  unfold row
  rw [E.lin_nsmul I h, (E.axis_additive ..).nsmul_comp]

theorem row_zsmul (h : v.Integral g (fun _ => a) c) (n : ℤ) :
    E.row I a c (n • v) = n • E.row I a c v := by
  unfold row
  rw [E.lin_zsmul I h, (E.axis_additive ..).zsmul_comp]

theorem row_mul (hv : v.Integral I.isSome (fun _ => a) c) (h : B.Integral I.isSome c d) :
    E.row I a d (v * B) = E.lin I c d B ≫ E.row I a c v := by
  rw [row, E.lin_mul I hv h, row, Category.assoc]

theorem row_scalar (a b : Color) (q : ℍ) :
    E.row I a (fun _ => b) (QMat.scalar q) =
      E.axis A (fun _ => b) () ≫ E.scalar I a b q := by
  rw [row, lin_axis_fintype, Fintype.sum_unique]; rfl

theorem row_scalar_mul {q : ℍ} (hq : q ∈ a.intCoeff I.isSome)
    (hv : v.Integral I.isSome (fun _ => a) c) :
    E.row I a c (QMat.scalar q * v) = E.row I a c v ≫ E.scalar I a a q := by
  rw [E.row_mul I (.scalar hq) hv, row_scalar, row, Category.assoc]

end

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Width/Basic.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

open scoped Quaternion

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {B : Type} [CommRing B] [E.Smooth B]
  {Y Z : Space A}

section

variable (a b : Color) (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A)
  {q r : ℍ}

@[simp] theorem cross_zero : E.cross I a b x y 0 = 0 := by simp [cross]

@[simp] theorem cross_zero_left (q : ℍ) : E.cross I a b 0 y q = 0 := by
  simp [cross]

@[simp] theorem cross_zero_right (q : ℍ) : E.cross I a b x 0 q = 0 := by
  simp [cross, (E.colorId_additive ..).zero_comp, (E.colorI_additive ..).zero_comp]

theorem cross_add (hr : r ∈ qIntI) :
    E.cross I a b x y (q+r) = E.cross I a b x y q + E.cross I a b x y r := by
  simp only [cross, gaussRe_add hr, gaussIm_add hr, add_smul]
  exact add_add_add_comm ..

theorem cross_indep (J : OptI A) (h : q.imI = 0) :
    E.cross I a b x y q = E.cross J a b x y q := by
  simp [cross, gaussIm, h]

theorem pull_cross (q : ℍ) (f : Z ⟶ Y) :
    (E.cross I a b x y q).pull f = E.cross I a b (f ≫ x) (f ≫ y) q := by
  simp only [cross, Line.pull_add, Line.pull_zsmul, pull_poincare, Category.assoc]

theorem base_cross (q : ℍ) (φ : A →+* B) :
    (E.cross I a b x y q).base φ =
      E.cross (I.map φ) a b (x.base φ) (y.base φ) q := by
  unfold cross
  rw [Line.base_add, Line.base_zsmul, Line.base_zsmul, base_poincare, base_poincare,
      ← E.base_colorI I a φ, ← E.base_colorId A a b φ]
  rfl

end

variable {ι : Type} (c : ι → Color)
  {W V : HMat ι} {s : Finset ι} {g : Prop}

theorem widthTerm_diag (W : HMat ι) (i : ι) :
    E.widthTerm I c W i i = gaussRe (W i i) • E.axisLine A c i := by simp [widthTerm]

theorem widthTerm_off (W : HMat ι) {i j : ι} (h : i ≠ j) :
    E.widthTerm I c W i j =
      E.cross I (c i) (c j) (E.axis A c i) (E.axis A c j) ((2:ℝ)⁻¹ • W i j) := by
  simp [widthTerm, h]

theorem widthTerm_of_zero {i j} (h : W i j = 0) : E.widthTerm I c W i j = 0 := by
  simp [widthTerm, h]

@[simp] theorem widthTerm_zero (i j : ι) : E.widthTerm I c 0 i j = 0 :=
  E.widthTerm_of_zero I c rfl

@[simp] theorem width_zero : E.width I c 0 = 0 := by simp [width_def]

theorem width_of_on (h : W.On s) :
    E.width I c W = ∑ i ∈ s, ∑ j ∈ s, E.widthTerm I c W i j := by
  rw [width_def, finsum_eq_sum_of_support_subset (s := s)]
  · refine Finset.sum_congr rfl fun i _ =>
      finsum_eq_sum_of_support_subset _ fun j hj => ?_
    exact h.cols (i := i) fun hz => hj (E.widthTerm_of_zero I c hz)
  · intro i hi
    by_contra hn
    apply hi
    simp [fun j => E.widthTerm_of_zero I c (h.rows.eq_zero hn j)]

theorem width_fintype [Fintype ι] (W : HMat ι) :
    E.width I c W = ∑ i, ∑ j, E.widthTerm I c W i j := by
  simp [width_def, finsum_eq_sum_of_fintype]

section

variable {c}

theorem widthTerm_add (h : V.Standard g c) (i j : ι) :
    E.widthTerm I c (W+V) i j = E.widthTerm I c W i j + E.widthTerm I c V i j := by
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, widthTerm_diag, widthTerm_diag, HMat.mat_add, QMat.add_apply,
        gaussRe_add (Color.intCoeff_le _ (h.integral.mem i i)), add_smul]
  rw [widthTerm_off _ _ _ _ hne, widthTerm_off _ _ _ _ hne, widthTerm_off _ _ _ _ hne,
      HMat.mat_add, QMat.add_apply, smul_add]
  exact E.cross_add I _ _ _ _ (Color.intCoeff_le _ (h.offdiag hne))

theorem width_add (h : V.Standard g c) :
    E.width I c (W+V) = E.width I c W + E.width I c V := by
  classical
  obtain ⟨s, hs⟩ := W.exists_on
  obtain ⟨t, ht⟩ := V.exists_on
  have hW : W.On (s ∪ t) := hs.mono Finset.subset_union_left
  have hV : V.On (s ∪ t) := ht.mono Finset.subset_union_right
  rw [E.width_of_on I c (hW.add hV), E.width_of_on I c hW, E.width_of_on I c hV]
  simp only [E.widthTerm_add I h, Finset.sum_add_distrib]

theorem width_neg (h : W.Standard g c) : E.width I c (-W) = - E.width I c W := by
  rw [eq_neg_iff_add_eq_zero, ← E.width_add I h, neg_add_cancel, width_zero]

theorem width_sub (h : V.Standard g c) :
    E.width I c (W - V) = E.width I c W - E.width I c V := by
  rw [sub_eq_add_neg, sub_eq_add_neg, E.width_add I h.neg, E.width_neg I h]

theorem width_nsmul (h : W.Standard g c) (n : ℕ) :
    E.width I c (n • W) = n • E.width I c W := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, E.width_add I h, ih]

theorem width_zsmul (h : W.Standard g c) (n : ℤ) :
    E.width I c (n • W) = n • E.width I c W := by
  cases n with
  | ofNat n => simpa using E.width_nsmul I h n
  | negSucc n =>
    simp only [negSucc_zsmul, E.width_neg I (h.nsmul _), E.width_nsmul I h]

theorem width_sum {α : Type*} {s : Finset α} {U : α → HMat ι}
    (h : ∀ i ∈ s, (U i).Standard g c) :
    E.width I c (∑ i ∈ s, U i) = ∑ i ∈ s, E.width I c (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, (U j).Standard g c := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, E.width_add I (.sum hs), ih hs]

end

@[simp] theorem pull_zero_axisLine (i : ι) :
    (E.axisLine A c i).pull (0 : Y ⟶ _) = 0 := by
  rw [axisLine, ← Line.pull_comp, (E.axis_additive ..).zero_comp, pull_zero_theta]

theorem pull_widthTerm_of_zero {c : ι → Color} (W : HMat ι)
    {f : Y ⟶ E.powX A c} {i j : ι}
    (h : f ≫ E.axis A c i = 0 ∨ f ≫ E.axis A c j = 0) :
    (E.widthTerm I c W i j).pull f = 0 := by
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, Line.pull_zsmul, axisLine, ← Line.pull_comp,
      or_self_iff.mp h, pull_zero_theta, smul_zero]
  rw [widthTerm_off _ _ _ _ hne, pull_cross]
  rcases h with h|h <;> simp [h]

@[simp] theorem pull_zero_width (W : HMat ι) :
    (E.width I c W).pull (0 : Y ⟶ _) = 0 := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h]
  simp only [Line.pull_sum,
    E.pull_widthTerm_of_zero I W (Or.inl (E.axis_additive ..).zero_comp), Finset.sum_const_zero]

theorem base_widthTerm (W : HMat ι) (i j : ι) (φ : A →+* B) :
    (E.widthTerm I c W i j).base φ = E.widthTerm (I.map φ) c W i j := by
  rcases eq_or_ne i j with rfl|h
  · rw [widthTerm_diag, widthTerm_diag, Line.base_zsmul]; rfl
  rw [widthTerm_off _ _ _ _ h, widthTerm_off _ _ _ _ h, base_cross]
  rfl

theorem base_width (W : HMat ι) (φ : A →+* B) :
    (E.width I c W).base φ = E.width (I.map φ) c W := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h, E.width_of_on (I.map φ) c h]
  simp only [Line.base_sum, base_widthTerm]
  rfl

theorem width_indep {c : ι → Color} (J : OptI A) (h : W.Integral False c) :
    E.width I c W = E.width J c W := by
  rw [width_def, width_def]
  refine finsum_congr fun i => finsum_congr fun j => ?_
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, widthTerm_diag]
  rw [widthTerm_off _ _ _ _ hne, widthTerm_off _ _ _ _ hne]
  apply cross_indep
  obtain ⟨n, hn⟩ := mem_qInt.mp (by simpa using h.mem i j)
  simp [← hn]

theorem width_of_diag (h : W.On s) (hd : ∀ i j, i ≠ j → W i j = 0) :
    E.width I c W = ∑ i ∈ s, ⌊W.diagonal i⌋ • E.axisLine A c i := by
  rw [E.width_of_on I c h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact E.widthTerm_diag ..
  · exact fun j _ hji => E.widthTerm_of_zero I c (hd i j (Ne.symm hji))

theorem width_diag [Fintype ι] (v : ι → ℝ) :
    E.width I c (.diag v) = ∑ i, ⌊v i⌋ • E.axisLine A c i := by
  classical
  rw [E.width_of_diag I c (HMat.on_univ _)]
  · simp [HMat.diagonal, QMat.diag_apply]
  · intro i j h; simp [QMat.diag_apply, h]

theorem width_diagId (s : Finset ι) :
    E.width I c (.diagId s) = ∑ i ∈ s, E.axisLine A c i := by
  classical
  rw [E.width_of_diag I c (HMat.on_diagId s)]
  · exact Finset.sum_congr rfl fun i hi => by simp [HMat.diagonal_diagId, hi]
  · intro i j h; simp [QMat.diagId_apply, h]

theorem width_one [Fintype ι] :
    E.width I c 1 = ∑ i, E.axisLine A c i := by
  simpa using E.width_diagId I c Finset.univ

@[simp] theorem width_diagId_singleton (i : ι) :
    E.width I c (.diagId {i}) = E.axisLine A c i := by
  simp [width_diagId]

theorem width_diagId_singleton_smul (i : ι) (r : ℝ) :
    E.width I c (r • HMat.diagId {i}) = ⌊r⌋ • E.axisLine A c i := by
  classical
  rw [E.width_of_diag I c ((HMat.on_diagId {i}).smul _)]
  · simp [HMat.diagonal, QMat.diagId_apply]
  · intro j k h; simp [QMat.diagId_apply, h]

theorem width_scalar (c : Unit → Color) (r : ℝ) :
    E.width I c (.scalar r) = ⌊r⌋ • E.axisLine A c () := by
  rw [width_fintype, Fintype.sum_unique, Fintype.sum_unique, widthTerm_diag]
  simp [gaussRe, QMat.one_apply]

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Width/Pad.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG AG.Space CategoryTheory

variable {A : Type} [CommRing A]

namespace AG.Line

variable {X Y : Space A} [X.ProperConnected]

private theorem sect_pt_const [IsLocalRing A] {L : Line (pt A)}
    {s : X.Fn} (hs : s ∈ (L.pull X.toPt).sects)
    (x y : X (LR.self A)) : s x = s y := by
  obtain ⟨t, ht⟩ := ((-L).eval_bijective (Universal.pt A)).2 1
  have reg := Line.mul_mem hs ((-L).comap_mem X.toPt t.property)
  rw [Line.pull_neg, add_neg_cancel] at reg
  have h := reg_const (mem_zero.mp reg) x y
  change s x * t.val (R := LR.self A) () = s y * t.val (R := LR.self A) () at h
  change t.val (R := LR.self A) () = 1 at ht
  simpa only [ht, mul_one] using h

variable [Space.Group (X := X)] [Space.Group (X := Y)]
  {π : X ⟶ Y} {i : Y ⟶ X} {L : Line Y}

private theorem fiber_const_aux [IsLocalRing A] (hπ : π.Additive) (hi : i ≫ π = 𝟙 _)
    {s : X.Fn} (hs : s ∈ (L.pull π).sects)
    {x y : X (LR.self A)} (he : π x = π y) : s x = s y := by
  let p : pt A ⟶ Y := ofValue (π x)
  let e : X ⟶ X := 𝟙 X - (π ≫ i) + (X.toPt ≫ p ≫ i)
  have heπ : e ≫ π = X.toPt ≫ p := by
    simp only [e, hπ.add_comp, hπ.sub_comp, Category.assoc, hi, Category.id_comp,
      Category.comp_id, sub_self, zero_add]
  have hfix (z : X (LR.self A)) (hz : π x = π z) : e z = z := by
    change z - i (π z) + i (value (ofValue (π x))) = z
    rw [value_ofValue, hz, sub_add_cancel]
  have h := (L.pull π).comap_mem e hs
  rw [← pull_comp, heπ, pull_comp] at h
  have hc : s (e x) = s (e y) := sect_pt_const h x y
  rwa [hfix x rfl, hfix y he] at hc

theorem fiber_const (hπ : π.Additive) (hi : i ≫ π = 𝟙 _)
    {s : X.Fn} (hs : s ∈ (L.pull π).sects)
    {R} {x y : X R} (he : π x = π y) : s x = s y := by
  induction R using LR.induction_self with
  | step B f =>
    exact fiber_const_aux (L := L.base f) (hπ.base f)
      (show i.base f ≫ π.base f = _ from congrArg (fun u => Hom.base u f) hi)
      ((L.pull π).extend_mem f hs) (x := x) (y := y) he

theorem split_comap (hπ : π.Additive) (hi : i ≫ π = 𝟙 _)
    {s : X.Fn} (hs : s ∈ (L.pull π).sects) :
    π.comap (i.comap s) = s :=
  Fn.ext _ _ fun x => fiber_const hπ hi hs (x := i (π x)) (by
    change (i ≫ π) _ = _
    rw [hi]; rfl)

theorem Γpull_bijective_of_split (L : Line Y) (hπ : π.Additive) (hi : i ≫ π = 𝟙 _) :
    Function.Bijective (L.Γpull π) := by
  constructor
  · intro s t he
    have h := congrArg (fun u => i.comap (Subtype.val u)) he
    change (i ≫ π).comap s.val = (i ≫ π).comap t.val at h
    rw [hi] at h
    exact Subtype.ext h
  · intro s
    have h := (L.pull π).comap_mem i s.property
    rw [← pull_comp, hi, pull_id] at h
    exact ⟨⟨_, h⟩, Subtype.ext (split_comap hπ hi s.property)⟩

end AG.Line

namespace Curve

variable (E : Curve) [E.Smooth A] {ι κ : Type} (c : ι → Color)

section

variable (A)

open scoped Classical in

def pad (f : κ → ι) : E.powX A (c ∘ f) ⟶ E.powX A c :=
  Hom.pi fun i => if h : ∃ j, f j = i then E.axisAt A (c i) (c ∘ f) h.choose else 0

variable {f : κ → ι}

open scoped Classical in

private theorem pad_axis_eq (i : ι) :
    E.pad A c f ≫ E.axis A c i =
      if h : ∃ j, f j = i then E.axisAt A (c i) (c ∘ f) h.choose else 0 := by
  unfold pad; rfl

theorem pad_additive (f : κ → ι) : (E.pad A c f).Additive := by
  refine E.additive_axes_iff.mpr fun i => ?_
  rw [pad_axis_eq]
  split
  · exact E.axisAt_additive ..
  · exact .zero

theorem pad_axis (hf : Function.Injective f) (j : κ) :
    E.pad A c f ≫ E.axis A c (f j) = E.axis A (c ∘ f) j := by
  have h : ∃ k, f k = f j := ⟨j,rfl⟩
  rw [pad_axis_eq, dite_eq_left h, hf h.choose_spec]
  exact E.axisAt_self ..

theorem pad_axis_of_notMem {i : ι} (hi : i ∉ Set.range f) :
    E.pad A c f ≫ E.axis A c i = 0 := by
  change ¬∃ j, f j = i at hi
  rw [pad_axis_eq, dite_eq_right hi]

theorem pad_axes (hf : Function.Injective f) :
    E.pad A c f ≫ E.axes A c f = 𝟙 _ :=
  axes_ext fun j => E.pad_axis A c hf j

theorem axes_pad (hf : Function.Bijective f) :
    E.axes A c f ≫ E.pad A c f = 𝟙 _ := by
  apply axes_ext; intro i; obtain ⟨j,rfl⟩ := hf.2 i
  rw [Category.assoc, E.pad_axis A c hf.1]; rfl

theorem pad_apply (hf : Function.Injective f)
    {R} (x : E.powX A (c ∘ f) R) (j : κ) :
    E.pad A c f x (f j) = x j :=
  congrArg (fun v => Hom.app v x) (E.pad_axis A c hf j)

theorem pad_apply_of_notMem {i : ι} (hi : i ∉ Set.range f)
    {R} (x : E.powX A (c ∘ f) R) :
    E.pad A c f x i = 0 :=
  congrArg (fun v => Hom.app v x) (E.pad_axis_of_notMem A c hi)

end

theorem base_pad (f : κ → ι) {B : Type} [CommRing B] [E.Smooth B] (φ : A →+* B) :
    (E.pad A c f).base φ = E.pad B c f := by
  change (show E.powX B (c ∘ f) ⟶ E.powX B c from (E.pad A c f).base φ) = _
  apply axes_ext; intro i
  rw [pad_axis_eq]
  change (E.pad A c f ≫ E.axis A c i).base φ = _
  rw [pad_axis_eq]
  split
  · exact E.base_axisAt _ _ _ φ
  · rfl

theorem lin_select_adj (I : OptI A) (c : ι → Color)
    [Finite κ] {f : κ → ι} (hf : Function.Injective f) :
    E.lin I c (c ∘ f) (QMat.select f).adj = E.pad A c f := by
  classical
  apply axes_ext; intro i
  by_cases h : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := h
    rw [E.pad_axis A c hf, E.lin_axis_proj I c (c ∘ f) (j := j)]
    · exact E.axisAt_self ..
    · simp [QMat.select_apply]
    · intro k hk; simp [QMat.select_apply, hf.ne hk]
  · rw [E.pad_axis_of_notMem A c h]
    exact E.lin_axis_of_zero I _ _ fun j => by
      simp [QMat.select_apply, show f j ≠ i by exact fun he => h ⟨j,he⟩]

theorem lin_diagId (I : OptI A) (c : ι → Color) (s : Finset ι) :
    E.lin I c c (QMat.diagId s) = E.axes A c ((↑) : s → ι) ≫ E.pad A c ((↑) : s → ι) := by
  classical
  apply axes_ext; intro i
  rw [lin_axis_diagId, Category.assoc]
  split
  · next h =>
      have h' := E.pad_axis A c Subtype.val_injective (⟨i,h⟩ : s)
      dsimp only at h'
      rw [h']; rfl
  · next h =>
      rw [pad_axis_of_notMem, Hom.comp_zero]
      rintro ⟨j,rfl⟩
      exact h j.property

variable [(E.powX A c).ProperConnected] {f : κ → ι}

theorem axes_Γpull_bijective (hf : Function.Injective f) (L : Line (E.powX A (c ∘ f))) :
    Function.Bijective (L.Γpull (E.axes A c f)) :=
  L.Γpull_bijective_of_split (E.axes_additive ..) (E.pad_axes A c hf)

theorem axes_sect (hf : Function.Injective f)
    {L : Line (E.powX A (c ∘ f))} {s : (E.powX A c).Fn}
    (hs : s ∈ (L.pull (E.axes A c f)).sects) :
    (E.axes A c f ≫ E.pad A c f).comap s = s :=
  Line.split_comap (E.axes_additive ..) (E.pad_axes A c hf) hs

theorem axes_sect_apply (hf : Function.Injective f)
    {L : Line (E.powX A (c ∘ f))} {s : (E.powX A c).Fn}
    (hs : s ∈ (L.pull (E.axes A c f)).sects)
    {R} {x y : E.powX A c R} (h : ∀ j, x (f j) = y (f j)) :
    s x = s y :=
  Line.fiber_const (E.axes_additive ..) (E.pad_axes A c hf) hs (funext h)

end Curve

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Width/Pic.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

open scoped Quaternion

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {Y : Space A} {ι κ : Type} {c : ι → Color} {d : κ → Color}

def pairing (c : ι → Color) (x y : Y ⟶ E.powX A c) : Y.Pic :=
  ∑ᶠ i, (((c i).curve E).poincare (x ≫ E.axis A c i) (y ≫ E.axis A c i)).pic

section

variable (c) (x y : Y ⟶ E.powX A c)

theorem pairing_comm : E.pairing c x y = E.pairing c y x :=
  finsum_congr fun i => by rw [poincare_comm]

theorem pairing_of_support {s : Finset ι} (h : ∀ i ∉ s, y ≫ E.axis A c i = 0) :
    E.pairing c x y =
      ∑ i ∈ s, (((c i).curve E).poincare (x ≫ E.axis A c i) (y ≫ E.axis A c i)).pic :=
  finsum_eq_sum_of_support_subset _ fun i hi => by
    by_contra hn
    exact hi (by simp [h i hn])

theorem pairing_fintype [Fintype ι] :
    E.pairing c x y =
      ∑ i, (((c i).curve E).poincare (x ≫ E.axis A c i) (y ≫ E.axis A c i)).pic := by
  simp [pairing, finsum_eq_sum_of_fintype]

@[simp] theorem pairing_zero_right : E.pairing c x 0 = 0 := by
  simp [pairing, (E.axis_additive ..).zero_comp]

@[simp] theorem pairing_zero_left : E.pairing c 0 y = 0 :=
  (E.pairing_comm ..).trans (E.pairing_zero_right ..)

end

variable [CubeLaw]

theorem pic_cross (a b : Color) (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A)
    (q : ℍ) :
    (E.cross I a b x y q).pic =
      ((a.curve E).poincare x (y ≫ E.scalar I a b q)).pic := by
  rw [cross, scalar, map_add, map_zsmul, map_zsmul, Hom.comp_add, Hom.comp_zsmul,
    Hom.comp_zsmul, pic_poincare_add_right, pic_poincare_zsmul_right, pic_poincare_zsmul_right,
    Category.assoc]

private theorem colorI_adjoint (a : Color) (x y : Y ⟶ (a.curve E).X A) :
    ((a.curve E).poincare x (y ≫ E.colorI I a)).pic =
      - ((a.curve E).poincare y (x ≫ E.colorI I a)).pic := by
  rw [← pic_poincare_neg_right, poincare_comm]
  by_cases h : E.colorI I a = 0
  · rw [h, Hom.comp_zero, Hom.comp_zero, neg_zero, poincare_zero_left, poincare_zero_right]
  cases a
  · exact (h rfl).elim
  have hi : I.isSome := by_contra fun hn => h (E.colorI_of_not I hn _)
  rw [colorI_M E I hi]
  have := E.smooth_aux (R := A)
  exact (I.get hi).pic_poincare_adjoint y x

theorem pic_cross_comm (a b : Color) (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A)
    {q : ℍ} (hq : q ∈ qIntI) :
    (E.cross I a b x y q).pic = (E.cross I b a y x (star q)).pic := by
  rcases eq_or_ne a b with rfl|hne
  · simp only [cross, colorId_self, Category.comp_id, map_add, map_zsmul,
      gaussRe_star, gaussIm_star hq]
    rw [colorI_adjoint, smul_neg, neg_smul, poincare_comm]
  · simp [pic_cross, E.scalar_of_ne I hne, E.scalar_of_ne I (Ne.symm hne)]

variable {B : QMat ι κ} {g : Prop}

theorem pairing_lin {s : Finset ι} {t : Finset κ} (hs : B.Rows s) (ht : B.Cols t)
    (x : Y ⟶ E.powX A c) (y : Y ⟶ E.powX A d) :
    E.pairing c x (y ≫ E.lin I c d B) =
      ∑ i ∈ s, ∑ j ∈ t,
        (E.cross I (c i) (d j) (x ≫ E.axis A c i) (y ≫ E.axis A d j) (B i j)).pic := by
  rw [E.pairing_of_support (s := s)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, E.lin_axis_of_cols I c d ht, Hom.comp_sum, pic_poincare_sum_right]
    exact Finset.sum_congr rfl fun j _ => by rw [pic_cross, Category.assoc]
  · intro i hi
    rw [Category.assoc, E.lin_axis_of_notMem I c d hs hi, Hom.comp_zero]

theorem pairing_adjoint (h : B.Integral g c d)
    (x : Y ⟶ E.powX A d) (y : Y ⟶ E.powX A c) :
    E.pairing c (x ≫ E.lin I c d B) y =
      E.pairing d x (y ≫ E.lin I d c B.adj) := by
  obtain ⟨s, hs⟩ := B.exists_rows
  obtain ⟨t, ht⟩ := B.exists_cols
  rw [pairing_comm, E.pairing_lin I hs ht, E.pairing_lin I ht.adj hs.adj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    E.pic_cross_comm I _ _ _ _ (Color.intCoeff_le _ (h.mem ..))

variable {W : HMat ι}

private theorem pic_twice_term (h : W.Integral g c) (i j : ι) :
    (E.widthTerm I c ((2:ℕ) • W) i j).pic =
      (E.cross I (c i) (c j) (E.axis A c i) (E.axis A c j) (W i j)).pic := by
  rw [two_smul]
  rcases eq_or_ne i j with rfl|hne
  · have hq := Color.intCoeff_le _ (h.mem i i)
    have hi := gaussIm_star hq
    rw [HMat.star_apply] at hi
    have him : gaussIm (W i i) = 0 := by omega
    rw [widthTerm_diag, HMat.mat_add, QMat.add_apply, gaussRe_add hq,
        cross, him, zero_smul, add_zero, colorId_self, Category.comp_id,
        map_zsmul, map_zsmul, pic_poincare_self, axisLine, Line.pic_pull]
    rw [add_smul, two_smul, smul_add]
  · rw [widthTerm_off _ _ _ _ hne, HMat.mat_add, QMat.add_apply,
        ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem pic_width_twice (h : W.Integral g c) (x : Y ⟶ E.powX A c) :
    x.pic (E.width I c ((2:ℕ) • W)).pic =
      E.pairing c x (x ≫ E.lin I c c W.mat) := by
  obtain ⟨s,hs⟩ := W.exists_on
  have hs' : ((2:ℕ) • W).On s := by rw [two_smul]; exact hs.add hs
  rw [E.pairing_lin I hs.rows hs.cols, E.width_of_on I c hs']
  simp only [map_sum, E.pic_twice_term I h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [← Line.pic_pull, pull_cross]

theorem width_twice_pic (h : W.Integral g c) :
    (E.width I c ((2:ℕ) • W)).pic = E.pairing c (𝟙 _) (E.lin I c c W.mat) :=
  E.pic_width_twice I h (𝟙 _)

private theorem pic_width_lin' (h : W.Integral I.isSome c) (hb : B.Integral I.isSome c d) :
    (E.lin I c d B).pic (E.width I c ((2:ℕ) • W)).pic =
      (E.width I d ((2:ℕ) • W.pull B)).pic := by
  rw [E.pic_width_twice I h, E.width_twice_pic I (h.pull hb), HMat.mat_pull,
      E.lin_mul I (hb.adj.mul h.mat) hb, E.lin_mul I hb.adj h.mat, ← Category.assoc,
      ← E.pairing_adjoint I hb, Category.id_comp]

theorem pic_width_lin (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d) :
    (E.lin I c d B).pic (E.width I c W).pic =
      (E.width I d (W.pull B)).pic := by
  have he := E.pic_width_lin' I h.half hb
  simpa only [HMat.smul_pull, two_smul ℕ, ← add_smul,
    show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] using he

theorem ready_lin (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d) :
    (E.width I d (W.pull B) - (E.width I c W).pull (E.lin I c d B)).Ready 0 := by
  simp [Line.ready_sub, E.pic_width_lin I h hb, ← Line.pull_comp,
        (E.lin_additive ..).zero_comp]

variable {a : Color} {v : QRow ι}

theorem pic_theta_row_twice (hv : v.Integral I.isSome (fun _ => a) c) :
    (2:ℕ) • (E.row I a c v).pic ((a.curve E).theta A).pic =
      (E.width I c ((2:ℕ) • v.sq)).pic := by
  have ho : (1 : HMat Unit).Standard I.isSome (fun _ => a) := by
    rw [← HMat.diagId_univ]; exact .diagId _
  have h := E.pic_width_lin' I ho.integral hv
  rw [E.width_nsmul I ho, width_one, Fintype.sum_unique, axisLine,
      map_nsmul, map_nsmul, Line.pic_pull, ← comp_pic, HMat.one_pull] at h
  exact h

theorem pic_theta_row (hv : v.Integral I.isSome (fun _ => a) c) {n : ℕ} (hn : Even n) :
    (E.row I a c v).pic (n • (a.curve E).theta A).pic =
      (E.width I c (n • v.sq)).pic := by
  obtain ⟨k,rfl⟩ := hn
  rw [← mul_two, map_nsmul, map_nsmul, mul_smul, E.pic_theta_row_twice I hv,
      mul_smul, E.width_nsmul I hv.sq.doubled.standard, map_nsmul]

theorem ready_row (hv : v.Integral I.isSome (fun _ => a) c) {n : ℕ} (hn : Even n) :
    (E.width I c (n • v.sq) - (n • (a.curve E).theta A).pull (E.row I a c v)).Ready 0 := by
  rw [Line.ready_sub, Line.pic_pull, E.pic_theta_row I hv hn,
      ← Line.pull_comp, (E.row_additive ..).zero_comp]
  simp

variable (c)

private theorem pic_widthTerm_zsmul (W : HMat ι) (x : Y ⟶ E.powX A c)
    (n : ℤ) (i j : ι) :
    (n • x).pic (E.widthTerm I c W i j).pic =
      (n ^ 2) • x.pic (E.widthTerm I c W i j).pic := by
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, map_zsmul, map_zsmul, map_zsmul, axisLine, Line.pic_pull,
        ← comp_pic, ← comp_pic, (E.axis_additive ..).zsmul_comp, pic_theta_zsmul,
        smul_comm]
  rw [widthTerm_off _ _ _ _ hne, pic_cross, pic_pull_poincare, pic_pull_poincare,
      (E.axis_additive ..).zsmul_comp,
      ((E.axis_additive ..).comp (E.scalar_additive ..)).zsmul_comp,
      pic_poincare_zsmul_left, pic_poincare_zsmul_right, ← mul_smul, pow_two]

theorem pic_width_zsmul (W : HMat ι) (x : Y ⟶ E.powX A c) (n : ℤ) :
    (n • x).pic (E.width I c W).pic = (n ^ 2) • x.pic (E.width I c W).pic := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h]
  simp only [map_sum, pic_widthTerm_zsmul, Finset.smul_sum]

theorem pic_width_nsmul (W : HMat ι) (x : Y ⟶ E.powX A c) (n : ℕ) :
    (n • x).pic (E.width I c W).pic = (n ^ 2) • x.pic (E.width I c W).pic := by
  simpa only [← Int.natCast_pow, natCast_zsmul] using E.pic_width_zsmul I c W x n

variable {c}

theorem ready_width_nsmul (h : W.Standard g c) (n : ℕ) :
    (E.width I c ((n ^ 2) • W) - (E.width I c W).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub, pull_zero_width, ← Line.pull_comp, Hom.comp_nsmul, Category.comp_id,
      smul_zero, pull_zero_width, E.width_nsmul I h]
  simp [pic_width_nsmul]

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Width/Rename.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {ι κ : Type} {c : ι → Color} {d : κ → Color}
  {W : HMat ι} {s : Finset ι}

private theorem pull_widthTerm_eq
    {u : E.powX A d ⟶ E.powX A c}
    {V : HMat κ} {i j : ι} {k l : κ} (hc : c i = d k) (hc' : c j = d l)
    (he : i = j ↔ k = l)
    (hx : u ≫ E.axis A c i = E.axisAt A (c i) d k)
    (hy : u ≫ E.axis A c j = E.axisAt A (c j) d l)
    (h : W i j = V k l) :
    (E.widthTerm I c W i j).pull u = E.widthTerm I d V k l := by
  rcases eq_or_ne i j with rfl|hn
  · obtain rfl := he.mp rfl
    rw [widthTerm_diag, widthTerm_diag, Line.pull_zsmul, h, axisLine,
        ← Line.pull_comp, hx, hc, axisAt_self, axisLine]
  rw [widthTerm_off _ _ _ _ hn, widthTerm_off _ _ _ _ (mt he.mpr hn), h,
      pull_cross, hx, hy, hc, hc', axisAt_self, axisAt_self]

theorem pull_width_rename {u : E.powX A d ⟶ E.powX A c} {f : ι → κ}
    (h : W.On s) (hf : Set.InjOn f s) (hc : ∀ i ∈ s, d (f i) = c i)
    (hu : ∀ i ∈ s, u ≫ E.axis A c i = E.axisAt A (c i) d (f i)) :
    (E.width I c W).pull u = E.width I d (W.ren f) := by
  classical
  rw [E.width_of_on I c h, E.width_of_on I d (h.ren f), Line.pull_sum, Finset.sum_image hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Line.pull_sum, Finset.sum_image hf]
  exact Finset.sum_congr rfl fun j hj => E.pull_widthTerm_eq I
    (hc i hi).symm (hc j hj).symm ⟨congrArg f, hf hi hj⟩
    (hu i hi) (hu j hj) (h.ren_apply hf hi hj).symm

variable (c d)

theorem pull_width_axes_on {f : ι → κ} (h : W.On s) (hf : Set.InjOn f s) :
    (E.width I (d ∘ f) W).pull (E.axes A d f) = E.width I d (W.ren f) :=
  E.pull_width_rename I h hf (fun _ _ => rfl) fun i _ => (E.axisAt_self A d (f i)).symm

theorem pull_width_axes {f : ι → κ} (W : HMat ι) (hf : Function.Injective f) :
    (E.width I (d ∘ f) W).pull (E.axes A d f) = E.width I d (W.ren f) := by
  obtain ⟨s,h⟩ := W.exists_on
  exact E.pull_width_axes_on I d h hf.injOn

theorem lin_axis_selectOn (f : ι → κ) {i} (hi : i ∈ s) :
    E.lin I c d (QMat.selectOn s f) ≫ E.axis A c i =
      E.axisAt A (c i) d (f i) := by
  classical
  apply lin_axis_proj
  · simp [QMat.selectOn_apply, hi]
  · intro j hj; simp [QMat.selectOn_apply, Ne.symm hj]

theorem pull_width_selectOn {f : ι → κ} (h : W.On s)
    (hf : Set.InjOn f s) (hc : ∀ i ∈ s, d (f i) = c i) :
    (E.width I c W).pull (E.lin I c d (QMat.selectOn s f)) =
      E.width I d (W.pull (QMat.selectOn s f)) := by
  rw [← h.ren_eq]
  exact E.pull_width_rename I h hf hc fun i hi => E.lin_axis_selectOn I c d f hi

theorem pull_width_select [Finite ι] {f : ι → κ} (W : HMat ι)
    (hf : Function.Injective f) (hc : ∀ i, d (f i) = c i) :
    (E.width I c W).pull (E.lin I c d (QMat.select f)) =
      E.width I d (W.pull (QMat.select f)) := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [← HMat.ren_eq_pull]
  exact E.pull_width_rename I h hf.injOn (fun i _ => hc i)
    fun i _ => E.lin_axis_select I c d f i

theorem width_restr_of_on (h : W.On s) :
    (E.width I (c ∘ ((↑) : s → ι)) (W.restr s)).pull (E.axes A c ((↑) : s → ι)) = E.width I c W := by
  rw [E.pull_width_axes I c _ Subtype.val_injective, h.ren_restr_subtype]

theorem pull_width_pad [Finite κ] {f : κ → ι} (W : HMat ι) (hf : Function.Injective f) :
    (E.width I c W).pull (E.pad A c f) = E.width I (c ∘ f) (W.select f) := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨s,h⟩ := W.exists_on
  let r := Finset.univ.image f
  have hn (i) (hi : i ∉ r) : i ∉ Set.range f := by simpa [r, Set.mem_range] using hi
  rw [E.width_of_on I c (h.mono (Finset.subset_union_left (s₂ := r))), width_fintype]
  simp only [Line.pull_sum]
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := r))]
  swap
  · exact fun i _ hi => Finset.sum_eq_zero fun j _ =>
      E.pull_widthTerm_of_zero I W (.inl (E.pad_axis_of_notMem A c (hn i hi)))
  dsimp only [r]
  rw [Finset.sum_image hf.injOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := Finset.univ.image f))]
  swap
  · exact fun j _ hj => E.pull_widthTerm_of_zero I W (.inr (E.pad_axis_of_notMem A c (hn j hj)))
  rw [Finset.sum_image hf.injOn]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hx (k : κ) : E.pad A c f ≫ E.axis A c (f k) = E.axisAt A (c (f k)) (c ∘ f) k :=
    (E.pad_axis A c hf k).trans (E.axisAt_self ..).symm
  exact E.pull_widthTerm_eq I rfl rfl hf.eq_iff (hx k) (hx l) (W.select_apply ..).symm

theorem pull_width_select_adj [Finite κ] {f : κ → ι} (W : HMat ι)
    (hf : Function.Injective f) (hc : ∀ j, c (f j) = d j) :
    (E.width I c W).pull (E.lin I c d (QMat.select f).adj) =
      E.width I d (W.pull (QMat.select f).adj) := by
  rw [← show c ∘ f = d from funext hc, E.lin_select_adj I c hf, HMat.pull_adj]
  exact E.pull_width_pad I c W hf

theorem pull_width_diagId (W : HMat ι) (s : Finset ι) :
    (E.width I c W).pull (E.lin I c c (QMat.diagId s)) =
      E.width I c (W.pull (QMat.diagId s)) := by
  rw [lin_diagId, Line.pull_comp, E.pull_width_pad I c W Subtype.val_injective,
      E.pull_width_axes I c _ Subtype.val_injective, HMat.ren_eq_pull]
  exact congrArg (E.width I c) (W.restr_pull_pick s)

theorem width_pull_eq {Y : Space A} (h : W.On s)
    {x y : Y ⟶ E.powX A c}
    (he : ∀ i ∈ s, x ≫ E.axis A c i = y ≫ E.axis A c i) :
    (E.width I c W).pull x = (E.width I c W).pull y := by
  rw [← E.width_restr_of_on I c h, ← Line.pull_comp, ← Line.pull_comp]
  exact congrArg _ (axes_ext fun i : s => he i i.property)

variable [(E.powX A c).ProperConnected] {v : (E.powX A c).Fn}

theorem width_sect_apply (h : W.On s) (hv : v ∈ (E.width I c W).sects)
    {R} {x y : E.powX A c R} (he : ∀ i ∈ s, x i = y i) : v x = v y := by
  rw [← E.width_restr_of_on I c h] at hv
  exact E.axes_sect_apply c Subtype.val_injective hv fun i => he i i.property

theorem width_sect_comap (h : W.On s) (hv : v ∈ (E.width I c W).sects)
    {Y : Space A} {x y : Y ⟶ E.powX A c}
    (he : ∀ i ∈ s, x ≫ E.axis A c i = y ≫ E.axis A c i) :
    x.comap v = y.comap v :=
  Fn.ext _ _ fun z => E.width_sect_apply I c h hv fun i hi =>
    congrArg (fun u => Hom.app u z) (he i hi)

theorem width_sect_diagId (h : W.On s) (hv : v ∈ (E.width I c W).sects) :
    (E.lin I c c (QMat.diagId s)).comap v = v := by
  rw [← E.width_restr_of_on I c h] at hv
  rw [lin_diagId]
  exact E.axes_sect c Subtype.val_injective hv

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Width/Has.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A] {I : OptI A}
  {ι κ : Type} {c : ι → Color} {d : κ → Color}
  {W V : HMat ι} {L M : Line (E.powX A c)}
  {a : Color} {u v : QRow ι}

namespace HasWidth

theorem integral (h : E.HasWidth I c L W) : W.Integral I.isSome c := by
  induction h with
  | zero => exact .zero
  | theta_affine hv => exact hv.sq
  | add _ _ h1 h2 => exact h1.add h2
  | neg _ h => exact h.neg
  | of_pic _ _ h => exact h

theorem sub (h : E.HasWidth I c L W) (k : E.HasWidth I c M V) :
    E.HasWidth I c (L-M) (W-V) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem nsmul (h : E.HasWidth I c L W) (n : ℕ) :
    E.HasWidth I c (n • L) (n • W) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem zsmul (h : E.HasWidth I c L W) (n : ℤ) :
    E.HasWidth I c (n • L) (n • W) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul, negSucc_zsmul]; exact (h.nsmul _).neg

theorem sum {α : Type*} {s : Finset α} {f : α → Line (E.powX A c)} {w : α → HMat ι}
    (h : ∀ i ∈ s, E.HasWidth I c (f i) (w i)) :
    E.HasWidth I c (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem theta_row (hv : v.Integral I.isSome (fun _ => a) c) :
    E.HasWidth I c (((a.curve E).theta A).pull (E.row I a c v)) v.sq := by
  simpa using theta_affine hv (0 : pt A ⟶ (a.curve E).X A)

theorem axis (i : ι) : E.HasWidth I c (E.axisLine A c i) (.diagId {i}) := by
  rw [← QMat.sq_unitRow, axisLine, ← E.row_unitRow I]
  exact theta_row (.unitRow i)

theorem poincare_row (hu : u.Integral I.isSome (fun _ => a) c)
    (hv : v.Integral I.isSome (fun _ => a) c) :
    E.HasWidth I c ((a.curve E).poincare (E.row I a c u) (E.row I a c v)) (u.cross v) := by
  rw [poincare, ← E.row_add I hv, QMat.cross, sub_sub]
  exact (theta_row (hu.add hv)).sub ((theta_row hu).add (theta_row hv))

theorem pull (h : E.HasWidth I c L W) {B : QMat ι κ} (hb : B.Integral I.isSome c d) :
    E.HasWidth I d (L.pull (E.lin I c d B)) (W.pull B) := by
  induction h with
  | zero => rw [Line.pull_zero, HMat.zero_pull]; exact .zero
  | theta_affine hv t =>
    rw [← Line.pull_comp, ← Category.assoc, ← E.row_mul I hv hb, ← QMat.sq_mul]
    exact theta_affine (hv.mul hb) t
  | add _ _ h1 h2 => rw [Line.pull_add, HMat.add_pull]; exact h1.add h2
  | neg _ h => rw [Line.pull_neg, HMat.neg_pull]; exact h.neg
  | of_pic _ he h =>
    exact h.of_pic (by rw [Line.pic_pull, Line.pic_pull, he])

theorem translate (h : E.HasWidth I c L W) (x : pt A ⟶ E.powX A c) :
    E.HasWidth I c (L.pull (Space.translate x)) W := by
  induction h with
  | zero => rw [Line.pull_zero]; exact .zero
  | theta_affine hv t =>
    rw [← Line.pull_comp, ← Category.assoc, (E.row_additive ..).translate_comp,
        Category.assoc, ← Space.translate_add]
    exact theta_affine hv _
  | add _ _ h1 h2 => rw [Line.pull_add]; exact h1.add h2
  | neg _ h => rw [Line.pull_neg]; exact h.neg
  | of_pic _ he h =>
    exact h.of_pic (by rw [Line.pic_pull, Line.pic_pull, he])

theorem affine (h : E.HasWidth I c L W) {B : QMat ι κ} (hb : B.Integral I.isSome c d)
    (x : pt A ⟶ E.powX A c) :
    E.HasWidth I d (L.pull (E.lin I c d B ≫ Space.translate x)) (W.pull B) :=
  (h.translate x).pull hb

theorem base (h : E.HasWidth I c L W) {B : Type} [CommRing B] [E.Smooth B] (φ : A →+* B) :
    E.HasWidth (I.map φ) c (L.base φ) W := by
  induction h with
  | zero => rw [Line.base_zero]; exact HasWidth.zero
  | @theta_affine a v hv t =>
    have k := theta_affine (I := I.map φ) (E := E) hv (show pt B ⟶ (a.curve E).X B from t.base φ)
    rw [← E.base_row I a c v φ] at k
    exact k
  | add _ _ h1 h2 => rw [Line.base_add]; exact h1.add h2
  | neg _ h => rw [Line.base_neg]; exact h.neg
  | of_pic _ he h => exact h.of_pic (congrArg ((E.powX A c).extendPic φ) he)

theorem of_none (h : E.HasWidth .none c L W) : E.HasWidth I c L W := by
  induction h with
  | zero => exact .zero
  | theta_affine hv t =>
    rw [E.row_indep .none I hv]
    exact theta_affine (hv.int_mono (by simp)) t
  | add _ _ h1 h2 => exact h1.add h2
  | neg _ h => exact h.neg
  | of_pic _ he h => exact h.of_pic he

end HasWidth

private theorem sum_cross {s} (h : W.On s) :
    ∑ i ∈ s, (QMat.unitRow i).cross (QMat.unitRow i * W.mat) = (2:ℕ) • W := by
  apply HMat.ext
  rw [HMat.mat_sum, two_smul, HMat.mat_add]
  have hl : ∑ i ∈ s, QMat.unitCol i * (QMat.unitRow i * W.mat) = W.mat := by
    simp only [← QMat.mul_assoc, ← QMat.sum_mul, ← QMat.diagId_eq_sum]
    exact h.rows.diagId_mul
  have hr : ∑ i ∈ s, (W.mat * QMat.unitCol i) * QMat.unitRow i = W.mat := by
    simp only [QMat.mul_assoc, ← QMat.mul_sum, ← QMat.diagId_eq_sum]
    exact h.cols.mul_diagId
  simp [HMat.mat_cross, Finset.sum_add_distrib, hl, hr]

variable (E I)

theorem hasWidth_diag (h : W.Integral I.isSome c) (hd : W.Diagonal) :
    E.HasWidth I c (E.width I c W) W := by
  obtain ⟨s,hs⟩ := W.exists_on
  rw [E.width_of_diag I c hs hd]
  conv_rhs => rw [hd.eq_sum hs]
  refine HasWidth.sum fun i _ => ?_
  obtain ⟨b,hb⟩ := h.int_diagonal i
  rw [← hb, Int.floor_intCast, Int.cast_smul_eq_zsmul]
  exact (HasWidth.axis i).zsmul _

variable [CubeLaw]

private theorem hasWidth_twice (h : W.Integral I.isSome c) :
    E.HasWidth I c (E.width I c ((2:ℕ) • W)) ((2:ℕ) • W) := by
  obtain ⟨s,hs⟩ := W.exists_on
  let u := E.lin I c c W.mat
  let P i := ((c i).curve E).poincare (E.axis A c i) (u ≫ E.axis A c i)
  have hP : E.HasWidth I c (∑ i ∈ s, P i) ((2:ℕ) • W) := by
    rw [← sum_cross hs]
    refine HasWidth.sum fun i _ => ?_
    simpa only [row_unitRow, ← lin_axis_row] using HasWidth.poincare_row (E := E) (I := I)
      (.unitRow i) ((QMat.Graded.unitRow i).mul h.mat)
  refine hP.of_pic ?_
  rw [map_sum, E.width_twice_pic I h,
      E.pairing_of_support (s := s) _ _ _ (fun i hi => E.lin_axis_of_notMem I c c hs.rows hi)]
  rfl

theorem hasWidth_doubled (h : W.Doubled I.isSome c) :
    E.HasWidth I c (E.width I c W) W := by
  simpa only [two_smul, ← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
    using E.hasWidth_twice I h.half

theorem hasWidth (h : W.Standard I.isSome c) :
    E.HasWidth I c (E.width I c W) W := by
  rw [← sub_add_cancel W W.diagPart, E.width_add I h.diagPart]
  exact (E.hasWidth_doubled I h.sub_diagPart).add
    (E.hasWidth_diag I h.diagPart.integral W.diagPart_diagonal)

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Width/Normal.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

variable {A : Type} [CommRing A]

private theorem pic_const [IsLocalRing A] {Y Z : Space A} (L : Line Z) (t : pt A ⟶ Z) :
    (Y.toPt ≫ t).pic L.pic = 0 := by
  obtain ⟨s,h⟩ := (Universal.pt A).ff.line (L.pull t)
  rw [comp_pic, ← Line.pic_pull, Line.pic_eq_zero.mpr ⟨s,h.mem,h.unit⟩, map_zero]

variable (E : Curve) [E.Smooth A] [CubeLaw] (I : OptI A)
  {ι : Type} {c : ι → Color}
  {a : Color} {v : QRow ι}

theorem row_poincare {Y : Space A} (hv : v.Integral I.isSome (fun _ => a) c)
    (x : Y ⟶ E.powX A c) (t : Y ⟶ (a.curve E).X A) :
    ((a.curve E).poincare (x ≫ E.row I a c v) t).pic =
      E.pairing c x ((Hom.pi (fun _ : Unit => t)) ≫ E.lin I c (fun _ => a) v.adj) := by
  rw [← E.pairing_adjoint I hv, pairing_fintype, Fintype.sum_unique]; rfl

theorem double_theta_row (hv : v.Integral I.isSome (fun _ => a) c) :
    ((((a.curve E).theta A).pull (E.row I a c v)).pull (2 • 𝟙 _)).pic =
      (E.width I c ((4:ℕ) • v.sq)).pic := by
  rw [← Line.pull_comp, (E.row_additive ..).nsmul_comp, Category.id_comp,
      Line.pic_pull, pic_theta_nsmul, ← E.pic_theta_row I hv (show Even (4:ℕ) from ⟨2,rfl⟩),
      map_nsmul, map_nsmul]
  rfl

private theorem double_affine [IsLocalRing A] (hv : v.Integral I.isSome (fun _ => a) c)
    (t : pt A ⟶ (a.curve E).X A) :
    ∃ p : pt A ⟶ E.powX A c,
      ((((a.curve E).theta A).pull (E.row I a c v ≫ Space.translate t)).pull (2 • 𝟙 _)).pic =
        (E.width I c ((4:ℕ) • v.sq)).pic + E.pairing c (𝟙 _) (toPt _ ≫ p) := by
  refine ⟨Hom.pi (fun _ : Unit => 2 • t) ≫ E.lin I c (fun _ => a) v.adj, ?_⟩
  rw [← E.double_theta_row I hv, ← Line.pull_comp, ← Line.pull_comp, ← Category.assoc,
      Space.comp_translate, Line.pic_pull, Line.pic_pull, pic_theta_add, pic_const, add_zero,
      (E.row_additive ..).nsmul_comp, pic_poincare_nsmul_left, ← pic_poincare_nsmul_right,
      E.row_poincare I hv, ← Hom.comp_nsmul]
  rfl

variable {E I} {W : HMat ι}

omit [CubeLaw] in

theorem doubled_four {g : Prop} (h : W.Integral g c) :
    ((4:ℕ) • W).Doubled g c := by
  rw [show (4:ℕ) = 2 * 2 from rfl, mul_smul]
  exact h.doubled.nsmul _

variable [Finite ι]

theorem pairing_add_right {Y : Space A} (x y z : Y ⟶ E.powX A c) :
    E.pairing c x (y+z) = E.pairing c x y + E.pairing c x z := by
  let := Fintype.ofFinite ι
  simp only [pairing_fintype, (E.axis_additive ..).add_comp, pic_poincare_add_right,
    Finset.sum_add_distrib]

theorem pairing_neg_right {Y : Space A} (x y : Y ⟶ E.powX A c) :
    E.pairing c x (-y) = - E.pairing c x y := by
  rw [eq_neg_iff_add_eq_zero, ← pairing_add_right, neg_add_cancel, pairing_zero_right]

theorem HasWidth.normal [IsLocalRing A] {L} (h : E.HasWidth I c L W) :
    ∃ p : pt A ⟶ E.powX A c,
      (L.pull (2 • 𝟙 _)).pic =
        (E.width I c ((4:ℕ) • W)).pic + E.pairing c (𝟙 _) (toPt _ ≫ p) := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | theta_affine hv t => exact E.double_affine I hv t
  | add h k ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    refine ⟨p+q, ?_⟩
    rw [Line.pull_add, map_add, smul_add, E.width_add I (doubled_four k.integral).standard,
      map_add, hp, hq, Hom.comp_add, pairing_add_right]
    exact add_add_add_comm ..
  | neg h ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨-p, ?_⟩
    rw [Line.pull_neg, map_neg, smul_neg, E.width_neg I (doubled_four h.integral).standard,
      map_neg, hp, Hom.comp_neg, pairing_neg_right, neg_add]
  | of_pic _ he ih =>
    simp_rw [Line.pic_pull, he] at ih
    simpa only [Line.pic_pull] using ih

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Width/Pull.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

variable {ι κ μ : Type}

theorem width_nsmul_pull (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    (n • W).pull B = n • W.pull B :=
  map_nsmul (HMat.pullL B) n W

theorem width_pull_nsmul (W : HMat ι) (B : QMat ι κ) (n : ℕ) :
    W.pull (n • B) = (n ^ 2) • W.pull B := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ (n ^ 2)]
  apply HMat.ext
  simp [pow_two, mul_smul]

namespace Curve

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {A' : Type} [CommRing A'] [E.Smooth A']
  {c : ι → Color} {d : κ → Color} {e : μ → Color}
  {W V : HMat ι} {g : Prop} {B : QMat ι κ} {C : QMat κ μ}

section

variable (c d)

@[simp] theorem widthPullN_one (W : HMat ι) (s : (E.powX A c).Fn) :
    E.widthPullN I c W 1 s = s := by simp [widthPullN]

@[simp] theorem widthPullN_zero_width (n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPullN I c 0 n s = (n • 𝟙 (E.powX A c)).comap s := by simp [widthPullN]

@[simp] theorem widthPull_zero_width (B : QMat ι κ) (s : (E.powX A c).Fn) :
    E.widthPull I c d 0 B s = (E.lin I c d B).comap s := by simp [widthPull]

@[simp] theorem widthPull_one [Finite ι] (W : HMat ι) (s : (E.powX A c).Fn) :
    E.widthPull I c c W 1 s = s := by simp [widthPull]

theorem widthPull_diagId (W : HMat ι) (t : Finset ι) (s : (E.powX A c).Fn) :
    E.widthPull I c c W (QMat.diagId t) s =
      (E.lin I c c (QMat.diagId t)).comap s := by
  rw [widthPull, ← E.pull_width_diagId I c W t, Line.cpull_pull]

end

theorem widthPull_indep (J : OptI A) (h : W.Integral False c) (hb : B.Integral False c d) :
    E.widthPull I c d W B = E.widthPull J c d W B := by
  unfold widthPull
  rw [E.width_indep I J h, E.lin_indep I J hb, E.width_indep I J (h.pull hb)]

theorem widthPullN_indep (J : OptI A) (h : W.Integral False c) (n : ℕ) :
    E.widthPullN I c W n = E.widthPullN J c W n := by
  unfold widthPullN
  rw [E.width_indep I J h, E.width_indep I J (h.nsmul _)]

variable [CubeLaw]

theorem widthPull_mem (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    {s} (hs : s ∈ (E.width I c W).sects) :
    E.widthPull I c d W B s ∈ (E.width I d (W.pull B)).sects :=
  (E.ready_lin I h hb).cpull_mem hs

theorem widthPullN_mem (h : W.Standard g c)
    {s} (hs : s ∈ (E.width I c W).sects) (n : ℕ) :
    E.widthPullN I c W n s ∈ (E.width I c ((n ^ 2) • W)).sects :=
  (E.ready_width_nsmul I h n).cpull_mem hs

theorem widthPull_mul [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (k : V.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (s t : (E.powX A c).Fn) :
    E.widthPull I c d (W+V) B (s*t) =
      E.widthPull I c d W B s * E.widthPull I c d V B t := by
  rw [widthPull, E.width_add I k.standard, HMat.add_pull,
      E.width_add I (k.pull hb).standard]
  exact (E.ready_lin I h hb).cpull_mul (E.ready_lin I k hb) s t

theorem widthPullN_mul [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (k : V.Standard g c)
    (n : ℕ) (s t : (E.powX A c).Fn) :
    E.widthPullN I c (W+V) n (s*t) =
      E.widthPullN I c W n s * E.widthPullN I c V n t := by
  rw [widthPullN, E.width_add I k, smul_add, E.width_add I (k.nsmul _)]
  exact (E.ready_width_nsmul I h n).cpull_mul (E.ready_width_nsmul I k n) s t

theorem widthPull_pow [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (s : (E.powX A c).Fn) (k : ℕ) :
    E.widthPull I c d (k • W) B (s ^ k) = E.widthPull I c d W B s ^ k := by
  rw [widthPull, E.width_nsmul I h.standard, width_nsmul_pull,
      E.width_nsmul I (h.pull hb).standard]
  exact (E.ready_lin I h hb).cpull_pow s k

theorem widthPullN_pow [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (n : ℕ) (s : (E.powX A c).Fn) (k : ℕ) :
    E.widthPullN I c (k • W) n (s ^ k) = E.widthPullN I c W n s ^ k := by
  rw [widthPullN, E.width_nsmul I h, smul_comm, E.width_nsmul I (h.nsmul _)]
  exact (E.ready_width_nsmul I h n).cpull_pow s k

theorem extend_widthPull [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (φ : A →+* A') (s : (E.powX A c).Fn) :
    (E.powX A d).extend φ (E.widthPull I c d W B s) =
      E.widthPull (I.map φ) c d W B ((E.powX A c).extend φ s) := by
  rw [widthPull, (E.ready_lin I h hb).extend_cpull, base_width, base_width, base_lin]
  rfl

theorem extend_widthPullN [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (n : ℕ) (φ : A →+* A') (s : (E.powX A c).Fn) :
    (E.powX A c).extend φ (E.widthPullN I c W n s) =
      E.widthPullN (I.map φ) c W n ((E.powX A c).extend φ s) := by
  rw [widthPullN, (E.ready_width_nsmul I h n).extend_cpull, base_width, base_width, Hom.base_nsmul]
  rfl

theorem widthPull_widthPull [(E.powX A e).ProperConnected]
    (h : W.Doubled I.isSome c)
    (hb : B.Integral I.isSome c d) (hc : C.Integral I.isSome d e)
    (s : (E.powX A c).Fn) :
    E.widthPull I d e (W.pull B) C (E.widthPull I c d W B s) =
      E.widthPull I c e W (B*C) s := by
  unfold widthPull
  rw [(E.ready_lin I h hb).cpull_cpull (E.ready_lin I (h.pull hb) hc)
        (E.lin_additive ..).zero_comp,
      E.lin_mul I hb hc, HMat.pull_mul]

theorem widthPullN_widthPull [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPullN I d (W.pull B) n (E.widthPull I c d W B s) =
      E.widthPull I c d W (n • B) s := by
  unfold widthPull widthPullN
  rw [(E.ready_lin I h hb).cpull_cpull (E.ready_width_nsmul I (h.pull hb).standard n)
        (by simp), width_pull_nsmul, (E.lin_additive ..).nsmul_comp,
      Category.id_comp, E.lin_nsmul I hb]

theorem widthPull_widthPullN' [(E.powX A d).ProperConnected]
    (h : W.Standard g c) (hb : B.Integral I.isSome c d)
    (n : ℕ) (hn : ((n ^ 2) • W).Doubled I.isSome c) (s : (E.powX A c).Fn) :
    E.widthPull I c d ((n ^ 2) • W) B (E.widthPullN I c W n s) =
      E.widthPull I c d W (n • B) s := by
  unfold widthPull widthPullN
  rw [(E.ready_width_nsmul I h n).cpull_cpull (E.ready_lin I hn hb)
        (E.lin_additive ..).zero_comp, width_pull_nsmul, width_nsmul_pull,
      Hom.comp_nsmul, Category.comp_id, E.lin_nsmul I hb]

theorem widthPull_widthPullN [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPull I c d ((n ^ 2) • W) B (E.widthPullN I c W n s) =
      E.widthPull I c d W (n • B) s :=
  E.widthPull_widthPullN' I h.standard hb n (h.nsmul _) s

theorem widthPullN_widthPullN [(E.powX A c).ProperConnected]
    (h : W.Standard g c) (m n : ℕ) (s : (E.powX A c).Fn) :
    E.widthPullN I c ((m ^ 2) • W) n (E.widthPullN I c W m s) =
      E.widthPullN I c W (m*n) s := by
  unfold widthPullN
  rw [(E.ready_width_nsmul I h m).cpull_cpull
        (E.ready_width_nsmul I (h.nsmul _) n) (by simp),
      Hom.comp_nsmul, Category.comp_id, ← mul_smul, ← mul_smul,
      ← mul_pow, mul_comm n m]

end Curve

variable {A : Type} [CommRing A]

namespace AG.Line

variable {X Y : Space A} [Space.Group (X := Y)] [Y.ProperConnected]
  {L : Line X} {M : Line Y}

private theorem family {F : Y.prod Y ⟶ X}
    (hf : (M.pull (Y.fst Y) - L.pull F).Ready 0)
    {s : X.Fn} (hs : s ∈ L.sects) :
    L.cpull (Hom.pair (𝟙 Y) 0 ≫ F) M 0 s =
      L.cpull (Hom.pair (𝟙 Y) (𝟙 Y) ≫ F) M 0 s := by
  let π := Y.fst Y
  let t := L.cpull F (M.pull π) 0 s
  have ht : t ∈ (M.pull π).sects := hf.cpull_mem hs
  have he (f : Y ⟶ Y) (hz : f.Additive) :
      L.cpull (Hom.pair (𝟙 Y) f ≫ F) M 0 s = (Hom.pair (𝟙 Y) f).comap t := by
    let i := Hom.pair (𝟙 Y) f
    have hp : (M.pull π).pull i = M := rfl
    have hr : (M - (M.pull π).pull i).Ready 0 := by rw [hp, sub_self]; exact .zero
    exact (hf.cpull_cpull hr ((Hom.Additive.pair .id hz).zero_comp) s).symm.trans
      ((M.pull π).cpull_pull i 0 t)
  rw [he 0 .zero, he (𝟙 Y) .id]
  apply Fn.ext; intro R y
  exact fiber_const .fst (i := Hom.pair (𝟙 Y) 0) rfl ht
    (x := (y,0)) (y := (y,y)) rfl

theorem cpull_project [Space.Group (X := X)] {Z : Space A} [Space.Group (X := Z)]
    {p : X ⟶ Z} (hp : p.Additive)
    (hproj : ∀ a b : Y.prod Y ⟶ X, a ≫ p = b ≫ p → a.pic L.pic = b.pic L.pic)
    {u v : Y ⟶ X} (hu : u.Additive) (hv : v.Additive) (he : u ≫ p = v ≫ p)
    (hr : (M - L.pull u).Ready 0) {s : X.Fn} (hs : s ∈ L.sects) :
    L.cpull u M 0 s = L.cpull v M 0 s := by
  let π := Y.fst Y
  let σ := Y.snd Y
  let F := π ≫ u + σ ≫ (v-u)
  have hF : F.Additive :=
    .add ((Hom.Additive.fst).comp hu) ((Hom.Additive.snd).comp (hv.sub hu))
  have hf : (M.pull π - L.pull F).Ready 0 := by
    rw [ready_sub, ← pull_comp, ← pull_comp,
        hF.zero_comp, (show π.Additive from .fst).zero_comp, pic_pull, pic_pull]
    obtain ⟨hz, hc⟩ := ready_sub.mp hr
    rw [← pull_comp, hu.zero_comp] at hz
    refine ⟨hz, ?_⟩
    rw [← hc, pic_pull, ← comp_pic]
    apply hproj
    simp [F, hp.add_comp, hp.sub_comp, he]
  have h0 : Hom.pair (𝟙 Y) 0 ≫ F = u := by
    change u + (0 : Y ⟶ Y) ≫ (v-u) = _
    rw [(hv.sub hu).zero_comp, add_zero]
  have h1 : Hom.pair (𝟙 Y) (𝟙 Y) ≫ F = v := by
    change u + (v-u) = _
    rw [add_comm, sub_add_cancel]
  exact h0 ▸ h1 ▸ family hf hs

end AG.Line

theorem width_pull_congr {W : HMat ι} {B C : QMat ι κ}
    (h : W.mat * B = W.mat * C) : W.pull B = W.pull C := by
  apply HMat.ext
  have hd : B.adj * W.mat = C.adj * W.mat := by simpa using congrArg QMat.adj h
  rw [HMat.mat_pull, HMat.mat_pull, hd, QMat.mul_assoc, h, QMat.mul_assoc]

namespace Curve

variable [CubeLaw] (E : Curve) [E.Smooth A] (I : OptI A)
  {c : ι → Color} {d : κ → Color}
  {W : HMat ι} {B C : QMat ι κ}

private theorem project_pic (h : W.Integral I.isSome c)
    {Y : Space A} (x y : Y ⟶ E.powX A c)
    (he : x ≫ E.lin I c c W.mat = y ≫ E.lin I c c W.mat) :
    x.pic (E.width I c ((2:ℕ) • W)).pic = y.pic (E.width I c ((2:ℕ) • W)).pic := by
  have adj (u : Y ⟶ E.powX A c) :
      E.pairing c u (y ≫ E.lin I c c W.mat) =
        E.pairing c (u ≫ E.lin I c c W.mat) y := by
    rw [E.pairing_adjoint I h.mat]; simp
  rw [E.pic_width_twice I h, E.pic_width_twice I h, he, adj x, adj y, he]

theorem widthPull_congr [(E.powX A d).ProperConnected]
    (h : W.Doubled I.isSome c)
    (hb : B.Integral I.isSome c d) (hc : C.Integral I.isSome c d)
    {s} (hs : s ∈ (E.width I c W).sects)
    (he : W.mat * B = W.mat * C) :
    E.widthPull I c d W B s = E.widthPull I c d W C s := by
  let H := (2:ℝ)⁻¹ • W
  have hh : H.Integral I.isSome c := h.half
  have h2 : (2:ℕ) • H = W := by
    rw [two_smul, ← two_smul ℝ]
    exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) W
  unfold widthPull
  rw [← width_pull_congr he]
  refine Line.cpull_project (E.lin_additive I c c H.mat) ?_
    (E.lin_additive ..) (E.lin_additive ..) ?_ (E.ready_lin I h hb) hs
  · intro x y e
    simpa only [h2] using E.project_pic I hh x y e
  · have hh' : H.mat * B = H.mat * C := by simp [H, he]
    rw [← E.lin_mul I hh.mat hb, ← E.lin_mul I hh.mat hc, hh']

end Curve

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Width/Strict.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A] {I : OptI A}
  {ι κ : Type} {c : ι → Color} {d : κ → Color}
  {L M : Line (E.powX A c)} {W V : HMat ι}

namespace StrictWidth

theorem zero : E.StrictWidth I c 0 0 :=
  ⟨.zero, Line.pull_zero _, by simp⟩

theorem add (h : E.StrictWidth I c L W) (k : E.StrictWidth I c M V) :
    E.StrictWidth I c (L+M) (W+V) where
  integral := h.integral.add k.integral
  rigidified := by rw [Line.pull_add, h.rigidified, k.rigidified, add_zero]
  double := by
    rw [Line.pull_add, map_add, h.double, k.double, smul_add,
        E.width_add I (doubled_four k.integral).standard, map_add]

theorem neg (h : E.StrictWidth I c L W) :
    E.StrictWidth I c (-L) (-W) where
  integral := h.integral.neg
  rigidified := by rw [Line.pull_neg, h.rigidified, neg_zero]
  double := by
    rw [Line.pull_neg, map_neg, h.double, smul_neg,
        E.width_neg I (doubled_four h.integral).standard, map_neg]

theorem sub (h : E.StrictWidth I c L W) (k : E.StrictWidth I c M V) :
    E.StrictWidth I c (L-M) (W-V) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem nsmul (h : E.StrictWidth I c L W) (n : ℕ) :
    E.StrictWidth I c (n • L) (n • W) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem zsmul (h : E.StrictWidth I c L W) (n : ℤ) :
    E.StrictWidth I c (n • L) (n • W) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul, negSucc_zsmul]; exact (h.nsmul _).neg

theorem sum {α : Type*} {s : Finset α} {f : α → Line (E.powX A c)} {w : α → HMat ι}
    (h : ∀ i ∈ s, E.StrictWidth I c (f i) (w i)) :
    E.StrictWidth I c (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_ready (h : E.StrictWidth I c L W) (r : (M-L).Ready 0) :
    E.StrictWidth I c M W where
  integral := h.integral
  rigidified := (Line.ready_sub.mp r).1.symm.trans h.rigidified
  double := by rw [← h.double, Line.pic_pull, Line.pic_pull, (Line.ready_sub.mp r).2]

theorem ready (h : E.StrictWidth I c L W) :
    (E.width I c ((4:ℕ) • W) - L.pull (2 • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub, ← Line.pull_comp, pull_zero_width, Hom.comp_nsmul, Category.comp_id,
      smul_zero]
  exact ⟨h.rigidified, h.double⟩

theorem base (h : E.StrictWidth I c L W) {B : Type} [CommRing B] [E.Smooth B] (φ : A →+* B) :
    E.StrictWidth (I.map φ) c (L.base φ) W where
  integral := h.integral
  rigidified := congrArg (fun v => Line.base v φ) h.rigidified
  double := by
    rw [← E.base_width I c _ φ]
    exact congrArg ((E.powX A c).extendPic φ) h.double

theorem of_none (h : E.StrictWidth .none c L W) : E.StrictWidth I c L W where
  integral := h.integral.int_mono (by simp)
  rigidified := h.rigidified
  double := by rw [h.double, E.width_indep .none I (h.integral.nsmul _)]

variable [CubeLaw]

theorem theta_row {a : Color} {v : QRow ι} (hv : v.Integral I.isSome (fun _ => a) c) :
    E.StrictWidth I c (((a.curve E).theta A).pull (E.row I a c v)) v.sq :=
  ⟨hv.sq, by rw [← Line.pull_comp, (E.row_additive ..).zero_comp, pull_zero_theta],
    E.double_theta_row I hv⟩

theorem axis (i : ι) : E.StrictWidth I c (E.axisLine A c i) (.diagId {i}) := by
  rw [← QMat.sq_unitRow, axisLine, ← E.row_unitRow I]
  exact theta_row (.unitRow i)

theorem pull (h : E.StrictWidth I c L W) {B : QMat ι κ} (hb : B.Integral I.isSome c d) :
    E.StrictWidth I d (L.pull (E.lin I c d B)) (W.pull B) where
  integral := h.integral.pull hb
  rigidified := by rw [← Line.pull_comp, (E.lin_additive ..).zero_comp, h.rigidified]
  double := by
    have hu := E.pic_width_lin I (doubled_four h.integral) hb
    rw [width_nsmul_pull, ← h.double, Line.pic_pull, ← comp_pic, Hom.comp_nsmul,
      Category.comp_id] at hu
    rwa [← Line.pull_comp, (E.lin_additive ..).nsmul_comp, Category.id_comp, Line.pic_pull]

end StrictWidth

theorem strictWidth [CubeLaw] (E : Curve) [E.Smooth A] (I : OptI A)
    (h : W.Standard I.isSome c) :
    E.StrictWidth I c (E.width I c W) W :=
  ⟨h.integral, E.pull_zero_width .., (Line.ready_sub.mp (E.ready_width_nsmul I h 2)).2⟩

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end


/- Adapted from EC/Width/StrictN.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

variable [CubeLaw] {E : Curve} {A : Type} [CommRing A] [E.Smooth A] {I : OptI A}
  {ι : Type} {c : ι → Color}
  {L : Line (E.powX A c)} {W : HMat ι}

theorem StrictWidth.pull_nsmul (h : E.StrictWidth I c L W) (n : ℕ) :
    E.StrictWidth I c (L.pull (n • 𝟙 _)) ((n ^ 2) • W) where
  integral := h.integral.nsmul _
  rigidified := by rw [← Line.pull_comp]; simpa using h.rigidified
  double := by
    have hd := (Line.ready_sub.mp
      (E.ready_width_nsmul I (doubled_four h.integral).standard n)).2
    rw [smul_comm, Line.pic_pull, ← h.double, Line.pic_pull, ← comp_pic, Hom.comp_nsmul,
      Category.comp_id] at hd
    rwa [← Line.pull_comp, Hom.comp_nsmul, Category.comp_id, Line.pic_pull, smul_comm n]

theorem StrictWidth.ready_nsmul (h : E.StrictWidth I c L W) {n : ℕ} (hn : 2 ∣ n) :
    (E.width I c ((n ^ 2) • W) - L.pull (n • 𝟙 _)).Ready 0 := by
  obtain ⟨m, rfl⟩ := hn
  have r := (h.pull_nsmul m).ready
  rw [← Line.pull_comp, Hom.comp_nsmul, Category.comp_id, smul_comm m,
      ← mul_smul (2:ℕ), ← mul_smul (4:ℕ)] at r
  rw [mul_pow]
  exact r

theorem StrictWidth.ready_of_eq {M : Line (E.powX A c)}
    (h : E.StrictWidth I c L W) (k : E.StrictWidth I c M W) {n : ℕ} (hn : 2 ∣ n) :
    ((M-L).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.pull_sub]
  exact (h.ready_nsmul hn).trans (k.ready_nsmul hn).symm

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end
