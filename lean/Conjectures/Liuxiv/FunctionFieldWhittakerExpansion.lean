import Conjectures.Liuxiv.FunctionFieldRectangularExchange
import Conjectures.Liuxiv.FunctionFieldRectangularPeriod
import Conjectures.Liuxiv.GeneralLinearWhittakerCosets

noncomputable section
namespace Liuxiv.FunctionFieldWhittakerExpansion
open Matrix MeasureTheory FunctionFieldColumnTransform FunctionFieldVectorFourier
open FunctionFieldAdeleDuality (principalTrivial)
open FunctionFieldRectangularAverage
open GeneralLinearLastColumn GeneralLinearWhittakerCosets
open UnitriangularWhittakerCharacter UnitriangularAdeleQuotient
open UnipotentPeriodAverage

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (J : Means k F)
    (hJ : ∀ d, Normalized (FunctionFieldVectorFourier.points h d) (J d))
    (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (hn : χ ≠ 0) (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)
    (n : ℕ)

def Cusp (f : G k F n → ℂ) : Prop :=
  mirabolic h n f ∧ IsLocallyConstant f ∧ FunctionFieldRectangularPeriod.cuspidal h n f

def HasLevel (f : G k F n → ℂ) : Prop :=
  ∃ K : Subgroup (G k F n), IsOpen (K : Set (G k F n)) ∧ ∀ g, ∀ a ∈ K, f (g*a) = f g

abbrev U (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) :=
  upper n (FunctionFieldAdeleRing k F)

def integrand (f : G k F n → ℂ) (t : G k F n) (u : U k F n) : ℂ :=
  (χ (simple u))⁻¹ * f (u.val * t)

def W (f : G k F n → ℂ) (t : G k F n) :=
  byColumns J n (integrand χ n f t)

def term (f : G k F (n+1) → ℂ) (t : G k F (n+1)) (q : Classes n F) :=
  W J χ (n+1) f (grow (embed h n (rep q)) * t)

variable (f : G k F (n+1) → ℂ) (hf : Cusp h (n+1) f)

open GeneralLinearRectangularRadical FunctionFieldRectangularExchange

private theorem shifted (t : G k F (n+1)) (hf : Cusp h (n+1) f) :
    Cusp h (n+1) (fun g => f (g*t)) :=
  ⟨shift h _ _ hf.1 t, hf.2.1.comp_continuous (continuous_id.mul continuous_const),
    FunctionFieldRectangularPeriod.translate h _ _ hf.2.2 t⟩

private def inner (r : ℕ) (a : G k F n) (g : G k F n) (x : Vec k F n) :=
  (χ (tip x))⁻¹ * step J r n (fun z => f (z * (insertCol x * grow a))) g

include hJ hf in
private theorem inner_eq (r : ℕ) (hr : r < n) (a g : G k F n) (hg : inside r g)
    (x : Vec k F n) :
    inner J χ n f r a g x = J n (fun y => weighted n f χ (grow (g*a)) (x * head r y)) := by
  let t := insertCol x * grow a
  have hs := strip_smooth h r n _ (fixed_translate h r _ f (of_mirabolic h r _ f hf.1) t)
    (hf.2.1.comp_continuous (continuous_id.mul continuous_const)) hr.le g
  unfold inner step
  have hsc : Smooth (points h n) (fun y => (χ (tip x))⁻¹ * strip r n (fun z => f (z*t)) g y) :=
    ⟨(IsLocallyConstant.const _).mul hs.1, fun b hb z => congrArg (_ * ·) (hs.2 b hb z)⟩
  rw [← mul_mean h n _ _ hs (hJ n), ← (hJ n).shift _ hsc ((act g x * x⁻¹)⁻¹)]
  apply congrArg (J n)
  funext y
  simp only [weighted, slice, strip, head_tip_mul r x y hr, t, map_mul grow, ← mul_assoc]
  rw [reorder r g hg]
  simp only [mul_assoc]

include hJ hp hc hf in
private theorem lower_rect (r : ℕ) (hr : 0 < r) (hrn : r < n) (a : G k F n) :
    rect J r n (fun g => lower n f (J n) χ (g*a)) = 0 := by
  let u := inner J χ n f r a
  have ht (x : Vec k F n) := fixed_translate h r _ f (of_mirabolic h r _ f hf.1)
    (insertCol x * grow a)
  have hl (x : Vec k F n) : IsLocallyConstant (fun z => f (z * (insertCol x * grow a))) :=
    hf.2.1.comp_continuous (continuous_id.mul continuous_const)
  have hv : vertical h r n n u := by
    intro x b hb g
    exact congrArg ((χ (tip x))⁻¹ * ·) (step_fixed h J r n _ (ht x) b hb g)
  have hh : horizontal h r n n u := by
    intro g hg b hb x
    unfold u
    rw [inner_eq h J hJ χ n f hf r hrn a g hg,
      inner_eq h J hJ χ n f hf r hrn a g hg]
    apply congrArg (J n)
    funext y
    rw [mul_assoc]
    exact (weighted_smooth h n f hf.1 hf.2.1 χ hp hc _).2 b hb _
  have hu : Joint n n u := by
    let v := fun (p : G k F n × Vec k F n) =>
      strip r n (fun z => f (z * (insertCol p.2 * grow a))) p.1
    have hv' : IsLocallyConstant v := by
      apply family_lc h n
      · exact hf.2.1.comp_continuous
          (((insert_continuous.comp ((head_continuous r).comp continuous_snd)).mul
            (grow_continuous.comp continuous_fst.fst)).mul
            ((insert_continuous.comp continuous_fst.snd).mul continuous_const))
      · intro p
        exact (strip_smooth h r n _ (ht p.2) (hl p.2) hrn.le p.1).2
    have htip : Continuous (tip (n := n) (R := FunctionFieldAdeleRing k F)) := by
      unfold tip
      apply continuous_finsetSum
      intro i _
      split_ifs
      · exact continuous_apply i
      · exact continuous_const
    exact (hc.comp_continuous (htip.comp continuous_snd)).inv.mul (hv'.comp (J n))
  have hz (x : Vec k F n) : rect J r n (fun g => u g x) = 0 := by
    have hcusp := (FunctionFieldRectangularPeriod.criterion h J hJ _ f hf.1 hf.2.1).mp hf.2.2
    have he := hcusp r hr (by omega) (insertCol x * grow a)
    rw [rect_succ J r n hrn.le] at he
    unfold u inner
    rw [rect_scalar h J hJ r n _ (step_fixed h J r n _ (ht x))
      (step_lc h J r n _ (ht x) (hl x) hrn.le), he, mul_zero]
  refine Eq.trans ?_ (exchange_zero h J hJ r n n u hu hv hh hz)
  apply rect_congr
  intro g hg
  unfold lower u
  rw [← average_over_head h J hJ r n _ (weighted_smooth h n f hf.1 hf.2.1 χ hp hc _)]
  exact congrArg (J n) (funext fun x => (inner_eq h J hJ χ n f hf r hrn a g hg x).symm)

include hJ hp hc hf in
theorem lower_cusp (t : G k F (n+1)) :
    Cusp h n (lower n (fun g => f (g*t)) (J n) χ) := by
  have ht := shifted h n f t hf
  have hm := lower_mirabolic h n _ ht.1 ht.2.1 (J n) (hJ n) χ hp hc
  have hl := lower_lc h n _ ht.1 ht.2.1 (J n) χ
  exact ⟨hm, hl, (FunctionFieldRectangularPeriod.criterion h J hJ n _ hm hl).mpr
    (lower_rect h J hJ χ hp hc n _ ht)⟩

theorem lower_level (hl : HasLevel (n+1) f) (t : G k F (n+1)) :
    HasLevel n (lower n (fun g => f (g*t)) (J n) χ) := by
  have _tower := (inferInstance : Algebra (RatFunc k) F)
  obtain ⟨K, ho, hk⟩ := hl
  let j := (MulAut.conj t⁻¹).toMonoidHom.comp (grow (n := n) (R := FunctionFieldAdeleRing k F))
  have hj : Continuous j := (continuous_const.mul grow_continuous).mul continuous_const
  refine ⟨K.comap j, ho.preimage hj, ?_⟩
  intro g a ha
  rw [lower_shift, lower_shift, map_mul]
  apply congrArg (J n)
  funext x
  have he := hk (insertCol x * (grow g * t)) (j a) ha
  simp only [j, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    mul_assoc, mul_inv_cancel_left] at he
  simp only [weighted, slice, mul_assoc, he]

include hJ hp hc hf in
theorem recursion (t : G k F (n+1)) (a : G k F n) :
    W J χ (n+1) f (grow a * t) =
      W J χ n (lower n (fun g => f (g*t)) (J n) χ) a := by
  rw [W, byColumns_join, W]
  apply congrArg (byColumns J n)
  funext u
  rw [integrand, lower_shift, ← mul_mean h n _ _
    (weighted_smooth h n f hf.1 hf.2.1 χ hp hc _) (hJ n)]
  apply congrArg (J n)
  funext x
  simp only [integrand, simple_join, GeneralLinearLastColumn.join_factor, AddChar.map_add_eq_mul,
    weighted, slice, map_mul grow, mul_assoc, mul_inv]

omit [Algebra (RatFunc k) F] in
private theorem simple_one (m : ℕ) : simple (1 : U k F m) = 0 :=
  congrArg Multiplicative.toAdd (map_one (simpleHom (n := m) (R := FunctionFieldAdeleRing k F)))

omit [Algebra (RatFunc k) F] in
private theorem upper_tip (u : U k F (n+1)) (x : Vec k F (n+1)) : tip (act u.val x) = tip x := by
  rw [tip_succ, tip_succ, act_apply]
  have he := lastRow_upper u
  change u.val.val (Fin.last n) = (1 : Matrix _ _ _) (Fin.last n) at he
  rw [he]
  simp [Matrix.one_apply]

include hp in
private theorem rat_char (γ : U k F (n+1)) (hγ : γ ∈ rationalPoints (n+1) h) :
    χ (simple γ) = 1 := by
  obtain ⟨a, ha⟩ := (UnitriangularAdeleQuotient.rational_iff _ h γ).mp hγ
  have he : diagonalEmbedding h (simple a) = simple γ := by
    unfold simple
    simp only [map_sum, apply_ite (diagonalEmbedding h), ha, map_zero]
  rw [← he, hp]

include hf in
private theorem rat_left (γ : U k F (n+1)) (hγ : γ ∈ rationalPoints (n+1) h) (t : G k F (n+1)) :
    f (γ.val * t) = f t := by
  obtain ⟨a, ha⟩ := (UnitriangularAdeleQuotient.rational_iff _ h γ).mp hγ
  have he : embed h (n+1) a.val = γ.val := Units.ext (Matrix.ext ha)
  rw [← he]
  exact hf.1 _ (by rw [he]; exact upper_tip n γ) t

private def whChar (χ : AddChar (FunctionFieldAdeleRing k F) ℂ) (m : ℕ) : U k F m →* ℂ :=
  χ.toMonoidHom.comp simpleHom

include hp hc hf in
private theorem whSmooth (t : G k F (n+1)) :
    Smooth (rationalPoints (n+1) h) (integrand χ (n+1) f t) :=
  integrand_smooth _ (upper _ _).subtype (whChar χ _) f continuous_subtype_val
    (hc.comp_continuous simple_continuous) hf.2.1 (rat_char h χ hp n) (rat_left h n f hf) t

include hJ hp hc hf in
theorem equivariance (u : U k F (n+1)) (t : G k F (n+1)) :
    W J χ (n+1) f (u.val*t) = χ (simple u) * W J χ (n+1) f t := by
  let := borel (U k F (n+1) ⧸ rationalPoints (n+1) h)
  have : BorelSpace (U k F (n+1) ⧸ rationalPoints (n+1) h) := ⟨rfl⟩
  have := rational_compact (n+1) h
  obtain ⟨μ, ⟨hm, _, hi⟩, _⟩ := UnitriangularAdeleQuotient.probability (n+1) h
  rw [W, W, ← integral_by_columns _ h J hJ μ _ (whSmooth h χ hp hc n f hf _),
    ← integral_by_columns _ h J hJ μ _ (whSmooth h χ hp hc n f hf _)]
  exact period_equivariant _ (upper _ _).subtype (whChar χ _) f μ continuous_subtype_val
    (hc.comp_continuous simple_continuous) hf.2.1 (rat_char h χ hp n) (rat_left h n f hf) u t

include hJ hp hc hf in
theorem representative (t : G k F (n+1)) (a : GL (Fin n) F) :
    term h J χ n f t (cls a) = W J χ (n+1) f (grow (embed h n a) * t) := by
  apply cls_representation (fun a => W J χ (n+1) f (grow (embed h n a) * t))
  intro u b
  let v : U k F (n+1) := ⟨embed h (n+1) (grow u.val), by
    rw [embed_grow]
    exact (grow_upper_iff _).mpr (by
      change GeneralLinearGroup.map (diagonalEmbedding h) u.val ∈ upper _ _
      constructor
      · intro i j hij
        rw [GeneralLinearGroup.map_apply, u.property.1 hij, map_zero]
      · intro i
        rw [GeneralLinearGroup.map_apply, u.property.2, map_one])⟩
  have hv : v ∈ rationalPoints (n+1) h :=
    (UnitriangularAdeleQuotient.rational_iff _ h v).mpr
      ⟨⟨grow u.val, (grow_upper_iff _).mpr u.property⟩, fun _ _ => rfl⟩
  rw [map_mul, map_mul, mul_assoc, ← embed_grow]
  exact (equivariance h J hJ χ hp hc n f hf v _).trans (by rw [rat_char h χ hp n v hv, one_mul])

include hJ in
private theorem rank_one (t : G k F 1) (f : G k F 1 → ℂ) : W J χ 1 f t = f t := by
  rw [W, byColumns_join, byColumns_zero]
  have he : (fun v : Vec k F 0 => integrand χ 1 f t
      (UnitriangularColumnExtension.join 1 (fun i => (v i).toAdd))) = fun _ => f t := by
    funext v
    have hv : v = 1 := Subsingleton.elim _ _
    rw [integrand, simple_join, simple_one, tip_zero, zero_add, AddChar.map_zero_eq_one,
      inv_one, one_mul, GeneralLinearLastColumn.join_factor, hv, map_one]
    simp
  rw [he, (hJ 0).const]

include hJ hn hp hc hf in
theorem detects (t : G k F (n+1)) (ht : f t ≠ 0) :
    ∃ a : GL (Fin n) F, W J χ (n+1) f (grow (embed h n a) * t) ≠ 0 := by
  induction n with
  | zero => exact ⟨1, by rw [map_one, map_one, one_mul, rank_one h J hJ χ]; exact ht⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := lower_nonzero h (m+1) f hf.1 hf.2.1 (J _) (hJ _) χ hn hp hc
      (Nat.succ_pos _) t ht (FunctionFieldRectangularPeriod.column h J hJ _ (Nat.succ_pos _)
        f hf.1 hf.2.1 hf.2.2 t)
    obtain ⟨b, hb⟩ := ih _ (lower_cusp h J hJ χ hp hc _ f hf t) _ ha
    refine ⟨grow b * a, ?_⟩
    rw [recursion h J hJ χ hp hc _ f hf, map_mul, embed_grow]
    exact hb

include hJ hp hc hf in
private theorem column_equiv (t : G k F (n+1)) (x : Vec k F n) :
    W J χ (n+1) f (insertCol x * t) = χ (tip x) * W J χ (n+1) f t := by
  rw [insert_apply, equivariance h J hJ χ hp hc n f hf, simple_join, simple_one, zero_add]

omit [Algebra (RatFunc k) F] in
private theorem level_action (K : Subgroup (G k F (n+1)))
    (hk : ∀ g, ∀ a ∈ K, f (g*a) = f g) (t : G k F (n+1)) (a : G k F n)
    (x : Vec k F n) (hx : t⁻¹ * insertCol x * t ∈ K) :
    W J χ (n+1) f (grow a * (insertCol x * t)) = W J χ (n+1) f (grow a * t) := by
  apply congrArg (byColumns J (n+1))
  funext u
  have he := hk (u.val * (grow a * t)) _ hx
  simp only [mul_assoc, mul_inv_cancel_left] at he
  rw [integrand, integrand, he]

include hJ hp hc hf in
private theorem row_condition (K : Subgroup (G k F (n+1)))
    (hk : ∀ g, ∀ a ∈ K, f (g*a) = f g) (t : G k F (n+1)) (a : GL (Fin n) F)
    (ha : W J χ (n+1) f (grow (embed h n a) * t) ≠ 0)
    (x : Vec k F n) (hx : t⁻¹ * insertCol x * t ∈ K) :
    χ (tip (act (embed h n a) x)) = 1 := by
  have he := level_action J χ n f K hk t (embed h n a) x hx
  rw [← mul_assoc, GeneralLinearLastColumn.commute, mul_assoc,
    column_equiv h J hJ χ hp hc n f hf] at he
  exact mul_right_cancel₀ ha (he.trans (one_mul _).symm)

private theorem row_dot (a : GL (Fin (n+1)) F) (x : Vec k F (n+1)) :
    tip (act (embed h (n+1) a) x) = dot h (n+1) (lastRow a) x := by
  rw [tip_succ, act_apply]
  rfl

-- The image of an open level on the compact vector quotient is open.
-- Every surviving row character factors through its finite quotient.
include hn hp in
private theorem finite_rows (L : Subgroup (Vec k F n)) (ho : IsOpen (L : Set (Vec k F n))) :
    {b : Fin n → F | ∀ x ∈ L, χ (dot h n b x) = 1}.Finite := by
  classical
  let C := Fin n → FunctionFieldAdeleDuality.Classes h
  let p := coordinates h n
  let S := {b : Fin n → F | ∀ x ∈ L, χ (dot h n b x) = 1}
  let v := FunctionFieldAdeleDuality.vectorFrequency h χ hp (ι := Fin n)
  let N : AddSubgroup C := ⨅ b : S, (v b.val).toAddMonoidHom.ker
  have hN : IsOpen (N : Set C) := by
    apply p.quotient.isOpen_preimage.mp
    let q : Vec k F n →* Multiplicative C := MonoidHom.mk' (fun x => Multiplicative.ofAdd (p.proj x))
      (fun x y => congrArg Multiplicative.ofAdd (p.mul x y))
    apply (N.toSubgroup.comap q).isOpen_of_mem_nhds (g := 1)
    refine Filter.mem_of_superset (ho.mem_nhds L.one_mem) ?_
    intro x hx
    change p.proj x ∈ N
    apply AddSubgroup.mem_iInf.mpr
    intro b
    change v b.val (p.proj x) = 1
    exact (frequency_value h n χ b.val hp x).trans (b.property x hx)
  have : CompactSpace C := FunctionFieldVectorFourier.compact h n
  have : Finite (C ⧸ N) := N.quotient_finite_of_isOpen hN
  let _ := Fintype.ofFinite (C ⧸ N)
  let q := QuotientAddGroup.mk' N
  let _ : Fintype (AddChar (C ⧸ N) ℂ) := AddChar.instFintype (C ⧸ N) ℂ
  let T := Set.range fun ψ : AddChar (C ⧸ N) ℂ => ψ.compAddMonoidHom q
  have hT : T.Finite := Set.finite_range _
  refine (hT.preimage (FunctionFieldAdeleDuality.vectorFrequency_injective h χ hn hp).injOn).subset ?_
  intro b hb
  have hle : N ≤ (v b).toAddMonoidHom.ker := iInf_le _ (⟨b,hb⟩ : S)
  exact ⟨AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift _ _ hle), rfl⟩

private theorem finite_product_sum {X Y : Type*} (v : X × Y → ℂ) (g : X → ℂ)
    (hf : {x | ∃ y, v (x,y) ≠ 0}.Finite)
    (hr : ∀ x, (Function.support (fun y => v (x,y))).Finite ∧ g x = ∑ᶠ y, v (x,y)) :
    (Function.support v).Finite ∧ (∑ᶠ x, g x) = ∑ᶠ p, v p := by
  classical
  let A := hf.toFinset
  let B := A.biUnion fun x => (hr x).1.toFinset
  have hA {x y} (h : v (x,y) ≠ 0) : x ∈ A := hf.mem_toFinset.mpr ⟨y,h⟩
  have hB {x y} (h : v (x,y) ≠ 0) : y ∈ B :=
    Finset.mem_biUnion.mpr ⟨x,hA h,(hr x).1.mem_toFinset.mpr h⟩
  have hs : Function.support v ⊆ (↑(A ×ˢ B) : Set (X × Y)) := by
    rintro ⟨x,y⟩ h
    exact Finset.mem_product.mpr ⟨hA h,hB h⟩
  have hg : Function.support g ⊆ (A : Set X) := by
    intro x hx
    by_contra h
    exact hx ((hr x).2.trans (finsum_eq_zero_of_forall_eq_zero fun y =>
      by_contra fun hn => h (hA hn)))
  refine ⟨(A ×ˢ B).finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hg, finsum_eq_sum_of_support_subset _ hs, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ => (hr x).2.trans
    (finsum_eq_sum_of_support_subset _ fun _ hy => hB hy)

include hJ hn hp hc in
private theorem row_expansion (m : ℕ) (f : G k F (m+1+1) → ℂ) (hf : Cusp h (m+1+1) f)
    (t : G k F (m+1+1)) :
    f t = ∑ᶠ b : Rows m F, lower (m+1) (fun g => f (g*t)) (J (m+1)) χ
      (embed h (m+1) (pick b)) := by
  let v := slice (m+1) f t
  let g := fun b => J (m+1) (twist h (m+1) v χ b)
  have h0 : g 0 = 0 := by
    unfold g v
    rw [twist_zero]
    exact FunctionFieldRectangularPeriod.column h J hJ _ (Nat.succ_pos _) f hf.1 hf.2.1 hf.2.2 t
  have hinv : f t = ∑ᶠ b, g b := by
    have he := finsum_expansion h (m+1) v _ (slice_smooth h _ f hf.1 hf.2.1 t) (hJ _)
      χ hn hp hc 1
    have hz (b : Fin (m+1) → F) : dot h (m+1) b 1 = 0 := by simp [dot]
    simp only [hz, AddChar.map_zero_eq_one, mul_one] at he
    exact (show v 1 = f t by simp [v,slice]).symm.trans he
  have he : (∑ᶠ b : Rows m F, g b.val) = ∑ᶠ b, g b := by
    rw [finsum_subtype_eq_finsum_cond (f := g) (fun b => b ≠ 0)]
    apply finsum_congr
    intro b
    by_cases h : b = 0
    · subst b; simp [h0]
    · simp [h]
  rw [hinv, ← he]
  apply finsum_congr
  intro b
  rw [lower_shift, transport h _ f hf.1 hf.2.1 _ (hJ _) χ hp hc t (pick b) b.val
    (fun x => by rw [row_dot, lastRow_pick])]

include hJ hn hp hc in
private theorem surviving (m : ℕ) (f : G k F (m+1+1) → ℂ) (hf : Cusp h (m+1+1) f)
    (hl : HasLevel (m+1+1) f) (t : G k F (m+1+1)) :
    {b : Rows m F | ∃ q : Classes m F,
      term h J χ (m+1) f t (parametrization m F (b,q)) ≠ 0}.Finite := by
  obtain ⟨K,ho,hk⟩ := hl
  let j : Vec k F (m+1) →* G k F (m+1+1) := (MulAut.conj t⁻¹).toMonoidHom.comp insertCol
  have hj : Continuous j := (continuous_const.mul insert_continuous).mul continuous_const
  have hs := finite_rows h χ hn hp (m+1) (K.comap j) (ho.preimage hj)
  refine (hs.preimage (f := (Subtype.val : Rows m F → _)) Subtype.val_injective.injOn).subset ?_
  rintro b ⟨q,hq⟩ x hx
  rw [parametrization_apply, representative h J hJ χ hp hc _ f hf] at hq
  have hx' : t⁻¹ * insertCol x * t ∈ K := by
    change t⁻¹ * insertCol x * (t⁻¹)⁻¹ ∈ K at hx
    rwa [inv_inv] at hx
  have he := row_condition h J hJ χ hp hc _ f hf K hk t _ hq x hx'
  rw [row_dot, lastRow_grow_mul, lastRow_pick] at he
  exact he

include hJ hn hp hc hf in
theorem finite_expansion (hl : HasLevel (n+1) f) (t : G k F (n+1)) :
    (Function.support (term h J χ n f t)).Finite ∧
      f t = ∑ᶠ q : Classes n F, term h J χ n f t q := by
  induction n with
  | zero =>
    let q := cls (1 : GL (Fin 0) F)
    have hs : (Function.support (term h J χ 0 f t)).Finite :=
      (Set.finite_singleton q).subset fun a _ => cls_empty a q
    refine ⟨hs, ?_⟩
    rw [finsum_eq_single _ q (fun a ha => (ha (cls_empty a q)).elim)]
    unfold q
    rw [representative h J hJ χ hp hc 0 f hf, map_one, map_one, one_mul, rank_one h J hJ χ]
  | succ m ih =>
    let L := lower (m+1) (fun g => f (g*t)) (J (m+1)) χ
    let T := term h J χ (m+1) f t
    let e := parametrization m F
    let g := fun b : Rows m F => L (embed h (m+1) (pick b))
    have hr (b : Rows m F) : (Function.support (fun q => T (e (b,q)))).Finite ∧
        g b = ∑ᶠ q, T (e (b,q)) := by
      have he : (fun q => T (e (b,q))) = term h J χ m L (embed h (m+1) (pick b)) := by
        funext q
        unfold e T
        rw [parametrization_apply, representative h J hJ χ hp hc _ f hf,
          recursion h J hJ χ hp hc _ f hf, map_mul, embed_grow]
        rfl
      rw [he]
      exact ih L (lower_cusp h J hJ χ hp hc _ f hf t) (lower_level J χ _ f hl t) _
    obtain ⟨hs,he⟩ := finite_product_sum (T ∘ e) g (surviving h J hJ χ hn hp hc m f hf hl t) hr
    refine ⟨(hs.image e).subset ?_, ?_⟩
    · intro q hq
      exact ⟨e.symm q, show T (e (e.symm q)) ≠ 0 by rw [e.apply_symm_apply]; exact hq,
        e.apply_symm_apply q⟩
    · exact (row_expansion h J hJ χ hn hp hc m f hf t).trans
        (he.trans (finsum_comp_equiv e (f := T)))

variable [MeasurableSpace (upper (n+1) (FunctionFieldAdeleRing k F) ⧸ rationalPoints (n+1) h)]
    [BorelSpace (upper (n+1) (FunctionFieldAdeleRing k F) ⧸ rationalPoints (n+1) h)]
    (μ : Measure (upper (n+1) (FunctionFieldAdeleRing k F) ⧸ rationalPoints (n+1) h))
    [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (upper (n+1) (FunctionFieldAdeleRing k F)) (upper (n+1) (FunctionFieldAdeleRing k F) ⧸ rationalPoints (n+1) h) μ]

def period (t : G k F (n+1)) :=
  UnipotentPeriodAverage.average (rationalPoints (n+1) h) μ (integrand χ (n+1) f t)

include hJ hp hc hf in
theorem period_eq (t : G k F (n+1)) :
    Liuxiv.FunctionFieldWhittakerExpansion.period h χ n f μ t = W J χ (n+1) f t :=
  integral_by_columns (n+1) h J hJ μ _ (whSmooth h χ hp hc n f hf t)

include hn hp hc hf in
theorem nonvanishing (ht : f ≠ 0) : ∃ t, Liuxiv.FunctionFieldWhittakerExpansion.period h χ n f μ t ≠ 0 := by
  obtain ⟨J,hJ⟩ := column_averages h
  obtain ⟨t,ht⟩ : ∃ t, f t ≠ 0 := by_contra fun hh => ht (funext fun t =>
    by_contra fun hn => hh ⟨t,hn⟩)
  obtain ⟨a,ha⟩ := detects h J hJ χ hn hp hc n f hf t ht
  exact ⟨_, by rw [period_eq h J hJ χ hp hc n f hf μ]; exact ha⟩

include hn hp hc hf in
theorem expansion (hl : HasLevel (n+1) f) (t : G k F (n+1)) :
    let c := fun q : Classes n F => Liuxiv.FunctionFieldWhittakerExpansion.period h χ n f μ (grow (embed h n (rep q)) * t)
    (Function.support c).Finite ∧ f t = ∑ᶠ q, c q := by
  obtain ⟨J,hJ⟩ := column_averages h
  dsimp only
  simp_rw [period_eq h J hJ χ hp hc n f hf μ]
  exact finite_expansion h J hJ χ hn hp hc n f hf hl t

end Liuxiv.FunctionFieldWhittakerExpansion
end

