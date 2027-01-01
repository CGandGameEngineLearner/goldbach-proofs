import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Local
import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.Algebra.Field

namespace LB4
noncomputable section
open IsLocalRing

variable {F : Type} [Field F]

abbrev K (T : ValuationSubring (AlgebraicClosure F)) := T.valuation.Completion

def inc (T : ValuationSubring (AlgebraicClosure F)) : AlgebraicClosure F →+* K T :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv T.valuation).symm.toRingHom

def incl (T : ValuationSubring (AlgebraicClosure F)) : F →+* K T :=
  (inc T).comp (algebraMap F (AlgebraicClosure F))

def base (T : ValuationSubring (AlgebraicClosure F)) := (incl T).fieldRange.topologicalClosure

def Uniform (T : ValuationSubring (AlgebraicClosure F)) (t : K T) : Prop :=
  t ∈ base T ∧ t ≠ 0 ∧ ∀ y ∈ base T, Valued.v y < 1 ↔
    ∃ b ∈ base T, Valued.v b ≤ 1 ∧ y = t * b

theorem val_representative {R V Γ : Type} [Field R] [Field V]
    [LinearOrderedCommGroupWithZero Γ] [Valued V Γ]
    (f : R →+* V) (y : V) (hy : y ∈ closure (Set.range f)) :
    ∃ x : R, Valued.v (f x) = Valued.v y := by
  by_cases h : y = 0
  · exact ⟨0,by rw [h,map_zero]⟩
  have hn : Valued.v.restrict y ≠ 0 := (map_ne_zero _).mpr h
  obtain ⟨z,hz,⟨x,rfl⟩⟩ := (mem_closure_iff.mp hy) {z | Valued.v.restrict z = Valued.v.restrict y} (Valued.isOpen_sphere V hn) (by exact rfl)
  exact ⟨x,(Valued.v.restrict_inj).mp hz⟩

theorem val_inc (T : ValuationSubring (AlgebraicClosure F)) (x : AlgebraicClosure F) :
    Valued.v (inc T x) = T.valuation x :=
  Valued.valuedCompletion_apply (WithVal.toVal T.valuation x)

variable {v : Place F} {T : ValuationSubring (AlgebraicClosure F)}

theorem le_incl (h : Above v T) (x : F) : Valued.v (incl T x) ≤ 1 ↔ x ∈ v.val := by
  change Valued.v (inc T _) ≤ 1 ↔ _
  rw [val_inc,T.valuation_le_one_iff,← ValuationSubring.mem_comap,h]

theorem lt_incl (h : Above v T) (x : F) :
    Valued.v (incl T x) < 1 ↔ v.val.valuation x < 1 := by
  change Valued.v (inc T (algebraMap F (AlgebraicClosure F) x)) < 1 ↔ _
  rw [val_inc,← ValuationSubring.mem_nonunits_iff,← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective,
    ← map_inv₀,← ValuationSubring.mem_comap,h]

theorem exists_uniform (h : Above v T) : ∃ t, Uniform T t := by
  let : IsDiscreteValuationRing v.val := v.property
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have hmem (b : F) : incl T b ∈ base T := subset_closure (Set.mem_range_self b)
  let t := incl T a.val
  have ht : t ≠ 0 := (map_ne_zero (incl T)).mpr (fun e => ha.ne_zero (Subtype.ext e))
  have hv : Valued.v t < 1 := (lt_incl h _).mpr ((v.val.valuation_lt_one_iff a).mp ha.not_isUnit)
  refine ⟨t,hmem _,ht,fun y hy => ⟨fun hlt => ?_, ?_⟩⟩
  · obtain ⟨x,hx⟩ := val_representative (incl T) y hy
    have hs := (lt_incl h x).mp (hx.trans_lt hlt)
    let b : v.val := ⟨x,(v.val.valuation_le_one_iff _).mp hs.le⟩
    have hb : b ∈ maximalIdeal v.val := (v.val.valuation_lt_one_iff b).mpr hs
    rw [ha.maximalIdeal_eq, Ideal.mem_span_singleton] at hb
    obtain ⟨c,hc⟩ := hb
    have hy' : Valued.v y = Valued.v t * Valued.v (incl T c.val) := by
      rw [← hx,show x = a.val * c.val from congrArg Subtype.val hc,map_mul,map_mul]
    refine ⟨y / t, (base T).div_mem hy (hmem _),?_,(mul_div_cancel₀ _ ht).symm⟩
    rw [map_div₀,div_le_iff₀ (lt_of_le_of_ne zero_le ((map_ne_zero (Valued.v (R := K T))).mpr ht).symm),one_mul,hy']
    exact mul_le_of_le_one_right zero_le ((le_incl h _).mpr c.property)
  · rintro ⟨b,_,hb,rfl⟩
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hb).trans_lt hv

section Graph
variable {R V : Type} [Field R] [Field V] [TopologicalSpace V] [IsTopologicalDivisionRing V]

def graph (f g : R →+* V) := closure (Set.range fun x => (f x,g x))

omit [IsTopologicalDivisionRing V] in
theorem graph_one (f g : R →+* V) : ((1 : V),1) ∈ graph f g :=
  subset_closure ⟨1,by simp⟩

theorem graph_mul {f g : R →+* V} {x y u v : V} (hx : (x,y) ∈ graph f g)
    (hu : (u,v) ∈ graph f g) : (x*u,y*v) ∈ graph f g := by
  refine map_mem_closure₂ (f := (· * ·)) continuous_mul hx hu ?_
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact ⟨a*b,by simp only [map_mul];rfl⟩

theorem graph_inv {f g : R →+* V} {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (x,y) ∈ graph f g) : (x⁻¹,y⁻¹) ∈ graph f g := by
  have hc : ContinuousAt (fun z : V × V => (z.1⁻¹,z.2⁻¹)) (x,y) :=
    (continuousAt_fst.inv₀ hx).prodMk_nhds (continuousAt_snd.inv₀ hy)
  have e := mem_closure_image hc h
  refine closure_mono ?_ e
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨a⁻¹,by simp only [map_inv₀]⟩
end Graph

variable (L : IntermediateField F (AlgebraicClosure F))
def leftMap (T : ValuationSubring (AlgebraicClosure F)) : L →+* K T :=
  (inc T).comp L.val.toRingHom
def rightMap {T : ValuationSubring (AlgebraicClosure F)} (s : D T) : L →+* K T :=
  (inc T).comp (s.val.toRingHom.comp L.val.toRingHom)

theorem graph_base (s : D T) (z : K T) (hz : z ∈ base T) :
    (z,z) ∈ graph (leftMap L T) (rightMap L s) := by
  change z ∈ closure (Set.range (incl T)) at hz
  refine map_mem_closure (f := fun x => (x,x)) (continuous_id.prodMk continuous_id) hz ?_
  rintro _ ⟨a,rfl⟩
  refine ⟨algebraMap F L a,?_⟩
  change (inc T (algebraMap F (AlgebraicClosure F) a),
    inc T (s.val (algebraMap F (AlgebraicClosure F) a))) = _
  rw [s.val.commutes]
  rfl

end
end LB4


namespace LB4
noncomputable section
variable {F : Type} [Field F] {n : ℕ}

abbrev M (n : ℕ) := Fin n → ℤ
abbrev Y (n : ℕ) := M n →+ ℤ
abbrev Action (F : Type) [Field F] (n : ℕ) := Aut F →* (M n ≃ₗ[ℤ] M n)
abbrev Prolong (F : Type) [Field F] := Place F → ValuationSubring (AlgebraicClosure F)
abbrev X (W : Prolong F) (n : ℕ) := (v : Place F) → M n → (K (W v))ˣ

variable (L : IntermediateField F (AlgebraicClosure F)) (a : Action F n)
    (W : Prolong F)

def Points (T : ValuationSubring (AlgebraicClosure F)) (x : M n → (K T)ˣ) :=
  (∀ m r, x (m + r) = x m * x r) ∧ ∀ (s : D T) (m : M n),
    ((x m).val,(x (a s.val m)).val) ∈ graph (leftMap L T) (rightMap L s)

def Integral (T : ValuationSubring (AlgebraicClosure F)) (x : M n → (K T)ˣ) :=
  ∀ m, Valued.v (x m).val = 1

theorem points_one (T : ValuationSubring (AlgebraicClosure F)) : Points L a T 1 :=
  ⟨fun _ _ => (one_mul _).symm,fun _ _ => graph_one _ _⟩

theorem int_one (T : ValuationSubring (AlgebraicClosure F)) : Integral (n := n) T 1 :=
  fun _ => map_one _

theorem int_mul {T : ValuationSubring (AlgebraicClosure F)} {x y : M n → (K T)ˣ}
    (hx : Integral T x) (hy : Integral T y) : Integral T (x * y) := by
  intro m
  rw [Pi.mul_apply, Units.val_mul,map_mul,hx,hy,one_mul]

theorem int_inv {T : ValuationSubring (AlgebraicClosure F)} {x : M n → (K T)ˣ}
    (hx : Integral T x) : Integral T x⁻¹ := by
  intro m
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val,map_inv₀,hx,inv_one]

def Adeles : Subgroup (X W n) where
  carrier := {x | (∀ v, Points L a (W v) (x v)) ∧ Set.Finite {v | ¬ Integral (W v) (x v)}}
  one_mem' := ⟨fun v => points_one L a (W v),Set.finite_empty.subset fun v h => (h (int_one (W v))).elim⟩
  mul_mem' := by
    rintro x y ⟨xp,xf⟩ ⟨yp,yf⟩
    constructor
    · intro v
      constructor
      · intro m r
        change x v (m+r) * y v (m+r) = x v m * y v m * (x v r * y v r)
        rw [(xp v).1,(yp v).1,mul_mul_mul_comm]
      · exact fun s m => graph_mul ((xp v).2 s m) ((yp v).2 s m)
    · apply (xf.union yf).subset
      intro v h
      by_contra hn
      exact h (int_mul (by_contra fun hv => hn (Or.inl hv)) (by_contra fun hv => hn (Or.inr hv)))
  inv_mem' := by
    rintro x ⟨xp,xf⟩
    constructor
    · intro v
      constructor
      · intro m r
        change (x v (m+r))⁻¹ = (x v m)⁻¹ * (x v r)⁻¹
        rw [(xp v).1,mul_inv]
      · intro s m
        simp only [Pi.inv_apply,Units.val_inv_eq_inv_val]
        exact graph_inv (x v m).ne_zero (x v (a s.val m)).ne_zero ((xp v).2 s m)
    · exact xf.subset fun _ h h' => h (int_inv h')

def Rational (x : X W n) : Prop :=
  ∃ b : M n → Lˣ, (∀ m r, b (m+r) = b m * b r) ∧
    (∀ (g : Aut F) m, g (b m).val.val = (b (a g m)).val.val) ∧
    ∀ v m, (x v m).val = inc (W v) (b m).val.val

def Diagonal : Subgroup (Adeles L a W) where
  carrier := {x | Rational L a W x.val}
  one_mem' := by
    refine ⟨1,fun _ _ => (one_mul _).symm,?_,?_⟩
    · exact fun g _ => map_one g
    · exact fun v _ => (map_one (inc (W v))).symm
  mul_mem' := by
    rintro x y ⟨b,hb,eb,jb⟩ ⟨d,hd,ed,jd⟩
    refine ⟨b*d,?_,?_,?_⟩
    · intro m r
      simp only [Pi.mul_apply,hb,hd]
      rw [mul_mul_mul_comm]
    · intro g m
      simp only [Pi.mul_apply, Units.val_mul, IntermediateField.coe_mul,map_mul,eb,ed]
    · intro v m
      change (x.val v m * y.val v m).val = _
      rw [Units.val_mul,jb,jd, Pi.mul_apply,Units.val_mul,IntermediateField.coe_mul,map_mul]
  inv_mem' := by
    rintro x ⟨b,hb,eb,jb⟩
    refine ⟨b⁻¹,?_,?_,?_⟩
    · intro m r
      simp only [Pi.inv_apply,hb,mul_inv]
    · intro g m
      simp only [Pi.inv_apply,Units.val_inv_eq_inv_val,IntermediateField.coe_inv,map_inv₀,eb]
    · intro v m
      change ((x.val v m)⁻¹).val = _
      rw [Units.val_inv_eq_inv_val,jb,Pi.inv_apply,Units.val_inv_eq_inv_val,
        IntermediateField.coe_inv,map_inv₀]

def Single (v : Place F) (μ : Y n) (t : K (W v)) (x : X W n) :=
  (∀ w, w ≠ v → x w = 1) ∧ ∀ m, (x v m).val = t ^ (μ m)

theorem single_exists (v : Place F) (μ : Y n) (hμ : ∀ (s : D (W v)) m, μ (a s.val m) = μ m)
    (t : K (W v)) (ht : Uniform (W v) t) :
    ∃ x : Adeles L a W, Single W v μ t x.val := by
  classical
  let u : (K (W v))ˣ := Units.mk0 t ht.2.1
  let b : M n → (K (W v))ˣ := fun m => u ^ μ m
  let x : X W n := Function.update 1 v b
  have eq : x v = b := Function.update_self _ _ _
  have out : ∀ w, w ≠ v → x w = 1 := fun w h => Function.update_of_ne h _ _
  have ev (m) : (x v m).val = t ^ μ m := by
    rw [eq]
    exact Units.val_zpow_eq_zpow_val u _
  have hx : x ∈ Adeles L a W := by
    constructor
    · intro w
      by_cases h : w = v
      · subst w
        constructor
        · intro m r
          rw [eq]
          exact (congrArg (u ^ ·) (map_add μ m r)).trans (zpow_add _ _ _)
        · intro s m
          rw [ev,ev,hμ s]
          exact graph_base L s _ ((base (W v)).zpow_mem ht.1 (μ m))
      rw [out w h]
      exact points_one _ _ _
    · apply (Set.finite_singleton v).subset
      intro w hw
      exact by_contra fun h => hw (by rw [out w h]; exact int_one _)
  exact ⟨⟨x,hx⟩,out,ev⟩
end
end LB4
