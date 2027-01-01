import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Points
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.BigOperators.Finprod

namespace LB4
noncomputable section

variable {k : Type} [Field k]

/-- Extension from an arbitrary image, with the exact obstruction given by the
kernel. The divisible group argument is adapted from the verified
LanglandsBridges.ReciprocityRayIdeleObstruction. -/
theorem extend_image [IsAlgClosed k] {A B : Type} [CommGroup A] [CommGroup B]
    (f : A →* B) (g : A →* kˣ) (hg : f.ker ≤ g.ker) :
    ∃ χ : B →* kˣ, ∀ x, χ (f x) = g x := by
  let r1 : RootableBy kˣ ℕ := rootableByOfPowLeftSurj _ _ fun {n} hn x => by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact x.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hz)⟩
  let r2 : RootableBy kˣ ℤ := Group.rootableByIntOfRootableByNat _
  let r3 : DivisibleBy (Additive kˣ) ℤ :=
    { div := fun a n => Additive.ofMul (RootableBy.root a.toMul n)
      div_zero := fun a => congrArg Additive.ofMul (RootableBy.root_zero a.toMul)
      div_cancel := fun a hn => congrArg Additive.ofMul (RootableBy.root_cancel a.toMul hn) }
  have hk : f.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    exact hg (show f x = 1 from congrArg Subtype.val (show f.rangeRestrict x = 1 from hx))
  let h := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hk⟩
  obtain ⟨χ,eq⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f.range.subtype) f.range.subtype_injective (MonoidHom.toAdditive h)
  refine ⟨MonoidHom.toAdditive.symm χ,fun x => ?_⟩
  have e : MonoidHom.toAdditive.symm χ (f x) = h (f.rangeRestrict x) :=
    DFunLike.congr_fun eq (Additive.ofMul (f.rangeRestrict x))
  exact e.trans (f.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv f.rangeRestrict_surjective) ⟨g,hk⟩ x)

variable {F : Type} [Field F] {n : ℕ}
    (L : IntermediateField F (AlgebraicClosure F)) (a : Action F n)
    (W : Prolong F)

def Invariant (T : ValuationSubring (AlgebraicClosure F)) (μ : Y n) :=
  ∀ (s : D T) (m : M n), μ (a s.val m) = μ m

structure Neighborhood (T : ValuationSubring (AlgebraicClosure F)) where
  carrier : Set (K T)
  isOpen : IsOpen carrier
  one : 1 ∈ carrier
  mul : ∀ {x y}, x ∈ carrier → y ∈ carrier → x*y ∈ carrier
  inv : ∀ {x}, x ∈ carrier → x⁻¹ ∈ carrier

theorem Uniform.small {T : ValuationSubring (AlgebraicClosure F)} {t : K T}
    (ht : Uniform T t) : Valued.v t < 1 :=
  (ht.2.2 t ht.1).mpr ⟨1,(base T).one_mem,(map_one _).le,(mul_one t).symm⟩

theorem Uniform.same {T : ValuationSubring (AlgebraicClosure F)} {t u : K T}
    (ht : Uniform T t) (hu : Uniform T u) : Valued.v t = Valued.v u := by
  obtain ⟨b,_,hb,e⟩ := (hu.2.2 t ht.1).mp ht.small
  obtain ⟨d,_,hd,r⟩ := (ht.2.2 u hu.1).mp hu.small
  apply le_antisymm
  · rw [e,map_mul]
    exact mul_le_of_le_one_right zero_le hb
  · rw [r,map_mul]
    exact mul_le_of_le_one_right zero_le hd

variable (U : Set (Place F)) (t : ∀ v, K (W v)) (N : ∀ v, Neighborhood (W v))

def Fits (x : X W n) (d : Place F → Y n) :=
  (Function.support d).Finite ∧
  (∀ v, Invariant a (W v) (d v)) ∧
  (∀ v ∈ U, ∀ m, Valued.v (x v m).val = Valued.v (t v) ^ (d v m)) ∧
  (∀ v ∉ U, d v = 0 ∧ ∀ m, (x v m).val ∈ (N v).carrier)

def pairs (ht : ∀ v, Uniform (W v) (t v)) : Subgroup (Adeles L a W × Multiplicative (Place F → Y n)) where
  carrier := {z | Fits a W U t N z.1.val z.2.toAdd}
  one_mem' := by
    change Fits a W U t N 1 0
    refine ⟨by simp,fun v _ _ => rfl,?_,fun v _ => ⟨rfl,fun _ => (N v).one⟩⟩
    intro v _ m
    change Valued.v (1 : K (W v)) = _ ^ (0 : ℤ)
    rw [map_one,zpow_zero]
  mul_mem' := by
    rintro ⟨x,r⟩ ⟨y,s⟩ ⟨hf,hi,hg,hb⟩ ⟨kf,ki,kg,kb⟩
    change Fits a W U t N (x.val*y.val) (r.toAdd + s.toAdd)
    refine ⟨?_,?_,?_,?_⟩
    · apply (hf.union kf).subset
      intro v hv
      by_contra h
      have hr : r.toAdd v = 0 := by_contra fun e => h (Or.inl e)
      have hs : s.toAdd v = 0 := by_contra fun e => h (Or.inr e)
      exact hv (by rw [Pi.add_apply,hr,hs,zero_add])
    · intro v δ m
      simp only [Pi.add_apply,AddMonoidHom.add_apply,hi v δ m,ki v δ m]
    · intro v hv m
      simp only [Pi.mul_apply,Units.val_mul,map_mul,Pi.add_apply,AddMonoidHom.add_apply]
      rw [hg v hv,kg v hv,zpow_add₀]
      exact (map_ne_zero (Valued.v (R := K (W v)))).mpr (ht v).2.1
    · intro v hv
      obtain ⟨hr,er⟩ := hb v hv
      obtain ⟨hs,es⟩ := kb v hv
      exact ⟨by rw [Pi.add_apply,hr,hs,zero_add],fun m => (N v).mul (er m) (es m)⟩
  inv_mem' := by
    rintro ⟨x,r⟩ ⟨hf,hi,hg,hb⟩
    change Fits a W U t N x.val⁻¹ (-r.toAdd)
    refine ⟨?_,?_,?_,?_⟩
    · exact hf.subset fun v hv h => hv (by rw [Pi.neg_apply,h,neg_zero])
    · intro v δ m
      simp only [Pi.neg_apply,AddMonoidHom.neg_apply,hi v δ m]
    · intro v hv m
      simp only [Pi.inv_apply,Units.val_inv_eq_inv_val,map_inv₀,Pi.neg_apply,
        AddMonoidHom.neg_apply,zpow_neg,hg v hv]
    · intro v hv
      obtain ⟨hr,er⟩ := hb v hv
      refine ⟨by rw [Pi.neg_apply,hr,neg_zero],fun m => ?_⟩
      simp only [Pi.inv_apply,Units.val_inv_eq_inv_val]
      exact (N v).inv (er m)

variable (ht : ∀ v, Uniform (W v) (t v)) (α : Place F → Y n → kˣ)
  (hα : ∀ v μ ν, α v (μ + ν) = α v μ * α v ν)

include hα in
theorem zero_value (v : Place F) : α v 0 = 1 := by
  have h := hα v 0 0
  rw [zero_add] at h
  exact (mul_left_cancel (show α v 0 * α v 0 = α v 0 * 1 by rw [← h,mul_one]))

def Principal : Prop := ∀ x : Adeles L a W, Rational L a W x.val →
    ∀ d : Place F → Y n, Fits a W U t N x.val d → (∏ᶠ v, α v (d v)) = 1

set_option maxHeartbeats 1500000 in
include hα ht in
theorem character_of_principal [IsAlgClosed k] (hP : Principal L a W U t N α) :
    ∃ χ : ((Adeles L a W) ⧸ (Diagonal L a W)) →* kˣ,
      ∀ (x : Adeles L a W) (d : Place F → Y n), Fits a W U t N x.val d →
      χ (QuotientGroup.mk' (Diagonal L a W) x) = ∏ᶠ v, α v (d v) := by
  let R := pairs L a W U t N ht
  let f : R →* ((Adeles L a W) ⧸ (Diagonal L a W)) :=
    (QuotientGroup.mk' (Diagonal L a W)).comp ((MonoidHom.fst _ _).comp R.subtype)
  have hf (x : R) : (Function.mulSupport (fun v => α v (x.val.2.toAdd v))).Finite := by
    apply x.property.1.subset
    intro v h hv
    apply h
    change x.val.2.toAdd v = 0 at hv
    change α v (x.val.2.toAdd v) = 1
    rw [hv,zero_value α hα]
  let g : R →* kˣ :=
    { toFun := fun x => ∏ᶠ v, α v (x.val.2.toAdd v)
      map_one' := finprod_eq_one_of_forall_eq_one (fun v => zero_value α hα v)
      map_mul' := by
        intro x y
        change (∏ᶠ v, α v (x.val.2.toAdd v + y.val.2.toAdd v)) = _
        rw [finprod_congr (fun v => hα v (x.val.2.toAdd v) (y.val.2.toAdd v))]
        exact finprod_mul_distrib (hf x) (hf y) }
  have hk : f.ker ≤ g.ker := by
    intro x hx
    have hr : x.val.1 ∈ Diagonal L a W := (QuotientGroup.eq_one_iff _).mp hx
    exact hP _ hr _ x.property
  obtain ⟨χ,hχ⟩ := extend_image (A := ↥R) (B := (Adeles L a W) ⧸ (Diagonal L a W)) f g hk
  exact ⟨χ,fun x d hd => hχ ⟨(x,Multiplicative.ofAdd d), hd⟩⟩

include ht in
theorem fits_single {v : Place F} (hv : v ∈ U) (μ : Y n) (hi : Invariant a (W v) μ)
    (y : K (W v)) (hy : Uniform (W v) y) (x : X W n) (hx : Single W v μ y x)
    [DecidableEq (Place F)] :
    Fits a W U t N x (fun w => if w = v then μ else 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (Set.finite_singleton v).subset
    intro w hw
    exact by_contra fun h => hw (ite_eq_right h)
  · intro w
    dsimp only
    by_cases e : w = v
    · subst w
      rw [ite_eq_left rfl]
      exact hi
    · rw [ite_eq_right e]
      exact fun _ _ => rfl
  · intro w _ m
    dsimp only
    by_cases e : w = v
    · subst w
      rw [ite_eq_left rfl,hx.2,map_zpow₀,hy.same (ht v)]
    · rw [hx.1 _ e,ite_eq_right e]
      change Valued.v (1 : K (W w)) = _ ^ (0 : ℤ)
      rw [map_one,zpow_zero]
  · intro w hw
    dsimp only
    have e : w ≠ v := fun h => hw (h.symm ▸ hv)
    rw [ite_eq_right e,hx.1 _ e]
    exact ⟨rfl,fun _ => (N w).one⟩

include ht hα in
theorem solve_principal [IsAlgClosed k] (hP : Principal L a W U t N α) :
    ∃ χ : ((Adeles L a W) ⧸ (Diagonal L a W)) →* kˣ,
      (∀ x : Adeles L a W, (∀ v ∈ U, Integral (W v) (x.val v)) →
        (∀ v ∉ U, ∀ m, (x.val v m).val ∈ (N v).carrier) →
        χ (QuotientGroup.mk' (Diagonal L a W) x) = 1) ∧
      ∀ v ∈ U, ∀ μ : Y n, Invariant a (W v) μ →
        ∀ u, Uniform (W v) u → ∀ x : Adeles L a W, Single W v μ u x.val →
        χ (QuotientGroup.mk' (Diagonal L a W) x) = α v μ := by
  classical
  obtain ⟨χ,hχ⟩ := character_of_principal L a W U t N ht α hα hP
  refine ⟨χ,?_,?_⟩
  · intro x hg hb
    have h : Fits a W U t N x.val 0 := by
      refine ⟨by simp,fun v _ _ => rfl,?_,fun v hv => ⟨rfl,hb v hv⟩⟩
      intro v hv m
      rw [hg v hv m]
      exact (zpow_zero _).symm
    rw [hχ _ _ h]
    exact finprod_eq_one_of_forall_eq_one (fun v => zero_value α hα v)
  · intro v hv μ hi u hu x hx
    rw [hχ _ _ (fits_single a W U t N ht hv μ hi u hu _ hx)]
    rw [finprod_eq_single _ v (fun w hw => by rw [ite_eq_right hw,zero_value α hα]),ite_eq_left rfl]

end
end LB4

namespace LB4
noncomputable section
variable {F k : Type} [Field F] [Field k] {p n : ℕ} [Fact p.Prime]
  [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

def Good (a : Action F n) (c : Aut F → Y n → kˣ) (W : Prolong F) :=
  {v : Place F | ∀ γ ∈ (W v).inertiaSubgroup F, a γ.val = 1 ∧ ∀ μ, c γ.val μ = 1}

theorem same_value (a : Action F n) (c : Aut F → Y n → kˣ) (W : Prolong F)
    (hW : ∀ v, Above v (W v))
    (hcc : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ : Y n,
        c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom))
    (v : Place F) (hv : v ∈ Good a c W) (s t : D (W v))
    (hs : Frob v (W v) s) (ht : Frob v (W v) t) (μ : Y n) :
    c s.val μ = c t.val μ := by
  obtain ⟨r,_,_,_,_,deg⟩ := local_claim (ZMod p) F v
  rw [show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at deg
  have eq (u : D (W v)) (hu : Frob v (W v) u) (x : AlgebraicClosure F) (hx : IsConst p x) :
      u.val.symm x = x ^ (p ^ r) := by
    apply u.val.injective
    rw [u.val.apply_symm_apply,map_pow]
    exact (deg u.val ⟨W v,hW v,(lift_iff v _ _).mp hu⟩ x hx).symm
  let b := s * t⁻¹
  have hb : b.val ∈ Weil p F := by
    refine ⟨0,Or.inl ?_⟩
    intro x hx
    change s.val (t.val.symm x) = x ^ (p^0)
    rw [eq t ht _ hx, ← eq s hs x hx,s.val.apply_symm_apply,pow_zero,pow_one]
  have ht' := (frob_at (p := p) v _ (hW v)).2 t ht
  obtain ⟨ha,hc⟩ := hv b (frob_mod_inertia v (W v) s t hs ht)
  have e := hcc _ hb _ ht' μ
  have em : b.val * t.val = s.val := inv_mul_cancel_right _ _
  rw [em,hc μ,ha,one_mul] at e
  exact e

end
end LB4

set_option maxHeartbeats 1500000 in
theorem LB4.reduce_to_principal (core : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (_ι : k ≃+* ℂ),
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let M := Fin n → ℤ
    let Y := M →+ ℤ
    let consts := fun x : E => ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
    let geom := {g : G | ∀ x : E, consts x → g x = x}
    let weil := {g : G | ∃ r : ℕ,
      (∀ x : E, consts x → g x = x ^ (p ^ r)) ∨
      (∀ x : E, consts x → (g⁻¹) x = x ^ (p ^ r))}
    ∀ (L : IntermediateField F E) [FiniteDimensional F L] [IsGalois F L]
      (a : G →* (M ≃ₗ[ℤ] M)) (c : G → Y → kˣ) (B : Subalgebra (Padic l) k)
      (W : P → ValuationSubring E),
    let D := fun v : P => (W v).decompositionSubgroup F
    let U := {v : P | ∀ γ ∈ (W v).inertiaSubgroup F,
      a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let frob := fun (v : P) (γ : D v) =>
      ∀ x : W v, (W v).valuation ((γ⁻¹).val x.val - x.val ^ (q v)) < 1
    let K := fun v : P => (W v).valuation.Completion
    let j := fun (v : P) (y : E) => (↑(WithVal.toVal (W v).valuation y) : K v)
    let base := fun v : P => closure (Set.range fun t : F => j v (algebraMap F E t))
    let uniform := fun (v : P) (t : K v) => t ∈ base v ∧ t ≠ 0 ∧
      (∀ y ∈ base v, Valued.v (R := K v) y < 1 ↔
        ∃ b ∈ base v, Valued.v (R := K v) b ≤ 1 ∧ y = t * b)
    p ≠ l →
    (∀ g : G, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, (W v).comap (algebraMap F E) = v.val) →
    FiniteDimensional (Padic l) B →
    (∀ g ∈ weil, ∀ μ : Y, (c g μ).val ∈ B) →
    (∀ μ : Y, ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g ∈ weil, ∀ μ ν : Y, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ weil, ∀ h ∈ weil, ∀ μ : Y,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    ∃ γ : ∀ v, D v, (∀ v, frob v (γ v)) ∧
    ∃ t : ∀ v, K v, (∀ v, uniform v (t v)) ∧
    ∃ N : ∀ v, LB4.Neighborhood (W v),
      LB4.Principal L a W U t N (fun v => c (γ v).val))) : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let M := Fin n → ℤ
    let Y := M →+ ℤ
    let consts := fun x : E => ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
    let geom := {g : G | ∀ x : E, consts x → g x = x}
    let weil := {g : G | ∃ r : ℕ,
      (∀ x : E, consts x → g x = x ^ (p ^ r)) ∨
      (∀ x : E, consts x → (g⁻¹) x = x ^ (p ^ r))}
    ∀ (L : IntermediateField F E) [FiniteDimensional F L] [IsGalois F L]
      (a : G →* (M ≃ₗ[ℤ] M)) (c : G → Y → kˣ) (B : Subalgebra (Padic l) k)
      (W : P → ValuationSubring E),
    let D := fun v : P => (W v).decompositionSubgroup F
    let U := {v : P | ∀ γ ∈ (W v).inertiaSubgroup F,
      a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let frob := fun (v : P) (γ : D v) =>
      ∀ x : W v, (W v).valuation ((γ⁻¹).val x.val - x.val ^ (q v)) < 1
    let K := fun v : P => (W v).valuation.Completion
    let j := fun (v : P) (y : E) => (↑(WithVal.toVal (W v).valuation y) : K v)
    let base := fun v : P => closure (Set.range fun t : F => j v (algebraMap F E t))
    let uniform := fun (v : P) (t : K v) => t ∈ base v ∧ t ≠ 0 ∧
      (∀ y ∈ base v, Valued.v (R := K v) y < 1 ↔
        ∃ b ∈ base v, Valued.v (R := K v) b ≤ 1 ∧ y = t * b)
    let X := (v : P) → M → (K v)ˣ
    let integral := fun (v : P) (x : M → (K v)ˣ) =>
      ∀ m : M, Valued.v (R := K v) (x m).val = 1
    let points := fun (v : P) (x : M → (K v)ˣ) =>
      (∀ m m' : M, x (m + m') = x m * x m') ∧
      ∀ (γ : D v) (m : M), ((x m).val, (x (a γ.val m)).val) ∈
        closure (Set.range fun y : L => (j v y.val, j v (γ.val y.val)))
    let rational := fun x : X => ∃ b : M → Lˣ,
      (∀ m m' : M, b (m + m') = b m * b m') ∧
      (∀ (g : G) (m : M), g (b m).val.val = (b (a g m)).val.val) ∧
      ∀ v m, (x v m).val = j v (b m).val.val
    let single := fun (v : P) (μ : Y) (t : K v) (x : X) =>
      (∀ w, w ≠ v → x w = 1) ∧
      ∀ m, (x v m).val = t ^ (μ m)
    p ≠ l →
    (∀ g : G, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, (W v).comap (algebraMap F E) = v.val) →
    FiniteDimensional (Padic l) B →
    (∀ g ∈ weil, ∀ μ : Y, (c g μ).val ∈ B) →
    (∀ μ : Y, ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g ∈ weil, ∀ μ ν : Y, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ weil, ∀ h ∈ weil, ∀ μ : Y,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    ∃ A : Subgroup X, (∀ x : X, x ∈ A ↔
      (∀ v, points v (x v)) ∧ Set.Finite {v : P | ¬ integral v (x v)}) ∧
    ∃ H : Subgroup A, (∀ x : A, x ∈ H ↔ rational x.val) ∧
    ∃ χ : (A ⧸ H) →* ℂˣ,
      let f := fun x : A => χ (QuotientGroup.mk' H x)
      (∃ N : ∀ v, Set (K v), (∀ v, IsOpen (N v) ∧ 1 ∈ N v) ∧
        ∀ x : A, (∀ v ∈ U, integral v (x.val v)) →
          (∀ v ∉ U, ∀ m, (x.val v m).val ∈ N v) → f x = 1) ∧
      ∀ v ∈ U, (∃ γ : D v, frob v γ ∧ γ.val ∈ weil) ∧ (∃ t, uniform v t) ∧
        ∀ γ : D v, frob v γ → γ.val ∈ weil ∧
        ∀ μ : Y, (∀ (δ : D v) (m : M), μ (a δ.val m) = μ m) →
        ∀ t, uniform v t →
          (∃ x : A, single v μ t x.val) ∧
          ∀ x : A, single v μ t x.val → (f x).val = ι (c γ.val μ).val) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι P E G M Y consts geom weil
    L _ _ a c B W D U q frob K j base uniform X integral points rational single
    hpl hL hW hB hcB hct hadd hcc hU
  obtain ⟨γ,hγ,t,ht,N,hP⟩ := core p l n F k ι L a c B W hpl hL hW hB hcB hct hadd hcc hU
  have hweil (v : P) := (LB4.frob_at (p := p) v (W v) (hW v)).2
  let α : P → Y → kˣ := fun v => c (γ v).val
  have hα (v : P) : ∀ μ ν, α v (μ+ν) = α v μ * α v ν := hadd _ (hweil v _ (hγ v))
  obtain ⟨χ,hlev,hval⟩ := LB4.solve_principal L a W U t N ht α hα hP
  let ρ := (Units.map ι.toMonoidHom).comp χ
  refine ⟨LB4.Adeles L a W,fun _ => Iff.rfl,LB4.Diagonal L a W,fun _ => Iff.rfl,ρ,?_,?_⟩
  · refine ⟨fun v => (N v).carrier,fun v => ⟨(N v).isOpen,(N v).one⟩,?_⟩
    intro x hx hy
    exact (congrArg (Units.map ι.toMonoidHom) (hlev x hx hy)).trans (map_one _)
  · intro v hv
    refine ⟨⟨γ v,hγ v,hweil v _ (hγ v)⟩,⟨t v,ht v⟩,?_⟩
    intro s hs
    refine ⟨hweil v _ hs,?_⟩
    intro μ hi u hu
    refine ⟨LB4.single_exists L a W v μ hi u hu,fun x hx => ?_⟩
    have e : χ (QuotientGroup.mk' (LB4.Diagonal L a W) x) = c s.val μ :=
      (hval v hv μ hi u hu x hx).trans
        (LB4.same_value a c W hW hcc v hv (γ v) s (hγ v) hs μ)
    exact congrArg (fun z : kˣ => ι z.val) e
