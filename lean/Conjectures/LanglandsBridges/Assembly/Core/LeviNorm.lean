import Conjectures.LanglandsBridges.Assembly.Core.InputPlaces
noncomputable section
namespace LiuSynthesis

def normPower (q : ℝ) (t : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp (-(Real.log q : ℂ) * t)) (Complex.exp_ne_zero _)

theorem normPower_degree (q : ℝ) (t : ℂ) (d : ℕ) :
    normPower q t ^ d = normPower (q^d) t := by
  apply Units.ext
  change Units.coeHom ℂ (normPower q t ^ d) = (normPower (q^d) t : ℂ)
  rw [map_pow]
  change Complex.exp (-(Real.log q : ℂ) * t) ^ d = Complex.exp (-(Real.log (q^d) : ℂ) * t)
  rw [← Complex.exp_nat_mul,Real.log_pow]
  push_cast
  congr 1
  ring

variable {H W : Type} [Group H] [Group W]
    {α : W →* MulAut H}

structure LeviSectionData (α : W →* MulAut H) where
  L : Type
  [groupL : Group L]
  δ : W →* MulAut L
  j : SemidirectProduct L W δ →* SemidirectProduct H W α
  projects : ∀ x, (j x).right = x.right
  ζ : W →* SemidirectProduct L W δ
  sectionEq : ∀ w, (ζ w).right = w
  r : ℕ
  η : Fin r → ℂˣ →* Subgroup.center L
  invariant : ∀ w i c, δ w (η i c).val = (η i c).val
  exponent : Fin r → ℂ

attribute [instance] LeviSectionData.groupL
namespace LeviSectionData
variable (B : LeviSectionData α) (d : W →* Multiplicative ℤ) (q : ℝ)

local instance centerComm (T : Type) [Group T] : CommGroup (Subgroup.center T) :=
  { (inferInstance : Group (Subgroup.center T)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }

def z : Subgroup.center B.L := ∏ i, B.η i (normPower q (B.exponent i))

theorem weight (n : ℕ) : (B.z q) ^ n = B.z (q^n) := by
  unfold z
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [← map_pow,normPower_degree]

theorem stable (w : W) : B.δ w (B.z q).val = (B.z q).val := by
  let e := (B.δ w).toMonoidHom.comp (Subgroup.center B.L).subtype
  change e (B.z q) = (Subgroup.center B.L).subtype (B.z q)
  let f := (Subgroup.center B.L).subtype
  have h (S : Finset (Fin B.r)) :
      e (∏ i ∈ S, B.η i (normPower q (B.exponent i))) =
      f (∏ i ∈ S, B.η i (normPower q (B.exponent i))) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,map_mul,map_mul,ih]
      exact congrArg (· * _) (show e _ = f _ from B.invariant w i (normPower q (B.exponent i)))
  exact h _

def twisted : W →* SemidirectProduct B.L W B.δ where
  toFun w := ⟨(B.z q).val ^ (d w).toAdd * (B.ζ w).left,w⟩
  map_one' := by ext <;> simp
  map_mul' w v := by
    refine SemidirectProduct.ext ?_ rfl
    simp only [map_mul,show (d w * d v).toAdd = (d w).toAdd + (d v).toAdd from rfl,zpow_add,SemidirectProduct.mul_left,
      B.sectionEq,map_zpow,B.stable]
    have hc := (Subgroup.center B.L).zpow_mem (B.z q).property (d v).toAdd
    rw [mul_assoc,← mul_assoc ((B.z q).val ^ (d v).toAdd),
      ← Subgroup.mem_center_iff.mp hc, mul_assoc,mul_assoc]

def source : W →* SemidirectProduct H W α := B.j.comp (B.twisted d q)

theorem source_over (w : W) : (B.source d q w).right = w := B.projects _

theorem source_inertia (i : W) (hi : d i = 1) (hz : (B.ζ i).left = 1)
    (hj : (B.j ⟨1,i⟩).left = 1) : (B.source d q i).left = 1 := by
  have e : B.twisted d q i = ⟨1,i⟩ := by
    refine SemidirectProduct.ext ?_ rfl
    simp [twisted,hi,hz]
  rw [source,MonoidHom.comp_apply,e,hj]

theorem source_frob (w : W) (n : ℕ) (hw : (d w).toAdd = n) :
    B.source d q w = B.j ⟨(B.z (q^n)).val * (B.ζ w).left,w⟩ := by
  apply congrArg B.j
  refine SemidirectProduct.ext ?_ rfl
  change (B.z q).val ^ (d w).toAdd * (B.ζ w).left = _
  rw [hw,zpow_natCast,← B.weight]
  rfl
end LeviSectionData
end LiuSynthesis
#print axioms LiuSynthesis.LeviSectionData.source_frob
#print axioms LiuSynthesis.LeviSectionData.source_inertia
