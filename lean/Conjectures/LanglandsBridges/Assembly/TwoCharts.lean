import Conjectures.LanglandsBridges.Assembly.FiniteFrob
import Conjectures.LanglandsBridges.Assembly.FrobeniusTransfer
noncomputable section
open IsDedekindDomain
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
local notation "O₀" => (FunctionField.ringOfIntegers k F)
local instance constants : Algebra k O₀ :=
  ((algebraMap (Polynomial k) O₀).comp (algebraMap k (Polynomial k))).toAlgebra

local instance finiteType : Algebra.FiniteType k O₀ := by
  have : IsScalarTower k (Polynomial k) O₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
variable [Algebra k R] [Algebra.FiniteType k R]
def infinity := HeightOneSpectrum.Support R (algebraMap (Polynomial k) F Polynomial.X)
instance finite_infinity : Finite (infinity k F R) :=
  (HeightOneSpectrum.Support.finite R (algebraMap (Polynomial k) F Polynomial.X)).to_subtype
abbrev ClosedPt := HeightOneSpectrum O₀ ⊕ ↥(infinity k F R)
def charts (i : ClosedPt k F R) : ValuationSubring (AlgebraicClosure F) :=
  place F O₀ (infinity k F R) (fun j => above F R j.val) i
def localDegree : ClosedPt k F R → ℕ :=
  Sum.elim (residueDegree k O₀) (fun j => residueDegree k R j.val)
theorem lift_at (i : ClosedPt k F R) :
    Nonempty (ArithmeticLift k F (charts k F R i).valuation (localDegree k F R i)) := by
  cases i with
  | inl a => exact finite_lift k F O₀ a
  | inr b => exact finite_lift k F R b.val
#print axioms lift_at
attribute [local instance] Subgroup.is_normal_topologicalClosure
theorem chart_transfer : (by
  classical
  exact
    ∀ (A B C D : Type)
      (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
      [Group A] [TopologicalSpace A] [T2Space A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group D]
      (S Uπ : Set (ClosedPt k F R))
      (r : (W k F) →* A) (a : (W k F) →* C) (ι : C ≃* B)
      (p : A →* D) (q : B →* D) (f : A → B)
      (L : Subgroup (A × B)) (T : Subgroup B)
      (Ua : Set A) (Ub : Set B)
      (E : ℕ → Subgroup A) (H : ℕ → Subgroup B)
      (ss : A → A) (tt : B → B)
      (s : (ClosedPt k F R) → A),
      let d := localDegree k F R
      let ν := fun i => (charts k F R i).valuation
      let I := inertia k F ν
      let b := ι.toMonoidHom.comp a
      let pair := fun w => (r w, b w)
      let eval := fun x : A × B => f x.1 * x.2
      let U := {v | v ∈ S ∧ I v ≤ a.ker}
      let N := (Subgroup.normalClosure {w : W k F | ∃ v ∈ U, w ∈ I v}).topologicalClosure
      let π := QuotientGroup.mk' N
      let red := fun {G : Type} [Group G] (H : Subgroup G) (V : Set G) =>
        ∀ N : Subgroup G, N ≤ H → (N : Set G) ⊆ V →
          (∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) → N = ⊥
      (Sᶜ).Finite → S ⊆ Uπ →
      (∃ O : Set C, IsOpen O ∧ 1 ∈ O ∧
        ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥) →
      Continuous a → Continuous r → Continuous f →
      (∀ v ∈ Uπ, I v ≤ r.ker) →
      (∀ w, p (r w) = q (b w)) →
      (∀ x, q (f x) = 1) →
      Monotone H → (∀ y, ∃ n, y ∈ H n) →
      (∃ n, ∀ w, r w ∈ E n) → (∀ n, ∃ m, ∀ x ∈ E n, f x ∈ H m) →
      (∀ w, pair w ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L, f (x.1*y.1) * x.2 = f x.1 * x.2 * f y.1) →
      red (L.map (MonoidHom.fst A B)) Ua →
      b (Classical.choose (weil_degree k F full).2) ∈ T →
      (∀ x ∈ Ub, ∀ n : ℕ, 0 < n → x^n ∈ T → x = 1) →
      (∀ Z : Finset B, (∀ w, ∃ y ∈ Z, y⁻¹ * b w ∈ T) →
        ∀ x ∈ L, ∃ y ∈ Z, y⁻¹ * x.2 ∈ T) →
      (∀ w, tt (b w) = b w) →
      (∀ h : ↥L →* B, (∀ x, h x = eval x.val) →
        ∀ x : ↥L, tt (h x) = eval (ss x.val.1,tt x.val.2)) →
      (∀ v ∈ Uπ, ∀ z : ArithmeticLift k F (ν v) (d v), ss (r z.geometric) = s v) →
      (Uᶜ).Finite ∧ U ⊆ Uπ ∧ (b '' ((deg k F).ker : Set (W k F))).Finite ∧
      red L (Ua ×ˢ Ub) ∧
      ∃ (c ρ : ((W k F) ⧸ N) →* B) (h : ↥L →* B) (n : ℕ),
        Continuous c ∧ Continuous ρ ∧
        (∀ y, c y ∈ H n ∧ ρ y ∈ H n ∧ q (ρ y) = q (c y)) ∧
        (∀ w, c (π w) = b w ∧ ρ (π w) = f (r w) * b w) ∧
        (∀ x, h x = eval x.val) ∧
        (∀ v ∈ U, ∃ γ : (W k F) ⧸ N, ∃ z : ArithmeticLift k F (ν v) (d v),
          γ = π z.geometric ∧ tt (ρ γ) = f (s v) * c γ ∧
          ∀ y : ArithmeticLift k F (ν v) (d v), π y.geometric = γ ∧
            (deg k F y.geometric).toAdd = (d v : ℤ) ∧ ss (r y.geometric) = s v)) := by
  classical

  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt s d ν I b pair ev U N π red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  exact frobenius_transfer k F (infinity k F R) (fun j => above F R j.val)
    A B C D full S Uπ r a ι p q f L T Ua Ub E H ss tt d s
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval
    (fun v hv => ⟨Classical.choice (lift_at k F R v),hss v hv _⟩)
#print axioms chart_transfer
end DanusWeil.Places
