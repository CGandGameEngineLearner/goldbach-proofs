import Conjectures.LanglandsBridges.Assembly.IntrinsicTransfer
import Conjectures.LanglandsBridges.Assembly.Descent

noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

abbrev LiftAt (v : Point F k) :=
  ArithmeticLift k F (charts k F O₁ v).valuation (localDegree k F O₁ v)

def standardLift (v : Point F k) : LiftAt k F v :=
  Classical.choice (lift_at k F O₁ v)

abbrev inertiaAt := inertia k F (fun i => (charts k F O₁ i).valuation)

/-- The full set for Theorem 1.3 once the unramified locus of H is fixed. -/
def goodFor {B : Type} [Group B] (R : Set (Point F k)) (ρ : W k F →* B) :=
  {v | v ∈ R ∧ inertiaAt k F v ≤ ρ.ker}

/-- Transfer at the specified original places, without shrinking them.
Changing a lift at the chosen prolongation preserves the actual value.
Changing the prolongation only gives conjugacy in the image of W. -/
structure Matches {B : Type} [Group B] (U : Set (Point F k))
    (ρ : W k F →* B) (tt : B → B) (target : Point F k → B) : Prop where
  cofinite : (Uᶜ).Finite
  unramified : ∀ v ∈ U, inertiaAt k F v ≤ ρ.ker
  value : ∀ v ∈ U, ∀ z : LiftAt k F v, tt (ρ z.geometric) = target v
  change : ∀ v ∈ U, ∀ V : ValuationSubring (AlgebraicClosure F),
    (∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ V ↔ x ∈ basePlace F k v) →
    Nonempty (ArithmeticLift k F V.valuation (localDegree k F O₁ v)) ∧
    ∀ z : ArithmeticLift k F V.valuation (localDegree k F O₁ v), ∃ g : W k F,
      ρ g * ρ z.geometric * (ρ g)⁻¹ = ρ (standardLift k F v).geometric

theorem transfer_matches : (by
  classical
  exact
    ∀ (A B C D : Type)
      (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
      [Group A] [TopologicalSpace A] [T2Space A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group D]
      (S Uπ : Set (Point F k))
      (r : (W k F) →* A) (a : (W k F) →* C) (ι : C ≃* B)
      (p : A →* D) (q : B →* D) (f : A → B)
      (L : Subgroup (A × B)) (T : Subgroup B)
      (Ua : Set A) (Ub : Set B)
      (E : ℕ → Subgroup A) (H : ℕ → Subgroup B)
      (ss : A → A) (tt : B → B)
      (s : (Point F k) → A),
      let d := localDegree k F O₁
      let ν := fun i => (charts k F O₁ i).valuation
      let I := inertia k F ν
      let b := ι.toMonoidHom.comp a
      let pair := fun w => (r w, b w)
      let eval := fun x : A × B => f x.1 * x.2
      let U := {v | v ∈ S ∧ I v ≤ a.ker}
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
      ∃ ρ : W k F →* B, Continuous ρ ∧
        (∀ w, ρ w = f (r w) * b w) ∧
        (∃ n, ∀ w, ρ w ∈ H n ∧ q (ρ w) = q (b w)) ∧
        Matches k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric)) := by
  classical
  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt s d ν I b pair ev U red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss

  have main := intrinsic_transfer k F A B C D full S Uπ r a ι p q f L T Ua Ub E H ss tt s
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  obtain ⟨_,_,_,hfin,_,_,_,hπ,_,_,_,_,_,_,_,_,_,_,_,c,ρ,_,n,_,hρ,hh,hw,_,hm⟩ := main
  let π := project k F (basePlace F k '' U)
  refine ⟨ρ.comp π,hρ.comp hπ,fun w => (hw w).2,⟨n,fun w =>
    ⟨(hh (π w)).2.1,(hh (π w)).2.2.trans (congrArg q (hw w).1)⟩⟩,hfin,?_,?_,?_⟩
  · intro v hv w hw'
    have h : w ∈ π.ker := by
      dsimp [π]
      rw [projection_kernel k F full (charts k F O₁) (basePlace F k) U (restricts F k)]
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨v,hv,hw'⟩)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp h, map_one]
  · intro v hv z
    obtain ⟨γ,_,_,_,hval,_,hy⟩ := hm v hv
    rw [MonoidHom.comp_apply, (hy z).1, hval, ← (hw _).1,
      (hy (standardLift k F v)).1]
  · intro v hv V hV
    obtain ⟨γ,_,_,_,_,hall,hy⟩ := hm v hv
    obtain ⟨hne,hconj⟩ := hall V hV
    refine ⟨hne,fun z => ?_⟩
    obtain ⟨g,_,_,h,_⟩ := hconj z
    refine ⟨g,h.trans ?_⟩
    rw [MonoidHom.comp_apply,(hy (standardLift k F v)).1]

#print axioms transfer_matches
end DanusWeil.Places
