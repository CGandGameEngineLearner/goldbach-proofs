import Conjectures.LanglandsBridges.Assembly.ChangePlace
import Conjectures.LanglandsBridges.Assembly.ResidueDegree
import Conjectures.LanglandsBridges.Assembly.GoodPlaces
open IsLocalRing
noncomputable section
open IsDedekindDomain
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))
attribute [local instance] Subgroup.is_normal_topologicalClosure
theorem invariant_transfer : (by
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
      (∀ V : ValuationSubring F, V ≠ ⊤ → ∃! i : Point F k, basePlace F k i = V) ∧
      (∀ i : Point F k, basePlace F k i ≠ ⊤ ∧
        (∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ charts k F O₁ i ↔ x ∈ basePlace F k i) ∧
        Nat.card (ResidueField (basePlace F k i)) = Fintype.card k ^ d i ∧
        0 < d i ∧ Nonempty (ArithmeticLift k F (ν i) (d i))) ∧
      U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ Uπ ∧ (b '' ((deg k F).ker : Set (W k F))).Finite ∧
      red L (Ua ×ˢ Ub) ∧
      ∃ (c ρ : ((W k F) ⧸ N) →* B) (h : ↥L →* B) (n : ℕ),
        Continuous c ∧ Continuous ρ ∧
        (∀ y, c y ∈ H n ∧ ρ y ∈ H n ∧ q (ρ y) = q (c y)) ∧
        (∀ w, c (π w) = b w ∧ ρ (π w) = f (r w) * b w) ∧
        (∀ x, h x = eval x.val) ∧
        (∀ v ∈ U, ∃ γ : (W k F) ⧸ N, ∃ z : ArithmeticLift k F (ν v) (d v),
          γ = π z.geometric ∧ tt (ρ γ) = f (s v) * c γ ∧
          (∀ V : ValuationSubring (AlgebraicClosure F),
            (∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ V ↔ x ∈ basePlace F k v) →
            Nonempty (ArithmeticLift k F V.valuation (d v)) ∧
            ∀ z' : ArithmeticLift k F V.valuation (d v), ∃ g : W k F,
              π g * π z'.geometric * (π g)⁻¹ = γ ∧
              ρ (π g) * ρ (π z'.geometric) * (ρ (π g))⁻¹ = ρ γ ∧
              c (π g) * c (π z'.geometric) * (c (π g))⁻¹ = c γ) ∧
          ∀ y : ArithmeticLift k F (ν v) (d v), π y.geometric = γ ∧
            (deg k F y.geometric).toAdd = (d v : ℤ) ∧ ss (r y.geometric) = s v)) := by
  classical
  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt s d ν I b pair ev U N π red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  refine ⟨basePlace_complete F k, fun i => ⟨basePlace_ne_top F k i, restricts F k i,
    (degree_card k F i).1, (degree_card k F i).2, lift_at k F O₁ i⟩,?_⟩
  have result := chart_transfer k F O₁ A B C D full S Uπ r a ι p q f L T Ua Ub E H ss tt s
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  obtain ⟨hfin,hsub,hg,hl,c,ρ,h,n,hc,hρ,hh,hw,hval,hmatch⟩ := result
  refine ⟨good_places k F U hfin,hfin,hsub,hg,hl,c,ρ,h,n,hc,hρ,hh,hw,hval,?_⟩
  intro v hv
  obtain ⟨γ,z,hz,hz',hrest⟩ := hmatch v hv
  refine ⟨γ,z,hz,hz',?_,hrest⟩
  intro V hV
  let j := algebraMap F (AlgebraicClosure F)
  have eq : (V.valuation.comap j).IsEquiv ((ν v).comap j) := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro x
    change V.valuation (j x) ≤ 1 ↔ (charts k F O₁ v).valuation (j x) ≤ 1
    rw [ValuationSubring.valuation_le_one_iff,ValuationSubring.valuation_le_one_iff]
    exact (hV x).trans (restricts F k v x).symm
  constructor
  · apply exists_lift
    intro x hx
    have hb := z.residue (j x) ((Valuation.isEquiv_iff_val_le_one.mp eq).mp hx)
    rw [show z.σ (j x) = j x from z.σ.commutes x,Valuation.map_sub_swap] at hb
    rw [← map_pow,← map_sub] at hb ⊢
    exact eq.lt_one_iff_lt_one.mpr hb
  intro z'
  obtain ⟨g,hg'⟩ := change_place k F V.valuation ν v (degree_card k F v).2 z' eq
  have hker : I v ≤ π.ker := by
    unfold π
    rw [QuotientGroup.ker_mk']
    intro x hx
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨v,hv,hx⟩)
  have heq := hker (hg' z)
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv,← hz] at heq
  exact ⟨g,heq,by rw [← heq,map_mul,map_mul,map_inv],by rw [← heq,map_mul,map_mul,map_inv]⟩
#print axioms invariant_transfer
end DanusWeil.Places
