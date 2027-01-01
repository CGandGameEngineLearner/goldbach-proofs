import Conjectures.LanglandsBridges.Assembly.Canonical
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
theorem intrinsic_transfer : (by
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
      let V₀ := basePlace F k '' U
      let π := project k F V₀
      let δ := degreeOver k F V₀
      let κ := forgetOver k F V₀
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
      Continuous π ∧ IsOpenMap π ∧ Function.Surjective π ∧
      Function.Injective κ ∧ DenseRange κ ∧ Continuous δ ∧ Function.Surjective δ ∧
      IsOpen (δ.ker : Set (WeilOver k F V₀)) ∧ IsCompact (δ.ker : Set (WeilOver k F V₀)) ∧
      δ.ker.map κ = (constantsOver k F V₀).ker ∧
      (∀ w, δ (π w) = deg k F w) ∧
      (∀ g n, (g,n) ∈ WeilOver k F V₀ ↔ constantsOver k F V₀ g = phi k ^ n.toAdd) ∧
      ∃ (c ρ : (WeilOver k F V₀) →* B) (h : ↥L →* B) (n : ℕ),
        Continuous c ∧ Continuous ρ ∧
        (∀ y, c y ∈ H n ∧ ρ y ∈ H n ∧ q (ρ y) = q (c y)) ∧
        (∀ w, c (π w) = b w ∧ ρ (π w) = f (r w) * b w) ∧
        (∀ x, h x = eval x.val) ∧
        (∀ v ∈ U, ∃ γ : WeilOver k F V₀, ∃ z : ArithmeticLift k F (ν v) (d v),
          γ = π z.geometric ∧ (δ γ).toAdd = (d v : ℤ) ∧ tt (ρ γ) = f (s v) * c γ ∧
          (∀ V : ValuationSubring (AlgebraicClosure F),
            (∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ V ↔ x ∈ basePlace F k v) →
            Nonempty (ArithmeticLift k F V.valuation (d v)) ∧
            ∀ z' : ArithmeticLift k F V.valuation (d v), ∃ g : W k F,
              (δ (π z'.geometric)).toAdd = (d v : ℤ) ∧
              π g * π z'.geometric * (π g)⁻¹ = γ ∧
              ρ (π g) * ρ (π z'.geometric) * (ρ (π g))⁻¹ = ρ γ ∧
              c (π g) * c (π z'.geometric) * (c (π g))⁻¹ = c γ) ∧
          ∀ y : ArithmeticLift k F (ν v) (d v), π y.geometric = γ ∧
            (deg k F y.geometric).toAdd = (d v : ℤ) ∧ ss (r y.geometric) = s v)) := by
  classical
  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt s d ν I b pair ev U V₀ π δ κ red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss

  have main := invariant_transfer k F A B C D full S Uπ r a ι p q f L T Ua Ub E H ss tt s
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  obtain ⟨hplaces,hlifts,hinf,hfin,hsub,hgeo,hpair,c,ρ,h,n,hc,hρ,hh,hw,hval,hmatch⟩ := main
  obtain ⟨e,heq⟩ := intrinsic_comparison k F full (charts k F O₁) (basePlace F k) U (restricts F k)
  obtain ⟨_,hdense,hinj,hδ,hsur,hopen,hcompact,hkernel⟩ := absolute_sequence k F full V₀
  have hop : IsOpenMap π := by
    have hm : (π : W k F → WeilOver k F V₀) =
        e ∘ (QuotientGroup.mk' (NW k F (inertiaSet k F ν U))) := funext (fun w => (heq w).symm)
    rw [hm]
    exact e.toHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe
  let c' := c.comp e.symm.toMulEquiv.toMonoidHom
  let ρ' := ρ.comp e.symm.toMulEquiv.toMonoidHom
  have eπ : ∀ w, e.symm (π w) = QuotientGroup.mk w :=
    fun w => e.symm_apply_eq.mpr (heq w).symm
  have hc' (w) : c' (π w) = c (QuotientGroup.mk w) := congrArg c (eπ w)
  have hρ' (w) : ρ' (π w) = ρ (QuotientGroup.mk w) := congrArg ρ (eπ w)
  refine ⟨hplaces,hlifts,hinf,hfin,hsub,hgeo,hpair,project_continuous k F V₀,hop,
    project_surjective k F V₀,hinj,hdense,hδ,hsur,hopen,hcompact,hkernel,fun _ => rfl,
    weil_iff k F V₀,c',ρ',h,n,hc.comp e.symm.continuous,hρ.comp e.symm.continuous,
    fun x => hh (e.symm x),?_,hval,?_⟩
  · intro w
    exact ⟨(hc' w).trans (hw w).1,(hρ' w).trans (hw w).2⟩
  intro v hv
  obtain ⟨γ,z,hγ,hγ',hV,hy⟩ := hmatch v hv
  subst γ
  refine ⟨π z.geometric,z,rfl,rfl,?_,?_,?_⟩
  · rw [hρ',hc']; exact hγ'
  · intro V hres
    obtain ⟨hlift,hconj⟩ := hV V hres
    refine ⟨hlift,fun z' => ?_⟩
    obtain ⟨g,hg,hgρ,hgc⟩ := hconj z'
    refine ⟨g,rfl,?_,?_,?_⟩
    · rw [← map_inv,← map_mul,← map_mul] at hg ⊢
      exact (heq _).symm.trans ((congrArg e hg).trans (heq _))
    · rw [hρ',hρ',hρ']; exact hgρ
    · rw [hc',hc',hc']; exact hgc
  · intro y
    obtain ⟨hγy,hdy,hsy⟩ := hy y
    exact ⟨(heq y.geometric).symm.trans ((congrArg e hγy).trans (heq z.geometric)),hdy,hsy⟩

#print axioms intrinsic_transfer
end DanusWeil.Places
