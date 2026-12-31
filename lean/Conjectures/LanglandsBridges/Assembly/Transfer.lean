import Conjectures.LanglandsBridges.Assembly.Weil
import Conjectures.LanglandsBridges.V22Part5WeilTransferOnEveryInputPlace
namespace DanusWeil
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]

theorem open_basis (O : Set (W k F)) (ho : IsOpen O) (h1 : 1 ∈ O) :
    ∃ H : Subgroup (W k F), IsOpen (H : Set (W k F)) ∧ (H : Set (W k F)) ⊆ O := by
  obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp ho
  let j : G F → G F × Multiplicative ℤ := fun x => (x,1)
  have hj : Continuous j := by unfold j; fun_prop
  have hx : j ⁻¹' U ∈ nhds (1 : G F) := (hu.preimage hj).mem_nhds h1
  obtain ⟨_, ⟨_, ⟨E,hE : FiniteDimensional F E,rfl⟩,rfl⟩,hsub⟩ :=
    (galGroupBasis F (AlgebraicClosure F)).nhds_one_hasBasis.mem_iff.mp hx
  let p : W k F →* G F := (MonoidHom.fst _ _).comp (W k F).subtype
  have hp : Continuous p := by
    change Continuous (fun x : W k F => x.val.1)
    fun_prop
  refine ⟨E.fixingSubgroup.comap p ⊓ (deg k F).ker,
    (E.fixingSubgroup_isOpen.preimage hp).inter (open_geo k F), ?_⟩
  rintro ⟨⟨a,b⟩,h⟩ ⟨ha,hb⟩
  change b = 1 at hb
  subst b
  exact hsub (show a ∈ E.fixingSubgroup from ha)

attribute [local instance] Subgroup.is_normal_topologicalClosure

theorem transfer : (by
  classical
  exact
    ∀ (P A B C D : Type)
      (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
      [Group A] [TopologicalSpace A] [T2Space A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group D]
      (S Uπ : Set P) (I : P → Subgroup (W k F))
      (r : (W k F) →* A) (a : (W k F) →* C) (ι : C ≃* B)
      (p : A →* D) (q : B →* D) (f : A → B)
      (L : Subgroup (A × B)) (T : Subgroup B)
      (Ua : Set A) (Ub : Set B)
      (E : ℕ → Subgroup A) (H : ℕ → Subgroup B)
      (ss : A → A) (tt : B → B) (φ : P → (W k F)) (s : P → A),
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
      (∀ O : Set (W k F), IsOpen O → 1 ∈ O → {v | ¬ (I v : Set (W k F)) ⊆ O}.Finite) →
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
      (∀ v ∈ Uπ, ss (r (φ v)) = s v) →
      (Uᶜ).Finite ∧ U ⊆ Uπ ∧ (b '' ((deg k F).ker : Set (W k F))).Finite ∧
      red L (Ua ×ˢ Ub) ∧
      ∃ (c ρ : ((W k F) ⧸ N) →* B) (h : ↥L →* B) (n : ℕ),
        Continuous c ∧ Continuous ρ ∧
        (∀ y, c y ∈ H n ∧ ρ y ∈ H n ∧ q (ρ y) = q (c y)) ∧
        (∀ w, c (π w) = b w ∧ ρ (π w) = f (r w) * b w) ∧
        (∀ x, h x = eval x.val) ∧
        (∀ v ∈ U, tt (ρ (π (φ v))) = f (s v) * c (π (φ v)))) := by
  classical
  intro P A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ I r a ι p q f L T Ua Ub E H ss tt φ s b pair ev U N π red
    hS hU hI hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  have hker (J : Subgroup (W k F)) (hj : J.Normal) (hc : IsClosed (J : Set (W k F)))
      (hI : ∀ v ∈ U, I v ≤ J) : π.ker ≤ J := by
    unfold π
    rw [QuotientGroup.ker_mk']
    apply closure_minimal _ hc
    apply Subgroup.normalClosure_le_normal
    rintro w ⟨v,hv,hw⟩
    exact hI v hv hw
  let z := Classical.choose (weil_degree k F full).2
  have hdecomp := (Classical.choose_spec (weil_degree k F full).2).2
  exact Conjectures.LanglandsBridges.V22Part5WeilTransferOnEveryInputPlace
    P (W k F) ((W k F) ⧸ N) A B C D S Uπ I r a ι p q f π (deg k F).ker z
    (fun w => (deg k F w).toAdd) L T Ua Ub E H ss tt φ s hS hU hI hC ha hr hf
    (open_geo k F) (compact_geo k F) (open_basis k F) hdecomp
    (QuotientGroup.isOpenMap_coe) (QuotientGroup.mk_surjective) hker hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
#print axioms open_basis
#print axioms transfer
end DanusWeil
