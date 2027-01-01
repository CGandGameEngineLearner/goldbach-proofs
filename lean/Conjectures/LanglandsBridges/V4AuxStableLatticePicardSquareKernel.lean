import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

namespace Conjectures.LanglandsBridges

private lemma zmod2_linear_functional {P : Type*} [AddCommGroup P]
    (a : P) (ha : ¬ ∃ b : P, a = b + b) :
    ∃ χ : P →+ ZMod 2, χ a ≠ 0 := by
  classical
  let D : AddSubgroup P :=
    ⟨⟨⟨{x : P | ∃ b : P, x = b + b}, by rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨b₁ + b₂, by abel⟩⟩,
      ⟨0, by simp⟩⟩,
     by rintro _ ⟨b, rfl⟩; exact ⟨-b, by abel⟩⟩
  let Q := P ⧸ D
  have hQ_two : ∀ x : Q, x + x = 0 := by
    intro x
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective D x
    rw [← map_add]
    exact (QuotientAddGroup.eq_zero_iff (p + p)).mpr ⟨p, rfl⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let smulQ : ZMod 2 → Q → Q := fun c x => if c = 0 then 0 else x
  have hZMod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by
    intro c; fin_cases c
    · left; rfl
    · right; rfl
  let instMod : Module (ZMod 2) Q :=
    { smul := smulQ
      one_smul := fun x => by change (if (1 : ZMod 2) = 0 then 0 else x) = x; simp
      mul_smul := fun c₁ c₂ x => by
        change (if c₁ * c₂ = 0 then 0 else x) = (if c₁ = 0 then 0 else if c₂ = 0 then 0 else x)
        rcases hZMod2_cases c₁ with rfl | rfl <;> rcases hZMod2_cases c₂ with rfl | rfl <;> simp
      smul_zero := fun c => by
        change (if c = 0 then (0 : Q) else 0) = 0; simp
      smul_add := fun c x y => by
        change (if c = 0 then (0 : Q) else x + y) = (if c = 0 then 0 else x) + (if c = 0 then 0 else y)
        rcases hZMod2_cases c with rfl | rfl <;> simp
      zero_smul := fun x => by
        change (if (0 : ZMod 2) = 0 then (0 : Q) else x) = 0; simp, add_smul := fun c₁ c₂ x => by
        change (if c₁ + c₂ = 0 then (0 : Q) else x) = (if c₁ = 0 then 0 else x) + (if c₂ = 0 then 0 else x)
        rcases hZMod2_cases c₁ with rfl | rfl <;> rcases hZMod2_cases c₂ with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          simp [h11, hQ_two x] }
  let _inst : Module (ZMod 2) Q := instMod
  let q₀ : Q := QuotientAddGroup.mk' D a
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    exact ha ((QuotientAddGroup.eq_zero_iff a).mp h0)
  let b := Module.Basis.ofVectorSpace (ZMod 2) Q
  have hex_i : ∃ i, b.repr q₀ i ≠ 0 := by
    by_contra h
    push Not at h
    have hr0 : b.repr q₀ = 0 := Finsupp.ext h
    exact hq₀_ne (b.repr.injective (hr0.trans (map_zero b.repr).symm))
  obtain ⟨i₀, hi₀⟩ := hex_i
  let φ : Q →ₗ[ZMod 2] ZMod 2 := b.coord i₀
  let χ : P →+ ZMod 2 := φ.toAddMonoidHom.comp (QuotientAddGroup.mk' D)
  refine ⟨χ, ?_⟩
  exact hi₀

theorem V4AuxStableLatticePicardSquareKernel :
    by
  classical
  exact
    ∀ (R E Γ Δ P X : Type) [CommRing R] [Field E] [Algebra R E]
      [TopologicalSpace E] [IsTopologicalRing E]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
      [Group Δ] [AddCommGroup P]
      (n : ℕ) (l : R) (ρ : Representation E Γ (Fin n → E))
      (δ : Γ →* Δ) (fr : X → Γ) (cl : X → P),
    let M := Submodule.span R {v : Fin n → E | ∃ (g : Γ) (i : Fin n),
      v = ρ g (Pi.single i (1 : E))}
    let trivialMod := fun g : Γ => ∀ v ∈ M, ∃ u ∈ M, ρ g v - v = (l ^ 2) • u
    IsOpen (Set.range (algebraMap R E)) → algebraMap R E l ≠ 0 →
    (∀ v : Fin n → E, Continuous (fun g : Γ => ρ g v)) →
    IsOpen {g : Γ | δ g = 1} →
    (∃ S : Finset P, AddSubgroup.closure (S : Set P) = ⊤) →
    (∀ χ : P →+ ZMod 2, ∃ τ : Γ →* Multiplicative (ZMod 2),
      IsOpen {g : Γ | τ g = 1} ∧ ∀ v, τ (fr v) = Multiplicative.ofAdd (χ (cl v))) →
    M.FG ∧ Submodule.span E (M : Set (Fin n → E)) = ⊤ ∧
    (∀ g : Γ, ∀ v ∈ M, ρ g v ∈ M) ∧
    ∃ (C : Finset (P →+ ZMod 2)) (H : Subgroup Γ),
      (∀ a : P, (∀ χ ∈ C, χ a = 0) ↔ ∃ b : P, a = b + b) ∧
      H.Normal ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
      (∀ g ∈ H, δ g = 1 ∧ trivialMod g) ∧
      (∀ v : X, fr v ∈ H ↔ δ (fr v) = 1 ∧ trivialMod (fr v) ∧
        ∃ b : P, cl v = b + b) := by
  classical
  intro R E Γ Δ P X _ _ _ _ _ _ _ _ _ _ _ n l ρ δ fr cl M trivialMod
    hR_open hl_ne hρ_cont hδ_open hP_fg hχ_ex
  let e : Fin n → (Fin n → E) := fun i => Pi.single i (1 : E)
  have he_mem : ∀ i : Fin n, e i ∈ M := fun i =>
    Submodule.subset_span ⟨1, i, by simp [e]⟩
  have hM_stab : ∀ g : Γ, ∀ v ∈ M, ρ g v ∈ M := by
    intro g v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', i, rfl⟩ := hx
      have heq : ρ g (ρ g' (Pi.single i (1 : E))) = ρ (g * g') (Pi.single i (1 : E)) := by
        rw [map_mul]; rfl
      rw [heq]
      exact Submodule.subset_span ⟨g * g', i, rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact M.add_mem ihx ihy
    | smul r x _ ihx =>
      have hsm : ρ g (r • x) = r • ρ g x := by
        rw [← algebraMap_smul E r x, map_smul, algebraMap_smul]
      rw [hsm]; exact M.smul_mem r ihx
  have hM_span_E : Submodule.span E (M : Set (Fin n → E)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin n, v i • e i := by
      ext j; simp [e, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (he_mem i))
  -- Prove M.FG using compactness of Γ and openness of Set.range (algebraMap R E)
  let O_E : Set E := Set.range (algebraMap R E)
  let U : Set Γ := ⋂ i : Fin n, ⋂ j : Fin n, (fun g : Γ => ρ g (e i) j) ⁻¹' O_E
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact hR_open.preimage ((continuous_apply j).comp (hρ_cont (e i)))
  have h1_mem_U : (1 : Γ) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_preimage, map_one, one_apply_eq_self]
    intro i j
    by_cases h : j = i
    · subst h; exact ⟨1, by simp [e]⟩
    · exact ⟨0, by simp [e, Pi.single_eq_of_ne h]⟩
  have hcov : (Set.univ : Set Γ) ⊆ ⋃ γ : Γ, (fun g : Γ => γ⁻¹ * g) ⁻¹' U := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g, by simpa using h1_mem_U⟩
  have hopen_cov : ∀ γ : Γ, IsOpen ((fun g : Γ => γ⁻¹ * g) ⁻¹' U) := fun γ =>
    hU_open.preimage (continuous_const.mul continuous_id)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hopen_cov hcov
  let T : Finset (Fin n → E) := (F ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => ρ p.1 (e p.2))
  have hM_eq_T : M = Submodule.span R (T : Set (Fin n → E)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨g, i, rfl⟩
      have hg := hF (Set.mem_univ g)
      rw [Set.mem_iUnion₂] at hg
      obtain ⟨γ, hγF, hγg⟩ := hg
      have hcoord : ∀ j : Fin n, ∃ r : R, algebraMap R E r = ρ (γ⁻¹ * g) (e i) j := by
        intro j
        have hj := Set.mem_iInter.mp (Set.mem_iInter.mp hγg i) j
        exact hj
      choose r hr using hcoord
      have hvec : ρ (γ⁻¹ * g) (e i) = ∑ j : Fin n, r j • e j := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, ← algebraMap_smul E, smul_eq_mul, hr j]
          simp [e]
        · intro k _ hk
          rw [Pi.smul_apply]
          simp [e, Pi.single_eq_of_ne (Ne.symm hk)]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hstep : ρ g (e i) = ∑ j : Fin n, r j • ρ γ (e j) := by
        have hmul : g = γ * (γ⁻¹ * g) := (mul_inv_cancel_left γ g).symm
        conv_lhs => rw [hmul]
        have hcomp : ρ (γ * (γ⁻¹ * g)) (e i) = ρ γ (ρ (γ⁻¹ * g) (e i)) := by rw [map_mul]; rfl
        rw [hcomp, hvec, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [← algebraMap_smul E, map_smul, algebraMap_smul]
      change ρ g (e i) ∈ Submodule.span R (T : Set (Fin n → E))
      rw [hstep]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨(γ, j), Finset.mem_product.mpr ⟨hγF, Finset.mem_univ j⟩, rfl⟩
    · rw [Submodule.span_le]
      intro v hv
      rw [Finset.mem_coe, Finset.mem_image] at hv
      obtain ⟨⟨γ, j⟩, _, rfl⟩ := hv
      exact Submodule.subset_span ⟨γ, j, rfl⟩
  have hM_fg : M.FG := ⟨T, hM_eq_T.symm⟩
  -- Construct finite C : Finset (P →+ ZMod 2)
  obtain ⟨S, hS⟩ := hP_fg
  have hDual_fin : Finite (P →+ ZMod 2) := by
    let restrictS : (P →+ ZMod 2) → (S → ZMod 2) := fun χ s => χ s.val
    have hinj : Function.Injective restrictS := by
      intro χ₁ χ₂ h
      ext a
      have ha : a ∈ AddSubgroup.closure (S : Set P) := hS.symm ▸ AddSubgroup.mem_top a
      induction ha using AddSubgroup.closure_induction with
      | mem x hx => exact congrFun h ⟨x, hx⟩
      | zero => simp
      | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
      | neg x _ ihx => rw [map_neg, map_neg, ihx]
    exact Finite.of_injective restrictS hinj
  let C : Finset (P →+ ZMod 2) := (Set.finite_univ (α := P →+ ZMod 2)).toFinset
  have hC_iff : ∀ a : P, (∀ χ ∈ C, χ a = 0) ↔ ∃ b : P, a = b + b := by
    intro a
    constructor
    · intro hall
      by_contra hnot
      obtain ⟨χ, hχne⟩ := zmod2_linear_functional a hnot
      exact hχne (hall χ (by simp [C]))
    · rintro ⟨b, rfl⟩ χ _
      rw [map_add]
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this (χ b)
  -- Subgroup H_mod := {g : Γ | trivialMod g} is normal and open
  have hsmul_ρ : ∀ (g : Γ) (r : R) (u : Fin n → E), ρ g (r • u) = r • ρ g u := fun g r u => by
    rw [← algebraMap_smul E r u, map_smul, algebraMap_smul]
  let Hmod : Subgroup Γ :=
    { carrier := {g : Γ | trivialMod g}
      one_mem' := fun v _ => ⟨0, M.zero_mem, by simp⟩
      mul_mem' := fun {g₁ g₂} h1 h2 v hv => by
        obtain ⟨u₁, hu₁, heq1⟩ := h1 v hv
        obtain ⟨u₂, hu₂, heq2⟩ := h2 v hv
        refine ⟨ρ g₁ u₂ + u₁, M.add_mem (hM_stab g₁ u₂ hu₂) hu₁, ?_⟩
        have hcomp : ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v) := by rw [map_mul]; rfl
        calc ρ (g₁ * g₂) v - v = ρ g₁ (ρ g₂ v - v) + (ρ g₁ v - v) := by
              rw [hcomp, map_sub]; abel
          _ = ρ g₁ ((l ^ 2) • u₂) + (l ^ 2) • u₁ := by rw [heq2, heq1]
          _ = (l ^ 2) • (ρ g₁ u₂ + u₁) := by rw [hsmul_ρ, smul_add]
      inv_mem' := fun {g} hg v hv => by
        obtain ⟨u, hu, heq⟩ := hg v hv
        refine ⟨-(ρ g⁻¹ u), M.neg_mem (hM_stab g⁻¹ u hu), ?_⟩
        have hinv : ρ g⁻¹ (ρ g v) = v := by
          have : ρ g⁻¹ (ρ g v) = ρ (g⁻¹ * g) v := by rw [map_mul]; rfl
          rw [this, inv_mul_cancel, map_one]; rfl
        calc ρ g⁻¹ v - v = -(ρ g⁻¹ (ρ g v - v)) := by rw [map_sub, hinv]; abel
          _ = -(ρ g⁻¹ ((l ^ 2) • u)) := by rw [heq]
          _ = (l ^ 2) • -(ρ g⁻¹ u) := by rw [hsmul_ρ, smul_neg] }
  have hHmod_norm : Hmod.Normal := by
    refine ⟨fun g hg h => ?_⟩
    intro v hv
    obtain ⟨u, hu, heq⟩ := hg (ρ h⁻¹ v) (hM_stab h⁻¹ v hv)
    refine ⟨ρ h u, hM_stab h u hu, ?_⟩
    have h1 : ρ (h * g * h⁻¹) v = ρ h (ρ g (ρ h⁻¹ v)) := by simp [map_mul]
    have h2 : ρ h (ρ h⁻¹ v) = v := by
      have : ρ h (ρ h⁻¹ v) = ρ (h * h⁻¹) v := by rw [map_mul]; rfl
      rw [this, mul_inv_cancel, map_one]; rfl
    calc ρ (h * g * h⁻¹) v - v = ρ h (ρ g (ρ h⁻¹ v) - ρ h⁻¹ v) := by rw [h1, map_sub, h2]
      _ = ρ h ((l ^ 2) • u) := by rw [heq]
      _ = (l ^ 2) • ρ h u := hsmul_ρ h (l ^ 2) u
  have hHmod_open : IsOpen (Hmod : Set Γ) := by
    let c₂ : E := algebraMap R E (l ^ 2)
    have hc₂_ne : c₂ ≠ 0 := by
      dsimp only [c₂]; rw [map_pow]; exact pow_ne_zero 2 hl_ne
    let W : Set Γ := ⋂ v ∈ T, ⋂ j : Fin n, (fun g : Γ => c₂⁻¹ * (ρ g v - v) j) ⁻¹' O_E
    have hW_open : IsOpen W := by
      refine isOpen_biInter_finset fun v _ => isOpen_iInter_of_finite fun j => ?_
      exact hR_open.preimage (continuous_const.mul ((continuous_apply j).comp ((hρ_cont v).sub continuous_const)))
    have h1_W : (1 : Γ) ∈ W := by
      simp only [W, Set.mem_iInter, Set.mem_preimage, map_one, one_apply_eq_self, sub_self,
        Pi.zero_apply, mul_zero]
      intro _ _ _; exact ⟨0, map_zero _⟩
    have hW_sub : W ⊆ (Hmod : Set Γ) := by
      intro g hg v hv
      rw [hM_eq_T] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        have hxT : x ∈ T := hx
        have hcoord : ∀ j : Fin n, ∃ r : R, algebraMap R E r = c₂⁻¹ * (ρ g x - x) j := fun j =>
          Set.mem_iInter.mp (Set.mem_iInter₂.mp hg x hxT) j
        choose r hr using hcoord
        refine ⟨∑ j : Fin n, r j • e j, Submodule.sum_mem _ fun j _ => M.smul_mem _ (he_mem j), ?_⟩
        ext j
        have hj : (ρ g x - x) j = c₂ * algebraMap R E (r j) := by
          rw [hr j, ← mul_assoc, mul_inv_cancel₀ hc₂_ne, one_mul]
        rw [hj, Pi.smul_apply, Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, ← algebraMap_smul E (l ^ 2), ← algebraMap_smul E (r j),
              smul_eq_mul, smul_eq_mul]
          simp [e, c₂]
        · intro k _ hk
          rw [Pi.smul_apply]
          simp [e, Pi.single_eq_of_ne (Ne.symm hk)]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      | zero => exact ⟨0, M.zero_mem, by simp⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨u₁, hu₁, heq1⟩ := ihx
        obtain ⟨u₂, hu₂, heq2⟩ := ihy
        refine ⟨u₁ + u₂, M.add_mem hu₁ hu₂, ?_⟩
        rw [map_add, smul_add, ← heq1, ← heq2]; abel
      | smul r x _ ihx =>
        obtain ⟨u, hu, heq⟩ := ihx
        refine ⟨r • u, M.smul_mem r hu, ?_⟩
        rw [hsmul_ρ, ← smul_sub, heq, smul_comm]
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hnhd : (fun x => g⁻¹ * x) ⁻¹' W ∈ nhds g :=
      (hW_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using h1_W)
    refine Filter.mem_of_superset hnhd fun x hx => ?_
    have hx' : g⁻¹ * x ∈ Hmod := hW_sub hx
    have hmul : g * (g⁻¹ * x) ∈ Hmod := Hmod.mul_mem hg hx'
    simpa [mul_assoc] using hmul
  -- Pick τ χ for each χ ∈ C
  let τ : (P →+ ZMod 2) → (Γ →* Multiplicative (ZMod 2)) := fun χ => (hχ_ex χ).choose
  have hτ_open : ∀ χ, IsOpen ((τ χ).ker : Set Γ) := fun χ => (hχ_ex χ).choose_spec.1
  have hτ_fr : ∀ χ v, τ χ (fr v) = Multiplicative.ofAdd (χ (cl v)) := fun χ v =>
    (hχ_ex χ).choose_spec.2 v
  let H : Subgroup Γ := δ.ker ⊓ Hmod ⊓ ⨅ χ ∈ C, (τ χ).ker
  have hH_norm : H.Normal := by
    have h1 : (δ.ker ⊓ Hmod).Normal := Subgroup.normal_inf_normal δ.ker Hmod
    have h2 : (⨅ χ ∈ C, (τ χ).ker).Normal := by
      refine ⟨fun g hg h => ?_⟩
      simp only [Subgroup.mem_iInf] at hg ⊢
      intro χ hχ
      exact (τ χ).normal_ker.conj_mem g (hg χ hχ) h
    exact Subgroup.normal_inf_normal (δ.ker ⊓ Hmod) (⨅ χ ∈ C, (τ χ).ker)
  have hH_open : IsOpen (H : Set Γ) := by
    have h1 : IsOpen ((δ.ker ⊓ Hmod : Subgroup Γ) : Set Γ) := hδ_open.inter hHmod_open
    have h2 : IsOpen (((⨅ χ ∈ C, (τ χ).ker : Subgroup Γ) : Set Γ)) := by
      have heq : (((⨅ χ ∈ C, (τ χ).ker : Subgroup Γ) : Set Γ)) =
          ⋂ χ ∈ C, ((τ χ).ker : Set Γ) := by
        ext g; simp
      rw [heq]
      exact isOpen_biInter_finset fun χ _ => hτ_open χ
    exact h1.inter h2
  have hH_finidx : H.FiniteIndex := by
    have hcovH : (Set.univ : Set Γ) ⊆ ⋃ γ : Γ, (fun g : Γ => γ⁻¹ * g) ⁻¹' (H : Set Γ) := by
      intro g _; exact Set.mem_iUnion.mpr ⟨g, by simpa using H.one_mem⟩
    have hopenH : ∀ γ : Γ, IsOpen ((fun g : Γ => γ⁻¹ * g) ⁻¹' (H : Set Γ)) := fun γ =>
      hH_open.preimage (continuous_const.mul continuous_id)
    obtain ⟨SH, hSH⟩ := isCompact_univ.elim_finite_subcover _ hopenH hcovH
    have hsurj : Function.Surjective (fun s : SH => (QuotientGroup.mk s.val : Γ ⧸ H)) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg := hSH (Set.mem_univ g)
      rw [Set.mem_iUnion₂] at hg
      obtain ⟨s, hs, hsg⟩ := hg
      refine ⟨⟨s, hs⟩, ?_⟩
      exact (QuotientGroup.eq.mpr hsg)
    have : Finite (Γ ⧸ H) := Finite.of_surjective _ hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨hM_fg, hM_span_E, hM_stab, C, H, hC_iff, hH_norm, hH_finidx, hH_open, ?_, ?_⟩
  · intro g hg
    exact ⟨hg.1.1, hg.1.2⟩
  · intro v
    simp only [H, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_iInf]
    constructor
    · rintro ⟨⟨hδv, hmodv⟩, hτv⟩
      refine ⟨hδv, hmodv, (hC_iff (cl v)).mp fun χ hχ => ?_⟩
      have h1 := hτv χ hχ
      rw [hτ_fr χ v] at h1
      exact Multiplicative.ofAdd.injective h1
    · rintro ⟨hδv, hmodv, hsq⟩
      refine ⟨⟨hδv, hmodv⟩, fun χ hχ => ?_⟩
      rw [hτ_fr χ v, (hC_iff (cl v)).mpr hsq χ hχ]
      rfl

end Conjectures.LanglandsBridges
