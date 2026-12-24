import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.MatrixBernstein
import Conjectures.Erdos.P585.SpectralFoundations

/-!
# Section 4 Equation (4.3): Concentration of Random Quadratic Forms on Spectral Subspaces

Self-contained, fully verified formalization of Equation (4.3) from Section 4 (p. 5) of
Wang and Yu (2026):
1. Greedy proper coloring of bounded-degree dependency graphs (`greedy_coloring_of_maxDegree_le`).
2. Bilinear Dirichlet energy, kernel characterization under `ConditionP` and connectedness,
   and existence of an energy-orthonormal basis on `L_0 = degCenter(L)` of dimension `d ≤ |V|`.
3. Symmetric shift-invariant quadratic forms (`SymQuadForm`), Gram matrices in an energy-orthonormal
   basis, exact Loewner/operator-norm equivalence, and centered PSD variance bounds.
4. Mutual independence preservation under coordinatewise maps (`indep_comp`).
5. Equation (4.3) matrix-Bernstein concentration theorem (`concentration_on_L_43`,
   `concentration_on_L_43_of_conditionP`) and explicit-threshold existence of good outcomes
   (`exists_good_outcome_43`, `exists_good_outcome_43_multi`).
-/

open scoped Matrix MatrixOrder BigOperators

namespace Conjectures.Erdos.P585

/-! ## Section 1: Greedy Coloring of Bounded-Degree Dependency Graphs -/

/-- Any finite simple graph with maximum degree at most `Δ` admits a proper `(Δ + 1)`-coloring. -/
theorem greedy_coloring_of_maxDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v : ι, G.degree v ≤ Δ) :
    ∃ c : ι → Fin (Δ + 1), ∀ u v : ι, G.Adj u v → c u ≠ c v := by
  suffices h : ∀ S : Finset ι,
      ∃ c : ι → Fin (Δ + 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v by
    obtain ⟨c, hc⟩ := h Finset.univ
    exact ⟨c, fun u v huv => hc u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, Nat.succ_pos Δ⟩, fun _ hu => absurd hu (Finset.notMem_empty _)⟩
  | insert a S ha ih =>
    obtain ⟨c, hc⟩ := ih
    let used : Finset (Fin (Δ + 1)) := (S.filter (G.Adj a)).image c
    have hcard : used.card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
      have hsub : S.filter (G.Adj a) ⊆ G.neighborFinset a := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hv).2
      calc used.card ≤ (S.filter (G.Adj a)).card := Finset.card_image_le
        _ ≤ (G.neighborFinset a).card := Finset.card_le_card hsub
        _ = G.degree a := rfl
        _ ≤ Δ := hΔ a
        _ < Δ + 1 := Nat.lt_succ_self Δ
        _ = (Finset.univ : Finset (Fin (Δ + 1))).card := by simp
    obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Function.update c a col, ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | huS <;>
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact absurd huv (G.loopless.irrefl _)
    · have hv_ne : v ≠ u := fun h => ha (h ▸ hvS)
      rw [Function.update_self, Function.update_of_ne hv_ne]
      intro heq
      apply hcol
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, huv⟩, heq.symm⟩
    · have hu_ne : u ≠ v := fun h => ha (h ▸ huS)
      rw [Function.update_of_ne hu_ne, Function.update_self]
      intro heq
      apply hcol
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, huv.symm⟩, heq⟩
    · have hu_ne : u ≠ a := fun h => ha (h ▸ huS)
      have hv_ne : v ≠ a := fun h => ha (h ▸ hvS)
      rw [Function.update_of_ne hu_ne, Function.update_of_ne hv_ne]
      exact hc u huS v hvS huv

/-- Bundled `SimpleGraph.Coloring` form of greedy `(Δ + 1)`-coloring. -/
theorem colorable_of_maxDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v : ι, G.degree v ≤ Δ) :
    G.Colorable (Δ + 1) := by
  obtain ⟨c, hc⟩ := greedy_coloring_of_maxDegree_le G hΔ
  exact ⟨SimpleGraph.Coloring.mk c (fun huv => hc _ _ huv)⟩

/-! ## Section 2: Bilinear Dirichlet Energy and Energy-Orthonormal Basis -/

section EnergySpace

variable {V : Type*} [Fintype V]

/-- Symmetric bilinear Dirichlet energy form associated with `dirichletEnergy H`. -/
noncomputable def dirichletBilin (H : SimpleGraph V) [DecidableRel H.Adj]
    (f g : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) * (g x - g y)

lemma dirichletBilin_self (H : SimpleGraph V) [DecidableRel H.Adj] (f : V → ℝ) :
    dirichletBilin H f f = dirichletEnergy H f := by
  simp only [dirichletBilin, dirichletEnergy, localDirichlet, sq]

lemma dirichletBilin_symm (H : SimpleGraph V) [DecidableRel H.Adj] (f g : V → ℝ) :
    dirichletBilin H f g = dirichletBilin H g f := by
  simp only [dirichletBilin]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

lemma dirichletBilin_add_left (H : SimpleGraph V) [DecidableRel H.Adj] (f₁ f₂ g : V → ℝ) :
    dirichletBilin H (f₁ + f₂) g = dirichletBilin H f₁ g + dirichletBilin H f₂ g := by
  simp only [dirichletBilin, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => by ring

lemma dirichletBilin_smul_left (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) (f g : V → ℝ) :
    dirichletBilin H (r • f) g = r * dirichletBilin H f g := by
  simp only [dirichletBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma dirichletBilin_add_right (H : SimpleGraph V) [DecidableRel H.Adj] (f g₁ g₂ : V → ℝ) :
    dirichletBilin H f (g₁ + g₂) = dirichletBilin H f g₁ + dirichletBilin H f g₂ := by
  rw [dirichletBilin_symm, dirichletBilin_add_left, dirichletBilin_symm H g₁ f,
    dirichletBilin_symm H g₂ f]

lemma dirichletBilin_smul_right (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) (f g : V → ℝ) :
    dirichletBilin H f (r • g) = r * dirichletBilin H f g := by
  rw [dirichletBilin_symm, dirichletBilin_smul_left, dirichletBilin_symm]

lemma dirichletBilin_sum_left {κ : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : Finset κ) (f : κ → V → ℝ) (g : V → ℝ) :
    dirichletBilin H (∑ a ∈ s, f a) g = ∑ a ∈ s, dirichletBilin H (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [dirichletBilin]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dirichletBilin_add_left, ih, Finset.sum_insert ha]

lemma dirichletBilin_sum_right {κ : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : Finset κ) (f : V → ℝ) (g : κ → V → ℝ) :
    dirichletBilin H f (∑ a ∈ s, g a) = ∑ a ∈ s, dirichletBilin H f (g a) := by
  rw [dirichletBilin_symm, dirichletBilin_sum_left]
  refine Finset.sum_congr rfl fun a _ => dirichletBilin_symm H _ _

lemma dirichletBilin_sub_const_left (H : SimpleGraph V) [DecidableRel H.Adj]
    (f g : V → ℝ) (c : ℝ) :
    dirichletBilin H (fun x => f x - c) g = dirichletBilin H f g := by
  simp only [dirichletBilin]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Vanishing Dirichlet energy means `g` is constant across every edge of `H`. -/
lemma dirichletEnergy_eq_zero_iff_adj_eq (H : SimpleGraph V) [DecidableRel H.Adj] (g : V → ℝ) :
    dirichletEnergy H g = 0 ↔ ∀ x y : V, H.Adj x y → g x = g y := by
  constructor
  · intro h0 x y hxy
    have hsum0 : ∑ u : V, localDirichlet H u g = 0 := by
      simp only [dirichletEnergy] at h0
      linarith
    have hux : localDirichlet H x g = 0 := by
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun u _ => localDirichlet_nonneg H u g) |>.mp hsum0
      exact h x (Finset.mem_univ x)
    have hxy' : (g x - g y) ^ 2 = 0 := by
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg (g x - g v)) |>.mp hux
      exact h y ((SimpleGraph.mem_neighborFinset H x y).mpr hxy)
    linarith [sq_eq_zero_iff.mp hxy']
  · intro h
    simp only [dirichletEnergy, localDirichlet]
    have h0 : ∑ x : V, ∑ y ∈ H.neighborFinset x, (g x - g y) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => ?_
      rw [h x y ((SimpleGraph.mem_neighborFinset H x y).mp hy), sub_self, zero_pow two_ne_zero]
    rw [h0, mul_zero]

/-- Under `ConditionP` and positive minimum degree, kernel of `dirichletEnergy` is constants. -/
lemma const_of_dirichletEnergy_eq_zero_of_conditionP (H : SimpleGraph V) [DecidableRel H.Adj]
    {C T : ℝ} (hP : ConditionP H C T) (hdeg : ∀ x : V, 0 < H.degree x)
    {g : V → ℝ} (hg : dirichletEnergy H g = 0) :
    ∃ c : ℝ, ∀ x : V, g x = c := by
  obtain ⟨a, ha⟩ := hP g
  rw [hg, mul_zero] at ha
  have h0 : degNormSq H (fun x => g x - a) = 0 :=
    le_antisymm ha (degNormSq_nonneg H _)
  rw [degNormSq_eq_sum_sq] at h0
  have hall := Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) |>.mp h0
  refine ⟨a, fun x => ?_⟩
  have hx := hall x (Finset.mem_univ x)
  have hd : (H.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg x).ne'
  have hsq : (g x - a) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left hd
  linarith [sq_eq_zero_iff.mp hsq]

/-- On a connected graph, kernel of `dirichletEnergy` is constants. -/
lemma const_of_dirichletEnergy_eq_zero_of_connected (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) {g : V → ℝ} (hg : dirichletEnergy H g = 0) :
    ∃ c : ℝ, ∀ x : V, g x = c := by
  have hadj := (dirichletEnergy_eq_zero_iff_adj_eq H g).mp hg
  obtain ⟨x₀⟩ := hconn.nonempty
  refine ⟨g x₀, fun x => ?_⟩
  obtain ⟨p⟩ := hconn x x₀
  induction p with
  | nil => rfl
  | @cons u v w huv _ ih => exact (hadj u v huv).trans ih

/-- Degree-centering linear projection `f ↦ f - degMean H f`. -/
noncomputable def degCenterLin (H : SimpleGraph V) [DecidableRel H.Adj] :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := f x - degMean H f
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, degMean, mul_add, Finset.sum_add_distrib, add_div]
    ring
  map_smul' r f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, degMean]
    have hsum : ∑ y : V, (H.degree y : ℝ) * (r * f y) =
        r * ∑ y : V, (H.degree y : ℝ) * f y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, mul_div_assoc, mul_sub]

lemma sum_deg_mul_degCenterLin (H : SimpleGraph V) [DecidableRel H.Adj]
    (hvol : 0 < ∑ x : V, (H.degree x : ℝ)) (f : V → ℝ) :
    ∑ x : V, (H.degree x : ℝ) * degCenterLin H f x = 0 := by
  simp only [degCenterLin, LinearMap.coe_mk, AddHom.coe_mk, degMean, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hne : ∑ x : V, (H.degree x : ℝ) ≠ 0 := hvol.ne'
  field_simp
  ring

/-- The degree-centered image `L_0 = degCenterLin H '' L` of a subspace `L`. -/
noncomputable def energySubspace (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ)) : Submodule ℝ (V → ℝ) :=
  L.map (degCenterLin H)

lemma finrank_energySubspace_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ)) :
    Module.finrank ℝ (energySubspace H L) ≤ Fintype.card V := by
  calc Module.finrank ℝ (energySubspace H L)
      ≤ Module.finrank ℝ (V → ℝ) := Submodule.finrank_le _
    _ = Fintype.card V := Module.finrank_pi ℝ

lemma dirichletEnergy_eq_zero_on_energySubspace (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ))
    (hvol : 0 < ∑ x : V, (H.degree x : ℝ))
    (hker : ∀ g : V → ℝ, dirichletEnergy H g = 0 → ∃ c : ℝ, ∀ x : V, g x = c)
    {u : energySubspace H L} (hu : dirichletEnergy H u.1 = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := hker u.1 hu
  obtain ⟨g, _, hg⟩ := u.2
  have hzero : ∑ x : V, (H.degree x : ℝ) * u.1 x = 0 := by
    rw [← hg]
    exact sum_deg_mul_degCenterLin H hvol g
  have hconst_sum : ∑ x : V, (H.degree x : ℝ) * u.1 x =
      (∑ x : V, (H.degree x : ℝ)) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by rw [hc x]
  rw [hconst_sum] at hzero
  have hc0 : c = 0 := (mul_eq_zero.mp hzero).resolve_left hvol.ne'
  apply Subtype.ext
  ext x
  rw [hc x, hc0]
  rfl

private noncomputable def EnergyWrap (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ)) : Type _ :=
  energySubspace H L

/-- Existence of an energy-orthonormal basis `e : Fin d → V → ℝ` (`d ≤ |V|`) for `L_0 = degCenter(L)`. -/
theorem exists_energy_orthonormal_basis
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : Submodule ℝ (V → ℝ))
    (hvol : 0 < ∑ x : V, (H.degree x : ℝ))
    (hker : ∀ g : V → ℝ, dirichletEnergy H g = 0 → ∃ c : ℝ, ∀ x : V, g x = c) :
    ∃ (d : ℕ) (e : Fin d → V → ℝ),
      d ≤ Fintype.card V ∧
      (∀ a : Fin d, e a ∈ energySubspace H L) ∧
      (∀ a b : Fin d, dirichletBilin H (e a) (e b) = if a = b then 1 else 0) ∧
      (∀ g ∈ L, ∃ (c : Fin d → ℝ) (const : ℝ),
        (∀ x : V, g x = (∑ a : Fin d, c a * e a x) + const) ∧
        dirichletEnergy H g = ∑ a : Fin d, (c a) ^ 2) ∧
      (∀ c : Fin d → ℝ, ∃ (g : V → ℝ) (_ : g ∈ L) (const : ℝ),
        (∀ x : V, g x = (∑ a : Fin d, c a * e a x) + const) ∧
        dirichletEnergy H g = ∑ a : Fin d, (c a) ^ 2) := by
  let _ : AddCommGroup (EnergyWrap H L) := (inferInstance : AddCommGroup (energySubspace H L))
  let _ : Module ℝ (EnergyWrap H L) := (inferInstance : Module ℝ (energySubspace H L))
  let eEquiv : EnergyWrap H L ≃ₗ[ℝ] energySubspace H L :=
    { toFun := id
      invFun := id
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  let _ : FiniteDimensional ℝ (EnergyWrap H L) := eEquiv.symm.finiteDimensional
  let core : InnerProductSpace.Core ℝ (EnergyWrap H L) :=
    { inner u v := dirichletBilin H (eEquiv u).1 (eEquiv v).1
      conj_inner_symm u v := by simpa using dirichletBilin_symm H (eEquiv v).1 (eEquiv u).1
      re_inner_nonneg u := by
        simpa [dirichletBilin_self] using dirichletEnergy_nonneg H (eEquiv u).1
      definite u hu := by
        apply eEquiv.injective
        exact dirichletEnergy_eq_zero_on_energySubspace H L hvol hker
          (by simpa [dirichletBilin_self] using hu), add_left u₁ u₂ v :=
        dirichletBilin_add_left H (eEquiv u₁).1 (eEquiv u₂).1 (eEquiv v).1
      smul_left u v r := dirichletBilin_smul_left H r (eEquiv u).1 (eEquiv v).1 }
  let _ : NormedAddCommGroup (EnergyWrap H L) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (EnergyWrap H L) := InnerProductSpace.ofCore core.toCore
  let d : ℕ := Module.finrank ℝ (EnergyWrap H L)
  have hd_le : d ≤ Fintype.card V := by
    have heq : d = Module.finrank ℝ (energySubspace H L) := eEquiv.finrank_eq
    rw [heq]
    exact finrank_energySubspace_le H L
  let b : OrthonormalBasis (Fin d) ℝ (EnergyWrap H L) :=
    stdOrthonormalBasis ℝ (EnergyWrap H L)
  let e : Fin d → V → ℝ := fun a => (eEquiv (b a)).1
  have horth : ∀ a a' : Fin d, dirichletBilin H (e a) (e a') = if a = a' then 1 else 0 := by
    intro a a'
    exact orthonormal_iff_ite.mp b.orthonormal a a'
  have henergy_lin : ∀ c : Fin d → ℝ,
      dirichletEnergy H (∑ a : Fin d, c a • e a) = ∑ a : Fin d, (c a) ^ 2 := by
    intro c
    rw [← dirichletBilin_self, dirichletBilin_sum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dirichletBilin_sum_right]
    rw [Finset.sum_eq_single a]
    · rw [dirichletBilin_smul_left, dirichletBilin_smul_right, horth a a]
      simp only [↓reduceIte, mul_one, sq]
    · intro a' _ ha'
      rw [dirichletBilin_smul_left, dirichletBilin_smul_right, horth a a']
      simp only [Ne.symm ha', ↓reduceIte, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  refine ⟨d, e, hd_le, fun a => (eEquiv (b a)).2, horth, ?_, ?_⟩
  · intro g hg
    let u : EnergyWrap H L := eEquiv.symm ⟨degCenterLin H g, Submodule.mem_map_of_mem hg⟩
    let c : Fin d → ℝ := fun a => b.repr u a
    have hu_eq : u = ∑ a : Fin d, c a • b a := (b.sum_repr u).symm
    have hval : degCenterLin H g = ∑ a : Fin d, c a • e a := by
      have h1 := congrArg (fun z : EnergyWrap H L => (eEquiv z).1) hu_eq
      simp only [u, LinearEquiv.apply_symm_apply, map_sum, map_smul, Submodule.coe_sum,
        Submodule.coe_smul_of_tower] at h1
      exact h1
    refine ⟨c, degMean H g, ?_, ?_⟩
    · intro x
      have hx := congr_fun hval x
      simp only [degCenterLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hx
      linarith
    · rw [← dirichletEnergy_sub_const H g (degMean H g)]
      change dirichletEnergy H (degCenterLin H g) = _
      rw [hval, henergy_lin c]
  · intro c
    let u : energySubspace H L := eEquiv (∑ a : Fin d, c a • b a)
    obtain ⟨g, hg, hgu⟩ := u.2
    have hval : degCenterLin H g = ∑ a : Fin d, c a • e a := by
      have hu1 : u.1 = ∑ a : Fin d, c a • e a := by
        simp only [u, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, e]
      exact hgu.trans hu1
    refine ⟨g, hg, degMean H g, ?_, ?_⟩
    · intro x
      have hx := congr_fun hval x
      simp only [degCenterLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hx
      linarith
    · rw [← dirichletEnergy_sub_const H g (degMean H g)]
      change dirichletEnergy H (degCenterLin H g) = _
      rw [hval, henergy_lin c]

end EnergySpace

/-! ## Section 3: Symmetric Quadratic Forms and Gram Matrices -/

/-- A symmetric quadratic form on `V → ℝ`, represented by its symmetric bilinear polar form. -/
structure SymQuadForm (V : Type*) where
  bilin : (V → ℝ) → (V → ℝ) → ℝ
  symm : ∀ f g, bilin f g = bilin g f
  map_add_left : ∀ f₁ f₂ g, bilin (f₁ + f₂) g = bilin f₁ g + bilin f₂ g
  map_smul_left : ∀ (r : ℝ) f g, bilin (r • f) g = r * bilin f g

namespace SymQuadForm

variable {V : Type*}

/-- Quadratic evaluation `Q(g) = bilin g g`. -/
def eval (Q : SymQuadForm V) (g : V → ℝ) : ℝ := Q.bilin g g

/-- Shift invariance of a quadratic form: `Q(g + c) = Q(g)` for all constants `c`. -/
def IsShiftInv (Q : SymQuadForm V) : Prop :=
  ∀ (g : V → ℝ) (c : ℝ), Q.eval (fun v => g v + c) = Q.eval g

lemma map_add_right (Q : SymQuadForm V) (f g₁ g₂ : V → ℝ) :
    Q.bilin f (g₁ + g₂) = Q.bilin f g₁ + Q.bilin f g₂ := by
  rw [Q.symm, Q.map_add_left, Q.symm g₁ f, Q.symm g₂ f]

lemma map_smul_right (Q : SymQuadForm V) (r : ℝ) (f g : V → ℝ) :
    Q.bilin f (r • g) = r * Q.bilin f g := by
  rw [Q.symm, Q.map_smul_left, Q.symm]

lemma zero_left (Q : SymQuadForm V) (g : V → ℝ) : Q.bilin 0 g = 0 := by
  have h := Q.map_smul_left 0 0 g
  simpa using h

lemma zero_right (Q : SymQuadForm V) (f : V → ℝ) : Q.bilin f 0 = 0 := by
  rw [Q.symm, Q.zero_left]

lemma sum_left {κ : Type*} (Q : SymQuadForm V) (s : Finset κ) (f : κ → V → ℝ) (g : V → ℝ) :
    Q.bilin (∑ a ∈ s, f a) g = ∑ a ∈ s, Q.bilin (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q.zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Q.map_add_left, ih, Finset.sum_insert ha]

lemma sum_right {κ : Type*} (Q : SymQuadForm V) (s : Finset κ) (f : V → ℝ) (g : κ → V → ℝ) :
    Q.bilin f (∑ a ∈ s, g a) = ∑ a ∈ s, Q.bilin f (g a) := by
  rw [Q.symm, Q.sum_left]
  refine Finset.sum_congr rfl fun a _ => Q.symm _ _

/-- Construct a `SymQuadForm` from a Mathlib `QuadraticMap ℝ (V → ℝ) ℝ`. -/
noncomputable def ofQuadraticMap (Q : QuadraticMap ℝ (V → ℝ) ℝ) : SymQuadForm V where
  bilin f g := (1 / 2 : ℝ) * QuadraticMap.polarBilin Q f g
  symm f g := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_comm]
  map_add_left f₁ f₂ g := by simp [mul_add]
  map_smul_left r f g := by simp [mul_left_comm]

lemma ofQuadraticMap_eval (Q : QuadraticMap ℝ (V → ℝ) ℝ) (g : V → ℝ) :
    (ofQuadraticMap Q).eval g = Q g := by
  simp only [eval, ofQuadraticMap, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self]
  ring

/-- Construct a shift-invariant `SymQuadForm` from edge weights `∑_{x,y} a(x,y)(g x - g y)^2`. -/
def ofEdgeWeights [Fintype V] (a : V → V → ℝ) : SymQuadForm V where
  bilin f g := ∑ x : V, ∑ y : V, a x y * (f x - f y) * (g x - g y)
  symm f g := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  map_add_left f₁ f₂ g := by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  map_smul_left r f g := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

lemma ofEdgeWeights_isShiftInv [Fintype V] (a : V → V → ℝ) :
    (ofEdgeWeights a).IsShiftInv := by
  intro g c
  simp only [eval, ofEdgeWeights]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Gram matrix of `Q` with respect to a family of basis vectors `e : Fin d → V → ℝ`. -/
def gramMatrix (Q : SymQuadForm V) {d : ℕ} (e : Fin d → V → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => Q.bilin (e a) (e b)

lemma gramMatrix_isHermitian (Q : SymQuadForm V) {d : ℕ} (e : Fin d → V → ℝ) :
    (Q.gramMatrix e).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix, Matrix.of_apply]
  exact Q.symm (e b) (e a)

lemma eval_eq_dotProduct_gramMatrix {Q : SymQuadForm V} (hQ : Q.IsShiftInv)
    {d : ℕ} (e : Fin d → V → ℝ) (g : V → ℝ) (c : Fin d → ℝ) (const : ℝ)
    (hg : ∀ x : V, g x = (∑ a : Fin d, c a * e a x) + const) :
    Q.eval g = c ⬝ᵥ (Q.gramMatrix e *ᵥ c) := by
  have hg' : g = fun x => (∑ a : Fin d, c a • e a) x + const := by
    ext x
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hg x
  rw [hg', hQ (∑ a : Fin d, c a • e a) const]
  simp only [eval, Q.sum_left, dotProduct, Matrix.mulVec, gramMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Q.sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Q.map_smul_left, Q.map_smul_right]
  ring

end SymQuadForm

section OperatorNormEquiv

open scoped Matrix.Norms.L2Operator

/-- On a subspace `L` with energy-orthonormal basis `e : Fin d → V → ℝ`, uniform relative
approximation `|Q(g) - Q'(g)| ≤ ε * E(g)` on `L` is equivalent to `‖A_Q - A_{Q'}‖_2 ≤ ε`. -/
theorem gramMatrix_sub_l2_opNorm_le_iff
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ))
    {d : ℕ} (e : Fin d → V → ℝ)
    (hdecomp : ∀ g ∈ L, ∃ (c : Fin d → ℝ) (const : ℝ),
      (∀ x : V, g x = (∑ a : Fin d, c a * e a x) + const) ∧
      dirichletEnergy H g = ∑ a : Fin d, (c a) ^ 2)
    (hcompose : ∀ c : Fin d → ℝ, ∃ (g : V → ℝ) (_ : g ∈ L) (const : ℝ),
      (∀ x : V, g x = (∑ a : Fin d, c a * e a x) + const) ∧
      dirichletEnergy H g = ∑ a : Fin d, (c a) ^ 2)
    {Q Q' : SymQuadForm V} (hQ : Q.IsShiftInv) (hQ' : Q'.IsShiftInv)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ g ∈ L, |Q.eval g - Q'.eval g| ≤ ε * dirichletEnergy H g) ↔
      ‖Q.gramMatrix e - Q'.gramMatrix e‖ ≤ ε := by
  have hD : (Q.gramMatrix e - Q'.gramMatrix e).IsHermitian :=
    (Q.gramMatrix_isHermitian e).sub (Q'.gramMatrix_isHermitian e)
  rw [MatrixBernstein.l2_opNorm_le_iff_loewner hD hε]
  have hdot_one : ∀ c : Fin d → ℝ,
      c ⬝ᵥ ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ c) = ε * ∑ a : Fin d, (c a) ^ 2 := by
    intro c
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, sq]
    refine Finset.sum_congr rfl fun a _ => by ring
  constructor
  · intro h
    have hquad : ∀ c : Fin d → ℝ,
        |c ⬝ᵥ (Q.gramMatrix e *ᵥ c) - c ⬝ᵥ (Q'.gramMatrix e *ᵥ c)| ≤
          ε * ∑ a : Fin d, (c a) ^ 2 := by
      intro c
      obtain ⟨g, hgL, const, hg_eq, hg_en⟩ := hcompose c
      have h1 := SymQuadForm.eval_eq_dotProduct_gramMatrix hQ e g c const hg_eq
      have h2 := SymQuadForm.eval_eq_dotProduct_gramMatrix hQ' e g c const hg_eq
      rw [← h1, ← h2, ← hg_en]
      exact h g hgL
    constructor
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hD.sub (MatrixBernstein.isHermitian_smul_real ε Matrix.isHermitian_one).neg,
        fun c => ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub,
        dotProduct_neg, hdot_one]
      linarith [(abs_le.mp (hquad c)).1]
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(MatrixBernstein.isHermitian_smul_real ε Matrix.isHermitian_one).sub hD,
        fun c => ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hdot_one]
      linarith [(abs_le.mp (hquad c)).2]
  · rintro ⟨hlo, hhi⟩ g hgL
    obtain ⟨c, const, hg_eq, hg_en⟩ := hdecomp g hgL
    have h1 := SymQuadForm.eval_eq_dotProduct_gramMatrix hQ e g c const hg_eq
    have h2 := SymQuadForm.eval_eq_dotProduct_gramMatrix hQ' e g c const hg_eq
    have hlo_c := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg c
    have hhi_c := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg c
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub,
      dotProduct_neg, hdot_one, ← hg_en] at hlo_c hhi_c
    rw [h1, h2, abs_le]
    constructor <;> linarith

end OperatorNormEquiv

/-! ## Section 4: Mutual Independence Composition & Centered PSD Matrix Variance -/

open Classical in
/-- Mutual independence on a finite weighted probability space is preserved under
coordinatewise functions. -/
lemma indep_comp {Ω α β : Type*} [Fintype Ω] {m : ℕ}
    {w : Ω → ℝ} {Z : Fin m → Ω → α}
    (hindep : ∀ u : Fin m → α,
      (Finset.univ.filter (fun ω : Ω => ∀ k, Z k ω = u k)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => Z k ω = u k)).sum w)
    (f : Fin m → α → β) :
    ∀ v : Fin m → β,
      (Finset.univ.filter (fun ω : Ω => ∀ k, f k (Z k ω) = v k)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => f k (Z k ω) = v k)).sum w := by
  classical
  intro v
  let U : Fin m → Finset α := fun k => (Finset.univ.image (Z k)).filter (fun a => f k a = v k)
  let s₀ : Finset Ω := Finset.univ.filter (fun ω : Ω => ∀ k, f k (Z k ω) = v k)
  have hmaps : ∀ ω ∈ s₀, (fun k => Z k ω) ∈ Fintype.piFinset U := by
    intro ω hω
    rw [Fintype.mem_piFinset]
    intro k
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem (Z k) (Finset.mem_univ ω), (Finset.mem_filter.mp hω).2 k⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := s₀) (t := Fintype.piFinset U)
    (g := fun ω k => Z k ω) (f := w) hmaps
  rw [← hfib]
  have hterm : ∀ u ∈ Fintype.piFinset U,
      (s₀.filter (fun ω => (fun k => Z k ω) = u)).sum w =
        ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => Z k ω = u k)).sum w := by
    intro u hu
    have hfilt : s₀.filter (fun ω => (fun k => Z k ω) = u) =
        Finset.univ.filter (fun ω : Ω => ∀ k, Z k ω = u k) := by
      ext ω
      simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨fun k => ?_, h⟩
        rw [h k]
        exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu) k)).2
    rw [hfilt, hindep u]
  rw [Finset.sum_congr rfl hterm]
  have hprod_sum :
      ∑ u ∈ Fintype.piFinset U,
          ∏ k : Fin m, (Finset.univ.filter (fun ω : Ω => Z k ω = u k)).sum w =
      ∏ k : Fin m, ∑ a ∈ U k, (Finset.univ.filter (fun ω : Ω => Z k ω = a)).sum w := by
    symm
    exact Finset.prod_univ_sum U (fun k a => (Finset.univ.filter (fun ω : Ω => Z k ω = a)).sum w)
  have hmarg : ∀ k : Fin m,
      ∑ a ∈ U k, (Finset.univ.filter (fun ω : Ω => Z k ω = a)).sum w =
        (Finset.univ.filter (fun ω : Ω => f k (Z k ω) = v k)).sum w := by
    intro k
    let sk : Finset Ω := Finset.univ.filter (fun ω : Ω => f k (Z k ω) = v k)
    have hmk : ∀ ω ∈ sk, Z k ω ∈ U k := fun ω hω =>
      Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem (Z k) (Finset.mem_univ ω), (Finset.mem_filter.mp hω).2⟩
    have hfk := Finset.sum_fiberwise_of_maps_to (s := sk) (t := U k) (g := Z k) (f := w) hmk
    rw [← hfk]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext ω
    simp only [sk, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨by rw [h]; exact (Finset.mem_filter.mp ha).2, h⟩
    · intro h; exact h.2
  rw [hprod_sum]
  exact Finset.prod_congr rfl fun k _ => hmarg k

section VarianceHelpers

/-- For a real symmetric PSD matrix `0 ≤ A ≤ M • 1`, we have `A * A ≤ M • A`. -/
lemma sq_le_smul_of_posSemidef_le_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA0 : A.PosSemidef) {M : ℝ} (hAM : A ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    A * A ≤ M • A := by
  have hA := hA0.isHermitian
  have hAA : A * A = cfc (fun x : ℝ => x ^ 2) A := by
    apply MatrixBernstein.eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
    intro j
    have hAj := hA.mulVec_eigenvectorBasis j
    rw [← Matrix.mulVec_mulVec, hAj, Matrix.mulVec_smul, hAj, smul_smul, ← sq,
      MatrixBernstein.cfc_mulVec_eigenvectorBasis hA]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hMA : M • A = cfc (fun x => M * x) A := by
    apply MatrixBernstein.eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
    intro j
    have hAj := hA.mulVec_eigenvectorBasis j
    rw [Matrix.smul_mulVec, hAj, smul_smul, MatrixBernstein.cfc_mulVec_eigenvectorBasis hA]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hAA, hMA]
  refine MatrixBernstein.cfc_le_cfc_of_eig hA fun i => ?_
  have hlo : 0 ≤ hA.eigenvalues i := hA0.eigenvalues_nonneg i
  have hhi : hA.eigenvalues i ≤ M :=
    (MatrixBernstein.le_smul_one_iff_eigenvalues hA M).mp hAM i
  nlinarith

/-- Centered PSD random matrix bounds: if `0 ≤ A ω ≤ M • 1` on a finite probability space `(Ω, w)`
and `μ = E[A]`, `Y ω = A ω - μ`, then `E[Y] = 0`, `-M • 1 ≤ Y ω ≤ M • 1`, and `E[Y^2] ≤ M • μ`. -/
lemma centered_psd_matrix_bounds {d : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA0 : ∀ ω, (A ω).PosSemidef)
    {M : ℝ} (hAM : ∀ ω, A ω ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    let μ := ∑ ω : Ω, w ω • A ω
    let Y := fun ω => A ω - μ
    μ.PosSemidef ∧
    (∀ ω, (Y ω).IsHermitian) ∧
    (∑ ω : Ω, w ω • Y ω = 0) ∧
    (∀ ω, -(M • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ Y ω) ∧
    (∀ ω, Y ω ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (∑ ω : Ω, w ω • (Y ω * Y ω) ≤ M • μ) := by
  intro μ Y
  have hμ0 : μ.PosSemidef := Matrix.posSemidef_sum _ fun ω _ => (hA0 ω).smul (hw ω)
  have hμM : μ ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff]
    have hsub : M • (1 : Matrix (Fin d) (Fin d) ℝ) - μ =
        ∑ ω : Ω, w ω • (M • (1 : Matrix (Fin d) (Fin d) ℝ) - A ω) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, μ]
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun ω _ => (Matrix.le_iff.mp (hAM ω)).smul (hw ω)
  have hY_herm : ∀ ω, (Y ω).IsHermitian := fun ω =>
    (hA0 ω).isHermitian.sub hμ0.isHermitian
  have hY_mean : ∑ ω : Ω, w ω • Y ω = 0 := by
    simp only [Y, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, μ, sub_self]
  have hY_lo : ∀ ω, -(M • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ Y ω := by
    intro ω
    rw [Matrix.le_iff]
    have h1 : Y ω - (-(M • (1 : Matrix (Fin d) (Fin d) ℝ))) =
        A ω + (M • (1 : Matrix (Fin d) (Fin d) ℝ) - μ) := by simp only [Y]; abel
    rw [h1]
    exact (hA0 ω).add (Matrix.le_iff.mp hμM)
  have hY_hi : ∀ ω, Y ω ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro ω
    rw [Matrix.le_iff]
    have h1 : M • (1 : Matrix (Fin d) (Fin d) ℝ) - Y ω =
        (M • (1 : Matrix (Fin d) (Fin d) ℝ) - A ω) + μ := by simp only [Y]; abel
    rw [h1]
    exact (Matrix.le_iff.mp (hAM ω)).add hμ0
  have hY_var : ∑ ω : Ω, w ω • (Y ω * Y ω) ≤ M • μ := by
    have hexp : ∑ ω : Ω, w ω • (Y ω * Y ω) = (∑ ω : Ω, w ω • (A ω * A ω)) - μ * μ := by
      have hpt : ∀ ω, w ω • (Y ω * Y ω) =
          w ω • (A ω * A ω) - w ω • (A ω * μ) - w ω • (μ * A ω) + w ω • (μ * μ) := by
        intro ω
        simp only [Y, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
        abel
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ ω : Ω, w ω • (A ω * μ) = μ * μ := by
        have : ∑ ω : Ω, w ω • (A ω * μ) = (∑ ω : Ω, w ω • A ω) * μ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => (Matrix.smul_mul _ _ _).symm
        exact this
      have h2 : ∑ ω : Ω, w ω • (μ * A ω) = μ * μ := by
        have : ∑ ω : Ω, w ω • (μ * A ω) = μ * (∑ ω : Ω, w ω • A ω) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => (Matrix.mul_smul _ _ _).symm
        exact this
      have h3 : ∑ ω : Ω, w ω • (μ * μ) = μ * μ := by
        rw [← Finset.sum_smul, hw1, one_smul]
      rw [h1, h2, h3]
      abel
    have hle1 : ∑ ω : Ω, w ω • (Y ω * Y ω) ≤ ∑ ω : Ω, w ω • (A ω * A ω) := by
      rw [hexp, Matrix.le_iff]
      have hsub : (∑ ω : Ω, w ω • (A ω * A ω)) - ((∑ ω : Ω, w ω • (A ω * A ω)) - μ * μ) =
          μ * μ := by abel
      rw [hsub]
      have hμt : μᵀ = μ := by simpa using hμ0.isHermitian.eq
      simpa [hμt] using Matrix.posSemidef_conjTranspose_mul_self μ
    have hle2 : ∑ ω : Ω, w ω • (A ω * A ω) ≤ M • μ := by
      rw [Matrix.le_iff]
      have hsub : M • μ - ∑ ω : Ω, w ω • (A ω * A ω) =
          ∑ ω : Ω, w ω • (M • A ω - A ω * A ω) := by
        simp only [μ, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
        refine congrArg (· - _) (Finset.sum_congr rfl fun ω _ => smul_comm _ _ _)
      rw [hsub]
      refine Matrix.posSemidef_sum _ fun ω _ => ?_
      exact (Matrix.le_iff.mp (sq_le_smul_of_posSemidef_le_smul_one (hA0 ω) (hAM ω))).smul (hw ω)
    exact le_trans hle1 hle2
  exact ⟨hμ0, hY_herm, hY_mean, hY_lo, hY_hi, hY_var⟩

/-- Weighted union bound for finite indexed unions of finsets. -/
lemma sum_biUnion_le_sum_sum {Ω κ : Type*} [DecidableEq Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (s : Finset κ) (f : κ → Finset Ω) :
    (s.biUnion f).sum w ≤ ∑ c ∈ s, (f c).sum w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := w)
    have h2 : 0 ≤ (f a ∩ s.biUnion f).sum w := Finset.sum_nonneg fun ω _ => hw ω
    linarith

end VarianceHelpers

/-! ## Section 5: Equation (4.3) Concentration Theorem on Spectral Subspaces -/

open Classical in
/-- **Equation (4.3) Main Concentration Theorem**:
For a family of shift-invariant nonnegative random quadratic forms `X : ι → Ω → SymQuadForm V`
partitioned into `C_cls` classes (`cls : ι → Fin C_cls`) that are mutually independent within each
class, with per-term energy bound `M` and total expected energy bound `C_mean` on `L`:
`Pr(∃ g ∈ L, |∑ j (X j ω g - E[X j · g])| > ε * E(g)) ≤ 2 C_cls |V| exp(-(ε/C_cls)^2 / (2(M C_mean + M (ε/C_cls)/3)))`. -/
theorem concentration_on_L_43
    {V ι Ω : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ))
    (hvol : 0 < ∑ x : V, (H.degree x : ℝ))
    (hker : ∀ g : V → ℝ, dirichletEnergy H g = 0 → ∃ c : ℝ, ∀ x : V, g x = c)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    (X : ι → Ω → SymQuadForm V)
    (hshift : ∀ j ω, (X j ω).IsShiftInv)
    (hnonneg : ∀ j ω, ∀ g ∈ L, 0 ≤ (X j ω).eval g)
    {C_cls : ℕ} (hC_cls : 0 < C_cls) (cls : ι → Fin C_cls)
    (hindep : ∀ c : Fin C_cls,
      let S := Finset.univ.filter (fun j : ι => cls j = c)
      ∀ v : S → SymQuadForm V,
        (Finset.univ.filter (fun ω : Ω => ∀ j : S, X j.1 ω = v j)).sum w =
          ∏ j : S, (Finset.univ.filter (fun ω : Ω => X j.1 ω = v j)).sum w)
    {M C_mean ε : ℝ} (hM : 0 < M) (hC_mean : 0 ≤ C_mean) (hε : 0 < ε)
    (hbound : ∀ j ω, ∀ g ∈ L, (X j ω).eval g ≤ M * dirichletEnergy H g)
    (hmean : ∀ g ∈ L, ∑ j : ι, ∑ ω : Ω, w ω * (X j ω).eval g ≤ C_mean * dirichletEnergy H g) :
    (Finset.univ.filter (fun ω : Ω =>
      ∃ g ∈ L, ε * dirichletEnergy H g <
        |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|)).sum w ≤
      2 * (C_cls : ℝ) * (Fintype.card V : ℝ) *
        Real.exp (- (ε / (C_cls : ℝ)) ^ 2 /
          (2 * (M * C_mean + M * (ε / (C_cls : ℝ)) / 3))) := by
  classical
  obtain ⟨d, e, hd_le, _, _, hdecomp, hcompose⟩ :=
    exists_energy_orthonormal_basis H L hvol hker
  have hRHS_nonneg : 0 ≤ 2 * (C_cls : ℝ) * (Fintype.card V : ℝ) *
      Real.exp (- (ε / (C_cls : ℝ)) ^ 2 /
        (2 * (M * C_mean + M * (ε / (C_cls : ℝ)) / 3))) := by
    positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · -- Degenerate case `d = 0`: every `g ∈ L` is constant, so all evaluations and energies vanish.
    have hempty : Finset.univ.filter (fun ω : Ω =>
        ∃ g ∈ L, ε * dirichletEnergy H g <
          |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _
      push Not
      intro g hg
      obtain ⟨c, const, hg_eq, hg_en⟩ := hdecomp g hg
      have h0 : ∀ j ω', (X j ω').eval g = 0 := by
        intro j ω'
        have h1 := SymQuadForm.eval_eq_dotProduct_gramMatrix (hshift j ω') e g c const hg_eq
        simpa using h1
      simp [h0, hg_en]
    rw [hempty, Finset.sum_empty]
    exact hRHS_nonneg
  · -- Non-degenerate case `0 < d`: apply `MatrixBernstein.tropp_matrix_bernstein_norm` per class.
    have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    let A : ι → Ω → Matrix (Fin d) (Fin d) ℝ := fun j ω => (X j ω).gramMatrix e
    let μ : ι → Matrix (Fin d) (Fin d) ℝ := fun j => ∑ ω : Ω, w ω • A j ω
    let Y : ι → Ω → Matrix (Fin d) (Fin d) ℝ := fun j ω => A j ω - μ j
    have hA_psd : ∀ j ω, (A j ω).PosSemidef := by
      intro j ω
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨SymQuadForm.gramMatrix_isHermitian (X j ω) e, fun c => ?_⟩
      obtain ⟨g, hgL, const, hg_eq, _⟩ := hcompose c
      have heval := SymQuadForm.eval_eq_dotProduct_gramMatrix (hshift j ω) e g c const hg_eq
      simp only [star_trivial]
      rw [← heval]
      exact hnonneg j ω g hgL
    have hA_le : ∀ j ω, A j ω ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      intro j ω
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(MatrixBernstein.isHermitian_smul_real M Matrix.isHermitian_one).sub
        (SymQuadForm.gramMatrix_isHermitian (X j ω) e), fun c => ?_⟩
      obtain ⟨g, hgL, const, hg_eq, hg_en⟩ := hcompose c
      have heval := SymQuadForm.eval_eq_dotProduct_gramMatrix (hshift j ω) e g c const hg_eq
      have hdot1 : c ⬝ᵥ ((M • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ c) =
          M * ∑ a : Fin d, (c a) ^ 2 := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, sq]
        refine Finset.sum_congr rfl fun a _ => by ring
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hdot1, ← hg_en]
      have heval' : c ⬝ᵥ (A j ω *ᵥ c) = (X j ω).eval g := heval.symm
      rw [heval']
      linarith [hbound j ω g hgL]
    have hcenter := fun j => centered_psd_matrix_bounds hw hw1 (hA_psd j) (hA_le j)
    have hμ_psd : ∀ j, (μ j).PosSemidef := fun j => (hcenter j).1
    have hY_herm : ∀ j ω, (Y j ω).IsHermitian := fun j => (hcenter j).2.1
    have hY_mean : ∀ j, ∑ ω : Ω, w ω • Y j ω = 0 := fun j => (hcenter j).2.2.1
    have hY_lo : ∀ j ω, -(M • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ Y j ω :=
      fun j => (hcenter j).2.2.2.1
    have hY_hi : ∀ j ω, Y j ω ≤ M • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      fun j => (hcenter j).2.2.2.2.1
    have hY_var : ∀ j, ∑ ω : Ω, w ω • (Y j ω * Y j ω) ≤ M • μ j :=
      fun j => (hcenter j).2.2.2.2.2
    have hsum_μ_le : ∑ j : ι, μ j ≤ C_mean • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(MatrixBernstein.isHermitian_smul_real C_mean Matrix.isHermitian_one).sub
        (MatrixBernstein.isHermitian_finset_sum _ fun j _ => (hμ_psd j).isHermitian), fun c => ?_⟩
      obtain ⟨g, hgL, const, hg_eq, hg_en⟩ := hcompose c
      have hdot1 : c ⬝ᵥ ((C_mean • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ c) =
          C_mean * dirichletEnergy H g := by
        rw [hg_en]
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, sq]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hdot2 : c ⬝ᵥ ((∑ j : ι, μ j) *ᵥ c) = ∑ j : ι, ∑ ω : Ω, w ω * (X j ω).eval g := by
        simp only [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [μ, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [SymQuadForm.eval_eq_dotProduct_gramMatrix (hshift j ω) e g c const hg_eq]
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hdot1, hdot2]
      linarith [hmean g hgL]
    -- Per-class Matrix Bernstein bound (via pure two-sided Loewner formulation).
    have hC_pos : (0 : ℝ) < (C_cls : ℝ) := Nat.cast_pos.mpr hC_cls
    set t_cls : ℝ := ε / (C_cls : ℝ)
    have ht_cls : 0 < t_cls := div_pos hε hC_pos
    let S : Fin C_cls → Finset ι := fun c => Finset.univ.filter (fun j : ι => cls j = c)
    have hSc_herm : ∀ (c : Fin C_cls) (ω : Ω), (∑ j ∈ S c, Y j ω).IsHermitian := fun c ω =>
      MatrixBernstein.isHermitian_finset_sum _ fun j _ => hY_herm j ω
    let badClass : Fin C_cls → Finset Ω := fun c =>
      Finset.univ.filter (fun ω : Ω =>
        t_cls ≤ MatrixBernstein.maxEig (∑ j ∈ S c, Y j ω) (hSc_herm c ω) ∨
        t_cls ≤ MatrixBernstein.maxEig (-(∑ j ∈ S c, Y j ω)) (hSc_herm c ω).neg)
    have hclass_bound : ∀ c : Fin C_cls,
        (badClass c).sum w ≤
          2 * (d : ℝ) *
            Real.exp (- t_cls ^ 2 / (2 * (M * C_mean + M * t_cls / 3))) := by
      intro c
      let eS : Fin (S c).card ≃ {j // j ∈ S c} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (S c))).symm
      let Zc : Fin (S c).card → Ω → SymQuadForm V := fun k ω => X (eS k).1 ω
      let Yc : Fin (S c).card → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω => Y (eS k).1 ω
      have hZc_indep : ∀ u : Fin (S c).card → SymQuadForm V,
          (Finset.univ.filter (fun ω : Ω => ∀ k, Zc k ω = u k)).sum w =
            ∏ k : Fin (S c).card, (Finset.univ.filter (fun ω : Ω => Zc k ω = u k)).sum w := by
        intro u
        have h1 := hindep c (fun j => u (eS.symm j))
        have hL : (Finset.univ.filter (fun ω : Ω => ∀ k, Zc k ω = u k)).sum w =
            (Finset.univ.filter (fun ω : Ω => ∀ j : S c, X j.1 ω = u (eS.symm j))).sum w := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Zc]
          constructor
          · intro h j; simpa using h (eS.symm j)
          · intro h k; simpa using h (eS k)
        refine hL.trans (h1.trans ?_)
        symm
        refine Fintype.prod_equiv eS _ _ fun k => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω
        simp [Zc]
      have hYc_indep : ∀ v : Fin (S c).card → Matrix (Fin d) (Fin d) ℝ,
          (Finset.univ.filter (fun ω : Ω => ∀ k, Yc k ω = v k)).sum w =
            ∏ k : Fin (S c).card, (Finset.univ.filter (fun ω : Ω => Yc k ω = v k)).sum w := by
        intro v
        have h := indep_comp hZc_indep (fun k Q => Q.gramMatrix e - μ (eS k).1) v
        refine (Finset.sum_congr ?_ fun _ _ => rfl).trans
          (h.trans (Finset.prod_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl))
        · ext ω; simp [Yc, Y, A, Zc]
        · ext ω; simp [Yc, Y, A, Zc]
      have hYc_var_le : ∑ k : Fin (S c).card, ∑ ω : Ω, w ω • (Yc k ω * Yc k ω) ≤
          (M * C_mean) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        have h1 : ∑ k : Fin (S c).card, ∑ ω : Ω, w ω • (Yc k ω * Yc k ω) ≤
            ∑ k : Fin (S c).card, M • μ (eS k).1 := by
          rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
          exact Matrix.posSemidef_sum _ fun k _ => Matrix.le_iff.mp (hY_var (eS k).1)
        have h2 : ∑ k : Fin (S c).card, M • μ (eS k).1 = M • ∑ j ∈ S c, μ j := by
          rw [← Finset.smul_sum]
          congr 1
          rw [Fintype.sum_equiv eS _ (fun j : {j // j ∈ S c} => μ j.1) (fun _ => rfl)]
          exact Finset.sum_coe_sort (S c) μ
        have h3 : ∑ j ∈ S c, μ j ≤ ∑ j : ι, μ j := by
          rw [Matrix.le_iff]
          have hsub : (∑ j : ι, μ j) - ∑ j ∈ S c, μ j = ∑ j ∈ Finset.univ \ S c, μ j := by
            have := Finset.sum_sdiff (s₁ := S c) (s₂ := Finset.univ) (f := μ) (Finset.subset_univ _)
            rw [← this]
            abel
          rw [hsub]
          exact Matrix.posSemidef_sum _ fun j _ => hμ_psd j
        have h4 : M • ∑ j ∈ S c, μ j ≤ (M * C_mean) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          rw [mul_smul, Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp (le_trans h3 hsum_μ_le)).smul hM.le
        exact le_trans h1 (h2 ▸ h4)
      have hmb := MatrixBernstein.tropp_matrix_bernstein_two_sided
        (n := Fin d) hw hw1 (fun k ω => hY_herm (eS k).1 ω) hYc_indep
        (fun k => hY_mean (eS k).1) hM (fun k ω => hY_lo (eS k).1 ω)
        (fun k ω => hY_hi (eS k).1 ω) (mul_nonneg hM.le hC_mean) hYc_var_le ht_cls
      have hsum_eq : ∀ ω, (∑ k : Fin (S c).card, Y (eS k).1 ω) = ∑ j ∈ S c, Y j ω := by
        intro ω
        rw [Fintype.sum_equiv eS (fun k => Y (eS k).1 ω) (fun j : {j // j ∈ S c} => Y j.1 ω)
          (fun _ => rfl)]
        exact Finset.sum_coe_sort (S c) (fun j => Y j ω)
      refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
        (by simpa only [Fintype.card_fin] using hmb)
      ext ω
      simp only [badClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have hEq := hsum_eq ω
      simp only [hEq]
    -- Show bad event is covered by the union over `c : Fin C_cls` of `badClass c`.
    have hsubset :
        Finset.univ.filter (fun ω : Ω =>
          ∃ g ∈ L, ε * dirichletEnergy H g <
            |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|) ⊆
        Finset.univ.biUnion badClass := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      obtain ⟨g, hgL, hgt⟩ := hω.2
      obtain ⟨cvec, const, hg_eq, hg_en⟩ := hdecomp g hgL
      have hquad : cvec ⬝ᵥ ((∑ j : ι, Y j ω) *ᵥ cvec) =
          ∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g) := by
        simp only [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Y, Matrix.sub_mulVec, dotProduct_sub]
        rw [SymQuadForm.eval_eq_dotProduct_gramMatrix (hshift j ω) e g cvec const hg_eq]
        congr 1
        simp only [μ, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [SymQuadForm.eval_eq_dotProduct_gramMatrix (hshift j ω') e g cvec const hg_eq]
      have hpart : ∑ j : ι, Y j ω = ∑ c : Fin C_cls, ∑ j ∈ S c, Y j ω := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := cls) (f := fun j => Y j ω) (fun _ _ => Finset.mem_univ _)
      have hsplit : ∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g) =
          ∑ c : Fin C_cls, cvec ⬝ᵥ ((∑ j ∈ S c, Y j ω) *ᵥ cvec) := by
        rw [← hquad, hpart, Matrix.sum_mulVec, dotProduct_sum]
      have habs_tri : |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)| ≤
          ∑ c : Fin C_cls, |cvec ⬝ᵥ ((∑ j ∈ S c, Y j ω) *ᵥ cvec)| := by
        rw [hsplit]
        exact Finset.abs_sum_le_sum_abs _ _
      have hex : ∃ c : Fin C_cls,
          t_cls * dirichletEnergy H g < |cvec ⬝ᵥ ((∑ j ∈ S c, Y j ω) *ᵥ cvec)| := by
        by_contra hnone
        push Not at hnone
        have hsum_le : ∑ c : Fin C_cls, |cvec ⬝ᵥ ((∑ j ∈ S c, Y j ω) *ᵥ cvec)| ≤
            ∑ _c : Fin C_cls, t_cls * dirichletEnergy H g :=
          Finset.sum_le_sum fun c _ => hnone c
        have hconst : ∑ _c : Fin C_cls, t_cls * dirichletEnergy H g = ε * dirichletEnergy H g := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t_cls]
          rw [← mul_assoc, mul_div_cancel₀ ε hC_pos.ne']
        linarith
      obtain ⟨c, hc⟩ := hex
      have hmem : ω ∈ badClass c := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ ω, ?_⟩
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h1, h2⟩
        have hD_le : ∑ j ∈ S c, Y j ω ≤ t_cls • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          rw [MatrixBernstein.le_smul_one_iff_eigenvalues (hSc_herm c ω) t_cls]
          intro i
          exact le_trans (Finset.le_sup' (hSc_herm c ω).eigenvalues (Finset.mem_univ i)) h1.le
        have hnegD_le : -(∑ j ∈ S c, Y j ω) ≤ t_cls • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          rw [MatrixBernstein.le_smul_one_iff_eigenvalues (hSc_herm c ω).neg t_cls]
          intro i
          exact le_trans (Finset.le_sup' (hSc_herm c ω).neg.eigenvalues (Finset.mem_univ i)) h2.le
        have hdot1 : cvec ⬝ᵥ ((t_cls • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ cvec) =
            t_cls * dirichletEnergy H g := by
          rw [hg_en]
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, sq]
          refine Finset.sum_congr rfl fun a _ => by ring
        have hhi := (Matrix.le_iff.mp hD_le).dotProduct_mulVec_nonneg cvec
        have hlo := (Matrix.le_iff.mp hnegD_le).dotProduct_mulVec_nonneg cvec
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub,
          dotProduct_neg, hdot1] at hhi hlo
        have habs_le : |cvec ⬝ᵥ ((∑ j ∈ S c, Y j ω) *ᵥ cvec)| ≤ t_cls * dirichletEnergy H g := by
          rw [abs_le]
          constructor <;> linarith
        linarith
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hmem⟩
    calc (Finset.univ.filter (fun ω : Ω =>
            ∃ g ∈ L, ε * dirichletEnergy H g <
              |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|)).sum w
        ≤ (Finset.univ.biUnion badClass).sum w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun ω _ _ => hw ω)
      _ ≤ ∑ c : Fin C_cls, (badClass c).sum w :=
          sum_biUnion_le_sum_sum hw Finset.univ badClass
      _ ≤ ∑ _c : Fin C_cls,
            2 * (d : ℝ) * Real.exp (- t_cls ^ 2 / (2 * (M * C_mean + M * t_cls / 3))) :=
          Finset.sum_le_sum fun c _ => hclass_bound c
      _ = 2 * (C_cls : ℝ) * (d : ℝ) *
            Real.exp (- t_cls ^ 2 / (2 * (M * C_mean + M * t_cls / 3))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 2 * (C_cls : ℝ) * (Fintype.card V : ℝ) *
            Real.exp (- t_cls ^ 2 / (2 * (M * C_mean + M * t_cls / 3))) := by
          have hd_cast : (d : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hd_le
          have hexp_nn : 0 ≤ Real.exp (- t_cls ^ 2 / (2 * (M * C_mean + M * t_cls / 3))) :=
            (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd_cast (by positivity)) hexp_nn

open Classical in
/-- Convenient wrapper of `concentration_on_L_43` under `ConditionP H C_P T` and positive
minimum degree. -/
theorem concentration_on_L_43_of_conditionP
    {V ι Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [DecidableEq ι]
    [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ))
    {C_P T_P : ℝ} (hP : ConditionP H C_P T_P) (hdeg : ∀ x : V, 0 < H.degree x)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    (X : ι → Ω → SymQuadForm V)
    (hshift : ∀ j ω, (X j ω).IsShiftInv)
    (hnonneg : ∀ j ω, ∀ g ∈ L, 0 ≤ (X j ω).eval g)
    {C_cls : ℕ} (hC_cls : 0 < C_cls) (cls : ι → Fin C_cls)
    (hindep : ∀ c : Fin C_cls,
      let S := Finset.univ.filter (fun j : ι => cls j = c)
      ∀ v : S → SymQuadForm V,
        (Finset.univ.filter (fun ω : Ω => ∀ j : S, X j.1 ω = v j)).sum w =
          ∏ j : S, (Finset.univ.filter (fun ω : Ω => X j.1 ω = v j)).sum w)
    {M C_mean ε : ℝ} (hM : 0 < M) (hC_mean : 0 ≤ C_mean) (hε : 0 < ε)
    (hbound : ∀ j ω, ∀ g ∈ L, (X j ω).eval g ≤ M * dirichletEnergy H g)
    (hmean : ∀ g ∈ L, ∑ j : ι, ∑ ω : Ω, w ω * (X j ω).eval g ≤ C_mean * dirichletEnergy H g) :
    (Finset.univ.filter (fun ω : Ω =>
      ∃ g ∈ L, ε * dirichletEnergy H g <
        |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|)).sum w ≤
      2 * (C_cls : ℝ) * (Fintype.card V : ℝ) *
        Real.exp (- (ε / (C_cls : ℝ)) ^ 2 /
          (2 * (M * C_mean + M * (ε / (C_cls : ℝ)) / 3))) := by
  have hvol : 0 < ∑ x : V, (H.degree x : ℝ) :=
    Finset.sum_pos (fun x _ => Nat.cast_pos.mpr (hdeg x)) Finset.univ_nonempty
  exact concentration_on_L_43 H L hvol
    (fun _ hg => const_of_dirichletEnergy_eq_zero_of_conditionP H hP hdeg hg)
    hw hw1 X hshift hnonneg hC_cls cls hindep hM hC_mean hε hbound hmean

/-! ## Section 6: Asymptotic Tail Threshold and Existence of Good Outcomes -/

/-- Explicit numerical threshold guaranteeing the Matrix Bernstein tail bound from Equation (4.3)
multiplied by `r` families is strictly less than `δ`. -/
lemma bernstein_tail_43_lt
    {T M C_mean δ : ℝ} {a C_cls N r : ℕ}
    (hT2 : 2 ≤ T) (hC_pos : 0 < C_cls) (hr_pos : 0 < r)
    (hN : (N : ℝ) ≤ Real.exp T) (hC : (C_cls : ℝ) ≤ T ^ a)
    (hM_pos : 0 < M) (hM : M * T ^ (2 * a + 6) ≤ 1)
    (hC_mean : 0 ≤ C_mean) (hδ : 0 < δ)
    (hT_large : 2 * (C_mean + 1) * ((a : ℝ) + 3 + max 0 (Real.log ((r : ℝ) / δ))) ≤ T) :
    (r : ℝ) * (2 * (C_cls : ℝ) * (N : ℝ) *
      Real.exp (- (T⁻¹ / (C_cls : ℝ)) ^ 2 /
        (2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3)))) < δ := by
  have hT_pos : 0 < T := by linarith
  have hC_r : (0 : ℝ) < (C_cls : ℝ) := Nat.cast_pos.mpr hC_pos
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  -- Upper bound the prefactor: `2 * C_cls * N ≤ exp((a + 2) * T)`.
  have hpref : 2 * (C_cls : ℝ) * (N : ℝ) ≤ Real.exp (((a : ℝ) + 2) * T) := by
    have h2 : (2 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    have hT_le_exp : T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    have hTa : T ^ a ≤ Real.exp ((a : ℝ) * T) := by
      calc T ^ a ≤ (Real.exp T) ^ a := pow_le_pow_left₀ hT_pos.le hT_le_exp a
        _ = Real.exp ((a : ℝ) * T) := by rw [← Real.exp_nat_mul]
    have h1 : 2 * (C_cls : ℝ) * (N : ℝ) ≤ Real.exp T * Real.exp ((a : ℝ) * T) * Real.exp T := by
      have hCN : (C_cls : ℝ) * (N : ℝ) ≤ Real.exp ((a : ℝ) * T) * Real.exp T :=
        mul_le_mul (le_trans hC hTa) hN (Nat.cast_nonneg N) (Real.exp_pos _).le
      have h2C : 2 * ((C_cls : ℝ) * (N : ℝ)) ≤
          Real.exp T * (Real.exp ((a : ℝ) * T) * Real.exp T) :=
        mul_le_mul h2 hCN (mul_nonneg hC_r.le (Nat.cast_nonneg N)) (Real.exp_pos _).le
      linarith
    have hexp_eq : Real.exp T * Real.exp ((a : ℝ) * T) * Real.exp T =
        Real.exp (((a : ℝ) + 2) * T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linarith
  -- Lower bound the exponent ratio by `T^4 / (2 * (C_mean + 1))`.
  have hexp_ratio :
      T ^ 4 / (2 * (C_mean + 1)) ≤
        (T⁻¹ / (C_cls : ℝ)) ^ 2 /
          (2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3)) := by
    have ht_le_one : T⁻¹ / (C_cls : ℝ) ≤ 1 := by
      have hC1 : (1 : ℝ) ≤ (C_cls : ℝ) := by exact_mod_cast hC_pos
      have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact (div_le_one hC_r).mpr (le_trans hTinv hC1)
    have hden_pos : 0 < 2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3) := by positivity
    have hden_le : 2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3) ≤
        2 * (M * (C_mean + 1)) := by nlinarith
    have hnum_ge : (T ^ (2 * a + 2))⁻¹ ≤ (T⁻¹ / (C_cls : ℝ)) ^ 2 := by
      have h1 : (T ^ (a + 1))⁻¹ ≤ T⁻¹ / (C_cls : ℝ) := by
        rw [div_eq_mul_inv, ← mul_inv, pow_succ']
        exact inv_anti₀ (mul_pos hT_pos hC_r) (mul_le_mul_of_nonneg_left hC hT_pos.le)
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hT_pos.le _)) h1 2
      have hpow : ((T ^ (a + 1))⁻¹) ^ 2 = (T ^ (2 * a + 2))⁻¹ := by
        rw [inv_pow, ← pow_mul]
        congr 2
        ring
      rwa [hpow] at h2
    have hM_le : M ≤ (T ^ (2 * a + 6))⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hM (inv_nonneg.mpr (pow_nonneg hT_pos.le (2 * a + 6)))
      rwa [mul_assoc, mul_inv_cancel₀ (pow_pos hT_pos _).ne', mul_one, one_mul] at h1
    have hstep1 : (T ^ (2 * a + 2))⁻¹ / (2 * (M * (C_mean + 1))) ≤
        (T⁻¹ / (C_cls : ℝ)) ^ 2 / (2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3)) :=
      div_le_div₀ (sq_nonneg _) hnum_ge hden_pos hden_le
    have hstep2 : T ^ 4 / (2 * (C_mean + 1)) ≤
        (T ^ (2 * a + 2))⁻¹ / (2 * (M * (C_mean + 1))) := by
      have h1 : 2 * (M * (C_mean + 1)) ≤ 2 * ((T ^ (2 * a + 6))⁻¹ * (C_mean + 1)) := by
        have : 0 ≤ C_mean + 1 := by linarith
        nlinarith
      have h2 : (T ^ (2 * a + 2))⁻¹ / (2 * ((T ^ (2 * a + 6))⁻¹ * (C_mean + 1))) ≤
          (T ^ (2 * a + 2))⁻¹ / (2 * (M * (C_mean + 1))) :=
        div_le_div_of_nonneg_left (inv_nonneg.mpr (pow_nonneg hT_pos.le _)) (by positivity) h1
      have heq : (T ^ (2 * a + 2))⁻¹ / (2 * ((T ^ (2 * a + 6))⁻¹ * (C_mean + 1))) =
          T ^ 4 / (2 * (C_mean + 1)) := by
        have hT0 : T ≠ 0 := hT_pos.ne'
        have hC0 : C_mean + 1 ≠ 0 := by linarith
        have hpow_split : T ^ (2 * a + 6) = T ^ (2 * a + 2) * T ^ 4 := by
          rw [← pow_add]
        rw [hpow_split]
        field_simp
      rwa [heq] at h2
    exact le_trans hstep2 hstep1
  -- Show `((a : ℝ) + 2) * T - T^4 / (2 * (C_mean + 1)) < -Real.log ((r : ℝ) / δ)`.
  have hexp_strict :
      ((a : ℝ) + 2) * T - T ^ 4 / (2 * (C_mean + 1)) < -Real.log ((r : ℝ) / δ) := by
    have hK_pos : 0 < 2 * (C_mean + 1) := by linarith
    have hdiv : (a : ℝ) + 3 + max 0 (Real.log ((r : ℝ) / δ)) ≤ T / (2 * (C_mean + 1)) :=
      (le_div_iff₀ hK_pos).mpr (by linarith)
    have hT4 : T * ((a : ℝ) + 3 + max 0 (Real.log ((r : ℝ) / δ))) ≤
        T ^ 4 / (2 * (C_mean + 1)) := by
      calc T * ((a : ℝ) + 3 + max 0 (Real.log ((r : ℝ) / δ)))
          ≤ T * (T / (2 * (C_mean + 1))) := mul_le_mul_of_nonneg_left hdiv hT_pos.le
        _ = T ^ 2 / (2 * (C_mean + 1)) := by ring
        _ ≤ T ^ 4 / (2 * (C_mean + 1)) := by
          refine div_le_div_of_nonneg_right ?_ hK_pos.le
          have hT2_ge : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
          have hT4_eq : T ^ 4 = T ^ 2 * T ^ 2 := by ring
          rw [hT4_eq]
          nlinarith
    have hlog_le : Real.log ((r : ℝ) / δ) ≤ max 0 (Real.log ((r : ℝ) / δ)) := le_max_right _ _
    have hmax_nn : 0 ≤ max 0 (Real.log ((r : ℝ) / δ)) := le_max_left _ _
    nlinarith
  -- Combine prefactor and exponential decay.
  have hneg_exp :
      - (T⁻¹ / (C_cls : ℝ)) ^ 2 / (2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3)) ≤
      -(T ^ 4 / (2 * (C_mean + 1))) := by
    rw [neg_div]
    linarith
  have hcomb :
      2 * (C_cls : ℝ) * (N : ℝ) *
        Real.exp (- (T⁻¹ / (C_cls : ℝ)) ^ 2 /
          (2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3))) <
      Real.exp (-Real.log ((r : ℝ) / δ)) := by
    calc 2 * (C_cls : ℝ) * (N : ℝ) *
            Real.exp (- (T⁻¹ / (C_cls : ℝ)) ^ 2 /
              (2 * (M * C_mean + M * (T⁻¹ / (C_cls : ℝ)) / 3)))
        ≤ Real.exp (((a : ℝ) + 2) * T) * Real.exp (-(T ^ 4 / (2 * (C_mean + 1)))) :=
          mul_le_mul hpref (Real.exp_le_exp.mpr hneg_exp) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (((a : ℝ) + 2) * T - T ^ 4 / (2 * (C_mean + 1))) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ < Real.exp (-Real.log ((r : ℝ) / δ)) := Real.exp_lt_exp.mpr hexp_strict
  have hfinal_mul := mul_lt_mul_of_pos_left hcomb hr_r
  have hr_exp : (r : ℝ) * Real.exp (-Real.log ((r : ℝ) / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos hr_r hδ), inv_div]
    field_simp
  rwa [hr_exp] at hfinal_mul

open Classical in
/-- **Simultaneous Equation (4.3) Good Outcome Existence** (`r` families on a shared finite
probability space `(Ω, w)`): when `|V| ≤ exp T`, `C_cls ≤ T^a`, `M ≤ T^{-(2a+6)}`, and `T` is
above the explicit threshold, the simultaneous failure probability is `< δ`; in particular for
`δ ≤ 1` there exists an outcome `ω` with `0 < w ω` satisfying `(4.3)` with `ε = T⁻¹` simultaneously
for all `r` families! -/
theorem exists_good_outcome_43_multi
    {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ))
    (hvol : 0 < ∑ x : V, (H.degree x : ℝ))
    (hker : ∀ g : V → ℝ, dirichletEnergy H g = 0 → ∃ c : ℝ, ∀ x : V, g x = c)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {r : ℕ} (hr : 0 < r)
    (ι : Fin r → Type*) [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    (X : ∀ s, ι s → Ω → SymQuadForm V)
    (hshift : ∀ s j ω, (X s j ω).IsShiftInv)
    (hnonneg : ∀ s j ω, ∀ g ∈ L, 0 ≤ (X s j ω).eval g)
    (C_cls : Fin r → ℕ) (hC_cls : ∀ s, 0 < C_cls s) (cls : ∀ s, ι s → Fin (C_cls s))
    (hindep : ∀ s (c : Fin (C_cls s)),
      let S := Finset.univ.filter (fun j : ι s => cls s j = c)
      ∀ v : S → SymQuadForm V,
        (Finset.univ.filter (fun ω : Ω => ∀ j : S, X s j.1 ω = v j)).sum w =
          ∏ j : S, (Finset.univ.filter (fun ω : Ω => X s j.1 ω = v j)).sum w)
    {T M C_mean δ : ℝ} {a : ℕ}
    (hT2 : 2 ≤ T) (hN : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hC_le : ∀ s, (C_cls s : ℝ) ≤ T ^ a)
    (hM_pos : 0 < M) (hM : M * T ^ (2 * a + 6) ≤ 1)
    (hC_mean : 0 ≤ C_mean) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT_large : 2 * (C_mean + 1) * ((a : ℝ) + 3 + max 0 (Real.log ((r : ℝ) / δ))) ≤ T)
    (hbound : ∀ s j ω, ∀ g ∈ L, (X s j ω).eval g ≤ M * dirichletEnergy H g)
    (hmean : ∀ s, ∀ g ∈ L,
      ∑ j : ι s, ∑ ω : Ω, w ω * (X s j ω).eval g ≤ C_mean * dirichletEnergy H g) :
    (Finset.univ.filter (fun ω : Ω =>
      ∃ s : Fin r, ∃ g ∈ L, T⁻¹ * dirichletEnergy H g <
        |∑ j : ι s, ((X s j ω).eval g - ∑ ω' : Ω, w ω' * (X s j ω').eval g)|)).sum w < δ ∧
    ∃ ω : Ω, 0 < w ω ∧
      ∀ s : Fin r, ∀ g ∈ L,
        |∑ j : ι s, ((X s j ω).eval g - ∑ ω' : Ω, w ω' * (X s j ω').eval g)| ≤
          T⁻¹ * dirichletEnergy H g := by
  classical
  have hT_pos : 0 < T := by linarith
  have hε : 0 < T⁻¹ := inv_pos.mpr hT_pos
  let bad : Fin r → Finset Ω := fun s =>
    Finset.univ.filter (fun ω : Ω =>
      ∃ g ∈ L, T⁻¹ * dirichletEnergy H g <
        |∑ j : ι s, ((X s j ω).eval g - ∑ ω' : Ω, w ω' * (X s j ω').eval g)|)
  have hbad_eq :
      Finset.univ.filter (fun ω : Ω =>
        ∃ s : Fin r, ∃ g ∈ L, T⁻¹ * dirichletEnergy H g <
          |∑ j : ι s, ((X s j ω).eval g - ∑ ω' : Ω, w ω' * (X s j ω').eval g)|) =
      Finset.univ.biUnion bad := by
    ext ω
    simp [bad]
  have hper : ∀ s : Fin r, (bad s).sum w < δ / (r : ℝ) := by
    intro s
    have h43 := concentration_on_L_43 H L hvol hker hw hw1 (X s) (hshift s) (hnonneg s)
      (hC_cls s) (cls s) (hindep s) hM_pos hC_mean hε (hbound s) (hmean s)
    have htail := bernstein_tail_43_lt hT2 (hC_cls s) hr hN (hC_le s) hM_pos hM hC_mean hδ hT_large
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hdiv : 2 * (C_cls s : ℝ) * (Fintype.card V : ℝ) *
        Real.exp (- (T⁻¹ / (C_cls s : ℝ)) ^ 2 /
          (2 * (M * C_mean + M * (T⁻¹ / (C_cls s : ℝ)) / 3))) < δ / (r : ℝ) :=
      (lt_div_iff₀' hr_pos).mpr htail
    exact lt_of_le_of_lt h43 hdiv
  have hfail_lt : (Finset.univ.biUnion bad).sum w < δ := by
    have h1 := sum_biUnion_le_sum_sum hw Finset.univ bad
    have h2 : ∑ s : Fin r, (bad s).sum w < ∑ _s : Fin r, (δ / (r : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
        (fun s _ => hper s)
    have h3 : ∑ _s : Fin r, (δ / (r : ℝ)) = δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hr.ne')
    linarith
  rw [hbad_eq]
  refine ⟨hfail_lt, ?_⟩
  -- Since failure weight `< δ ≤ 1 = ∑ w`, there exists a good outcome `ω` with `0 < w ω`.
  have hcompl_pos : 0 < (Finset.univ \ Finset.univ.biUnion bad).sum w := by
    have hpart := Finset.sum_sdiff (s₁ := Finset.univ.biUnion bad) (s₂ := Finset.univ)
      (f := w) (Finset.subset_univ _)
    linarith
  have hex_good : ∃ ω ∈ Finset.univ \ Finset.univ.biUnion bad, 0 < w ω := by
    by_contra hno
    push Not at hno
    have hle : (Finset.univ \ Finset.univ.biUnion bad).sum w ≤ 0 :=
      Finset.sum_nonpos hno
    linarith
  obtain ⟨ω, hω_mem, hω_pos⟩ := hex_good
  have hω_not_bad : ω ∉ Finset.univ.biUnion bad := (Finset.mem_sdiff.mp hω_mem).2
  refine ⟨ω, hω_pos, ?_⟩
  intro s g hgL
  by_contra hgt
  push Not at hgt
  apply hω_not_bad
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨g, hgL, hgt⟩⟩⟩

open Classical in
/-- Single-family Equation (4.3) good-outcome existence theorem (specialized `r = 1`). -/
theorem exists_good_outcome_43
    {V ι Ω : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ))
    (hvol : 0 < ∑ x : V, (H.degree x : ℝ))
    (hker : ∀ g : V → ℝ, dirichletEnergy H g = 0 → ∃ c : ℝ, ∀ x : V, g x = c)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    (X : ι → Ω → SymQuadForm V)
    (hshift : ∀ j ω, (X j ω).IsShiftInv)
    (hnonneg : ∀ j ω, ∀ g ∈ L, 0 ≤ (X j ω).eval g)
    {C_cls : ℕ} (hC_cls : 0 < C_cls) (cls : ι → Fin C_cls)
    (hindep : ∀ c : Fin C_cls,
      let S := Finset.univ.filter (fun j : ι => cls j = c)
      ∀ v : S → SymQuadForm V,
        (Finset.univ.filter (fun ω : Ω => ∀ j : S, X j.1 ω = v j)).sum w =
          ∏ j : S, (Finset.univ.filter (fun ω : Ω => X j.1 ω = v j)).sum w)
    {T M C_mean δ : ℝ} {a : ℕ}
    (hT2 : 2 ≤ T) (hN : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hC_le : (C_cls : ℝ) ≤ T ^ a)
    (hM_pos : 0 < M) (hM : M * T ^ (2 * a + 6) ≤ 1)
    (hC_mean : 0 ≤ C_mean) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT_large : 2 * (C_mean + 1) * ((a : ℝ) + 3 + max 0 (Real.log (1 / δ))) ≤ T)
    (hbound : ∀ j ω, ∀ g ∈ L, (X j ω).eval g ≤ M * dirichletEnergy H g)
    (hmean : ∀ g ∈ L, ∑ j : ι, ∑ ω : Ω, w ω * (X j ω).eval g ≤ C_mean * dirichletEnergy H g) :
    (Finset.univ.filter (fun ω : Ω =>
      ∃ g ∈ L, T⁻¹ * dirichletEnergy H g <
        |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|)).sum w < δ ∧
    ∃ ω : Ω, 0 < w ω ∧
      ∀ g ∈ L,
        |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)| ≤
          T⁻¹ * dirichletEnergy H g := by
  classical
  have hmulti := exists_good_outcome_43_multi H L hvol hker hw hw1 (r := 1) (by omega)
    (fun _ => ι) (fun _ => X) (fun _ => hshift) (fun _ => hnonneg)
    (fun _ => C_cls) (fun _ => hC_cls) (fun _ => cls) (fun _ => hindep)
    hT2 hN (fun _ => hC_le) hM_pos hM hC_mean hδ hδ1 (by simpa using hT_large)
    (fun _ => hbound) (fun _ => hmean)
  refine ⟨?_, ?_⟩
  · have hfilt :
        Finset.univ.filter (fun ω : Ω =>
          ∃ g ∈ L, T⁻¹ * dirichletEnergy H g <
            |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|) =
        Finset.univ.filter (fun ω : Ω =>
          ∃ _s : Fin 1, ∃ g ∈ L, T⁻¹ * dirichletEnergy H g <
            |∑ j : ι, ((X j ω).eval g - ∑ ω' : Ω, w ω' * (X j ω').eval g)|) := by
      ext ω; simp
    rw [hfilt]
    exact hmulti.1
  · obtain ⟨ω, hω_pos, hω_good⟩ := hmulti.2
    exact ⟨ω, hω_pos, hω_good ⟨0, by omega⟩⟩

end Conjectures.Erdos.P585
