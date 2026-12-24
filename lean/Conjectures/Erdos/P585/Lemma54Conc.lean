import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.Conc43
import Conjectures.Erdos.P585.Sec45Trails
import Conjectures.Erdos.P585.Lemma54Trails
import Conjectures.Erdos.P585.Lemma54Spectral

/-!
# Section 5 Lemma 5.4 (Part 3): `(4.3)` Concentration Interfaces and Events 2 & 3

Defines `Conc43Hyp54` and proves its direct discharge `conc43Hyp54_proved` from `Conc43`,
then establishes Event 2 (`event2_energy_on_L_prob_lt`) and Event 3
(`event3_grad_sq_on_L_prob_lt`) on `Spec.spectralSubspace H (1/8)`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Interface `Conc43Hyp54` and Direct Discharge -/

open Classical in
/-- Exact Section 4 equation `(4.3)` Matrix-Bernstein quadratic-form concentration tail bound
on `Spec.spectralSubspace H nu` (p. 5 of `2612.05410v1`, directly discharged from
`Conc43.concentration_on_L_43_of_conditionP`). -/
def Conc43Hyp54 : Prop :=
  ∀ {V ι Ω : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ν : ℝ)
    {C_P T_P : ℝ} (_hP : ConditionP H C_P T_P) (_hdeg : ∀ x : V, 0 < H.degree x)
    (P : FinProbSpace Ω)
    (B : ι → Ω → (V → ℝ) → (V → ℝ) → ℝ)
    (_hsymm : ∀ j ω f g, B j ω f g = B j ω g f)
    (_hadd : ∀ j ω f₁ f₂ g, B j ω (f₁ + f₂) g = B j ω f₁ g + B j ω f₂ g)
    (_hsmul : ∀ j ω (r : ℝ) f g, B j ω (r • f) g = r * B j ω f g)
    (_hshift : ∀ j ω g c, B j ω (fun v => g v + c) (fun v => g v + c) = B j ω g g)
    (_hnonneg : ∀ j ω, ∀ g ∈ Spec.spectralSubspace H ν, 0 ≤ B j ω g g)
    {C_cls : ℕ} (_hC_cls : 0 < C_cls) (cls : ι → Fin C_cls)
    (_hindep : ∀ c : Fin C_cls,
      let S := Finset.univ.filter (fun j : ι => cls j = c)
      ∀ v : S → (V → ℝ) → (V → ℝ) → ℝ,
        P.prob (Finset.univ.filter (fun ω : Ω => ∀ j : S, B j.1 ω = v j)) =
          ∏ j : S, P.prob (Finset.univ.filter (fun ω : Ω => B j.1 ω = v j)))
    {M C_mean ε : ℝ} (_hM : 0 < M) (_hC_mean : 0 ≤ C_mean) (_hε : 0 < ε)
    (_hbound : ∀ j ω, ∀ g ∈ Spec.spectralSubspace H ν, B j ω g g ≤ M * dirichletEnergy H g)
    (_hmean : ∀ g ∈ Spec.spectralSubspace H ν,
      ∑ j : ι, P.expect (fun ω => B j ω g g) ≤ C_mean * dirichletEnergy H g),
    P.prob (Finset.univ.filter (fun ω : Ω =>
      ∃ g ∈ Spec.spectralSubspace H ν, ε * dirichletEnergy H g <
        |∑ j : ι, (B j ω g g - P.expect (fun ω' => B j ω' g g))|)) ≤
      2 * (C_cls : ℝ) * (Fintype.card V : ℝ) *
        Real.exp (- (ε / (C_cls : ℝ)) ^ 2 /
          (2 * (M * C_mean + M * (ε / (C_cls : ℝ)) / 3)))

/-- Direct discharge of `Conc43Hyp54` from `Conc43.concentration_on_L_43_of_conditionP`. -/
theorem conc43Hyp54_proved : Conc43Hyp54 := by
  classical
  intro V ι Ω _ _ _ _ _ _ _ H _ ν C_P T_P hP hdeg P B hsymm hadd hsmul hshift hnonneg
    C_cls hC_cls cls hindep M C_mean ε hM hC_mean hε hbound hmean
  let X : ι → Ω → SymQuadForm V := fun j ω =>
    { bilin := B j ω, symm := hsymm j ω, map_add_left := hadd j ω, map_smul_left := hsmul j ω }
  have hX_indep : ∀ c : Fin C_cls,
      let S := Finset.univ.filter (fun j : ι => cls j = c)
      ∀ v : S → SymQuadForm V,
        (Finset.univ.filter (fun ω : Ω => ∀ j : S, X j.1 ω = v j)).sum P.w =
          ∏ j : S, (Finset.univ.filter (fun ω : Ω => X j.1 ω = v j)).sum P.w := by
    intro c S v
    have h1 := hindep c (fun j => (v j).bilin)
    have hEq1 : Finset.univ.filter (fun ω : Ω => ∀ j : S, X j.1 ω = v j) =
        Finset.univ.filter (fun ω : Ω => ∀ j : S, B j.1 ω = (v j).bilin) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall_congr' fun j => ?_
      constructor
      · intro h; exact congrArg SymQuadForm.bilin h
      · intro h; cases hvj : v j; simp only [hvj] at h; simp [X, h]
    have hEq2 : ∀ j : S, Finset.univ.filter (fun ω : Ω => X j.1 ω = v j) =
        Finset.univ.filter (fun ω : Ω => B j.1 ω = (v j).bilin) := by
      intro j
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact congrArg SymQuadForm.bilin h
      · intro h; cases hvj : v j; simp only [hvj] at h; simp [X, h]
    simpa only [FinProbSpace.prob, hEq1, hEq2] using h1
  have hres := concentration_on_L_43_of_conditionP H (Spec.spectralSubspace H ν) hP hdeg
    P.w_nonneg P.sum_w X hshift hnonneg hC_cls cls hX_indep hM hC_mean hε hbound hmean
  refine le_trans (le_of_eq ?_) hres
  unfold FinProbSpace.prob FinProbSpace.expect
  congr 1

/-! ## Section 4: Events 2 & 3 — `(4.3)` Quadratic-Form Concentration on `L` -/

/-- Event 2: with failure probability `< 1/4`, every `g ∈ Spec.spectralSubspace H (1/8)`
satisfies `|(1/2) * ∑_x ∑_{y ~ x} σ_{xy} (g_x - g_y)^2| <= beta * E(g)`. -/
lemma event2_energy_on_L_prob_lt {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (h43 : Conc43Hyp54)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    (bp : BlockPartition H L R r)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFH : F ≤ H)
    {C_P T β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hT : 4 ≤ T)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hP : ConditionP H C_P T) (hdeg_pos : ∀ x : V, 0 < H.degree x)
    (hloc : ∀ g ∈ Spec.spectralSubspace H (1 / 8), ∀ x : V,
      localDirichlet H x g ≤ T ^ (-12 : ℤ) * dirichletEnergy H g)
    {L_tr : ℕ} (hL_tr : 1 ≤ L_tr)
    (hT_big : 40 * (L_tr : ℝ) / (β / 2) ^ 2 + 10 ≤ T)
    (ts : TrailSigning54 H L R bp F L_tr) :
    let P := FinProbSpace.pi (fun _ : Fin ts.k => fairCoin54)
    ∃ bad2 : Finset (Fin ts.k → Bool),
      P.prob bad2 < 1 / 4 ∧
      ∀ ω : Fin ts.k → Bool, ω ∉ bad2 →
        ∀ g ∈ Spec.spectralSubspace H (1 / 8),
          |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, ts.σ ω x y * (g x - g y) ^ 2| ≤
            β * dirichletEnergy H g := by
  classical
  intro P
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  let E := BipEdge F Lf Rf
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
  -- Quadratic forms indexed by trail `t : Fin ts.k`.
  let Et : Fin ts.k → Finset E := fun t => Finset.univ.filter (fun e : E => ts.trailId e = t)
  let posInd : (Fin ts.k → Bool) → E → ℝ := fun ω e =>
    if ts.σ ω e.1.1 e.1.2 = 1 then (1 : ℝ) else 0
  let B₁ : Fin ts.k → (Fin ts.k → Bool) → (V → ℝ) → (V → ℝ) → ℝ := fun t ω f g =>
    ∑ e ∈ Et t, posInd ω e * (f e.1.1 - f e.1.2) * (g e.1.1 - g e.1.2)
  have hpos_expect : ∀ e : E, P.expect (fun ω => posInd ω e) = 1 / 2 := by
    intro e
    have heq : (fun ω : Fin ts.k → Bool => posInd ω e) =
        fun ω => if (if ω (ts.trailId e) then (1 : ℝ) else -1) * ts.baseSign e = 1 then 1 else 0 := by
      ext ω; simp [posInd, ts.σ_edge_eq ω e]
    change (FinProbSpace.pi (fun _ : Fin ts.k => fairCoin54)).expect (fun ω => posInd ω e) = 1 / 2
    rw [heq, FinProbSpace.pi_expect_coord (fun _ : Fin ts.k => fairCoin54) (ts.trailId e)
      (fun b : Bool => if (if b then (1 : ℝ) else -1) * ts.baseSign e = 1 then (1 : ℝ) else 0)]
    exact fairCoin54_expect_pos_ind (ts.baseSign e) (ts.baseSign_unit e)
  have hpos_sub_half : ∀ ω (e : E), posInd ω e - 1 / 2 = (1 / 2 : ℝ) * ts.σ ω e.1.1 e.1.2 := by
    intro ω e
    rcases ts.σ_on_F ω e.1.1 e.1.2 e.2.2.2 with h | h <;> simp [posInd, h] <;> norm_num
  -- Bijection identity: for any symmetric weight `w u v` zero off `F`,
  -- `(1/2) * ∑ x, ∑ y ∈ H.neighborFinset x, w x y = ∑ e : E, w e.1.1 e.1.2`.
  have hbip_sum : ∀ w : V → V → ℝ, (∀ u v, w u v = w v u) → (∀ u v, ¬ F.Adj u v → w u v = 0) →
      (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, w x y = ∑ e : E, w e.1.1 e.1.2 := by
    intro w hwsym hwoff
    have hsplit : ∑ x : V, ∑ y ∈ H.neighborFinset x, w x y =
        (∑ x ∈ Lf, ∑ y ∈ H.neighborFinset x, w x y) +
        (∑ x ∈ Rf, ∑ y ∈ H.neighborFinset x, w x y) := by
      have hdisj : Disjoint Lf Rf := hLR_disj
      have hunion : Lf ∪ Rf = Finset.univ := by
        ext x
        simp only [Lf, Rf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact bp.bipartite.mem_left_or_right x
      rw [← Finset.sum_union hdisj, hunion]
    have hL_eq : ∑ x ∈ Lf, ∑ y ∈ H.neighborFinset x, w x y = ∑ e : E, w e.1.1 e.1.2 := by
      have h1 : ∑ x ∈ Lf, ∑ y ∈ H.neighborFinset x, w x y =
          ∑ x ∈ Lf, ∑ y ∈ (H.neighborFinset x).filter (fun y => F.Adj x y), w x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
        exact hwoff x y (fun hF => hy (Finset.mem_filter.mpr ⟨‹_›, hF⟩))
      rw [h1, Finset.sum_sigma']
      refine Finset.sum_bij (fun p hp => by
          have hp2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
          have hp1 := (Finset.mem_sigma.mp hp).1
          have hyR : p.2 ∈ Rf := by
            rcases bp.bipartite.edges_between (hFH hp2.2) with ⟨_, hR⟩ | ⟨hR, _⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
            · exact False.elim (Set.disjoint_left.mp bp.bipartite.disjoint
                (Finset.mem_filter.mp hp1).2 hR)
          exact (⟨(p.1, p.2), hp1, hyR, hp2.2⟩ : E)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := congrArg (fun e : E => e.1.1) heq
        have h2 : p₁.2 = p₂.2 := congrArg (fun e : E => e.1.2) heq
        cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
      · intro e _
        refine ⟨⟨e.1.1, e.1.2⟩, Finset.mem_sigma.mpr ⟨e.2.1, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr (hFH e.2.2.2), e.2.2.2⟩⟩, ?_⟩
        apply Subtype.ext; rfl
      · intro _ _; rfl
    have hR_eq : ∑ x ∈ Rf, ∑ y ∈ H.neighborFinset x, w x y = ∑ e : E, w e.1.1 e.1.2 := by
      have h1 : ∑ x ∈ Rf, ∑ y ∈ H.neighborFinset x, w x y =
          ∑ x ∈ Rf, ∑ y ∈ (H.neighborFinset x).filter (fun y => F.Adj x y), w x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
        exact hwoff x y (fun hF => hy (Finset.mem_filter.mpr ⟨‹_›, hF⟩))
      rw [h1, Finset.sum_sigma']
      refine Finset.sum_bij (fun p hp => by
          have hp2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
          have hp1 := (Finset.mem_sigma.mp hp).1
          have hyL : p.2 ∈ Lf := by
            rcases bp.bipartite.edges_between (hFH hp2.2) with ⟨hL, _⟩ | ⟨_, hL⟩
            · exact False.elim (Set.disjoint_left.mp bp.bipartite.disjoint hL
                (Finset.mem_filter.mp hp1).2)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
          exact (⟨(p.2, p.1), hyL, hp1, hp2.2.symm⟩ : E)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.2 = p₂.2 := congrArg (fun e : E => e.1.1) heq
        have h2 : p₁.1 = p₂.1 := congrArg (fun e : E => e.1.2) heq
        cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
      · intro e _
        refine ⟨⟨e.1.2, e.1.1⟩, Finset.mem_sigma.mpr ⟨e.2.2.1, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr (hFH e.2.2.2.symm), e.2.2.2.symm⟩⟩, ?_⟩
        apply Subtype.ext; rfl
      · intro p _; exact hwsym p.1 p.2
    rw [hsplit, hL_eq, hR_eq]; ring
  have hsum_B₁_diff : ∀ ω (g : V → ℝ),
      ∑ t : Fin ts.k, (B₁ t ω g g - P.expect (fun ω' => B₁ t ω' g g)) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
          ts.σ ω x y * (g x - g y) ^ 2) := by
    intro ω g
    have hexp_t : ∀ t : Fin ts.k,
        P.expect (fun ω' => B₁ t ω' g g) =
          ∑ e ∈ Et t, (1 / 2 : ℝ) * (g e.1.1 - g e.1.2) ^ 2 := by
      intro t
      simp only [B₁]
      rw [P.expect_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hrew : (fun ω' => posInd ω' e * (g e.1.1 - g e.1.2) * (g e.1.1 - g e.1.2)) =
          fun ω' => (g e.1.1 - g e.1.2) ^ 2 * posInd ω' e := by ext ω'; ring
      rw [hrew, P.expect_smul, hpos_expect e]; ring
    have hdiff_t : ∀ t : Fin ts.k,
        B₁ t ω g g - P.expect (fun ω' => B₁ t ω' g g) =
          ∑ e ∈ Et t, (1 / 2 : ℝ) * (ts.σ ω e.1.1 e.1.2 * (g e.1.1 - g e.1.2) ^ 2) := by
      intro t
      rw [hexp_t t]
      simp only [B₁, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsub := hpos_sub_half ω e
      nlinarith
    simp_rw [hdiff_t]
    simp only [Et]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := ts.trailId) (f := fun e : E => (1 / 2 : ℝ) * (ts.σ ω e.1.1 e.1.2 * (g e.1.1 - g e.1.2) ^ 2))
      (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.mul_sum]
    congr 1
    exact (hbip_sum (fun u v => ts.σ ω u v * (g u - g v) ^ 2)
      (fun u v => by rw [ts.σ_symm ω u v]; ring)
      (fun u v hna => by rw [ts.σ_off_F ω u v hna, zero_mul])).symm
  -- Apply `h43` with `C_cls = 1`, `M = 10 * L_tr * T^(-12)`, `C_mean = 1`, `ε = β / 2`.
  set M₁ : ℝ := 10 * (L_tr : ℝ) * T ^ (-12 : ℤ)
  have hT_pos : 0 < T := by linarith
  have hM₁_pos : 0 < M₁ := by positivity
  have h43_bound := h43 H (1 / 8) hP hdeg_pos P B₁
    (fun t ω f g => Finset.sum_congr rfl fun e _ => by ring)
    (fun t ω f₁ f₂ g => by
      simp only [B₁, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring)
    (fun t ω c f g => by
      simp only [B₁, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring)
    (fun t ω g c => by
      simp only [B₁]
      refine Finset.sum_congr rfl fun e _ => by ring)
    (fun t ω g _ => Finset.sum_nonneg fun e _ => by
      have hp : 0 ≤ posInd ω e := by unfold posInd; split_ifs <;> norm_num
      have hsq : 0 ≤ (g e.1.1 - g e.1.2) * (g e.1.1 - g e.1.2) := mul_self_nonneg _
      nlinarith)
    (C_cls := 1) (by omega) (fun _ => ⟨0, by omega⟩)
    (fun c v => by
      let S := Finset.univ.filter (fun t : Fin ts.k => (⟨0, by omega⟩ : Fin 1) = c)
      let v' : Fin ts.k → (V → ℝ) → (V → ℝ) → ℝ := fun t =>
        if h : t ∈ S then v ⟨t, h⟩ else fun _ _ => 0
      have h1 := pi_prob_forall_eq_of_disjoint_supp (fun _ : Fin ts.k => fairCoin54)
        S B₁ (fun t => {t})
        (fun t _ ω₁ ω₂ h => by
          ext f g
          refine Finset.sum_congr rfl fun e he => ?_
          have ht : ts.trailId e = t := (Finset.mem_filter.mp he).2
          have hω : ω₁ t = ω₂ t := h t (Finset.mem_singleton_self t)
          simp only [posInd, ts.σ_edge_eq, ht, hω])
        (fun t₁ _ t₂ _ hne => Finset.disjoint_singleton.mpr hne) v'
      refine Eq.trans ?_ (Eq.trans h1 ?_)
      · congr 1
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h j hj
          dsimp only [v']
          rw [dite_eq_left hj]
          exact h ⟨j, hj⟩
        · intro h ⟨j, hj⟩
          have h' := h j hj
          dsimp only [v'] at h'
          rwa [dite_eq_left hj] at h'
      · rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [v']
        rw [dite_eq_left j.2])
    hM₁_pos (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) < β / 2)
    (fun t ω g hg => by
      have hterm : ∀ e ∈ Et t, posInd ω e * (g e.1.1 - g e.1.2) * (g e.1.1 - g e.1.2) ≤
          T ^ (-12 : ℤ) * dirichletEnergy H g := by
        intro e _
        have hp : posInd ω e ≤ 1 := by unfold posInd; split_ifs <;> norm_num
        have hsq_le : (g e.1.1 - g e.1.2) ^ 2 ≤ localDirichlet H e.1.1 g :=
          Finset.single_le_sum (f := fun y => (g e.1.1 - g y) ^ 2) (fun y _ => sq_nonneg _)
            ((SimpleGraph.mem_neighborFinset H _ _).mpr (hFH e.2.2.2))
        have hloc_e := hloc g hg e.1.1
        nlinarith [sq_nonneg (g e.1.1 - g e.1.2)]
      calc B₁ t ω g g
          ≤ ∑ _e ∈ Et t, (T ^ (-12 : ℤ) * dirichletEnergy H g) := Finset.sum_le_sum hterm
        _ = ((Et t).card : ℝ) * (T ^ (-12 : ℤ) * dirichletEnergy H g) := by simp
        _ ≤ (10 * (L_tr : ℝ)) * (T ^ (-12 : ℤ) * dirichletEnergy H g) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ts.trail_card_le t)
              (mul_nonneg (zpow_nonneg hT_pos.le _) (dirichletEnergy_nonneg H g))
        _ = M₁ * dirichletEnergy H g := by simp only [M₁]; ring)
    (fun g _ => by
      have hexp_sum : ∑ t : Fin ts.k, P.expect (fun ω => B₁ t ω g g) =
          (1 / 2 : ℝ) * ∑ e : E, (g e.1.1 - g e.1.2) ^ 2 := by
        have h1 : ∀ t : Fin ts.k, P.expect (fun ω => B₁ t ω g g) =
            ∑ e ∈ Et t, (1 / 2 : ℝ) * (g e.1.1 - g e.1.2) ^ 2 := fun t => by
          simp only [B₁]
          rw [P.expect_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hrew : (fun ω => posInd ω e * (g e.1.1 - g e.1.2) * (g e.1.1 - g e.1.2)) =
              fun ω => (g e.1.1 - g e.1.2) ^ 2 * posInd ω e := by ext ω; ring
          rw [hrew, P.expect_smul, hpos_expect e]; ring
        simp_rw [h1]
        simp only [Et]
        rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := ts.trailId) (f := fun e : E => (1 / 2 : ℝ) * (g e.1.1 - g e.1.2) ^ 2)
          (fun _ _ => Finset.mem_univ _), ← Finset.mul_sum]
      rw [hexp_sum]
      have hEF : ∑ e : E, (g e.1.1 - g e.1.2) ^ 2 ≤ dirichletEnergy H g := by
        have heq := hbip_sum (fun u v => if F.Adj u v then (g u - g v) ^ 2 else 0)
          (fun u v => by by_cases h : F.Adj u v; (simp [h, h.symm]; ring); (have h' : ¬ F.Adj v u := fun h' => h h'.symm; simp [h, h']))
          (fun u v h => by simp [h])
        have hE_eq : ∑ e : E, (g e.1.1 - g e.1.2) ^ 2 =
            (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
              (if F.Adj x y then (g x - g y) ^ 2 else 0) := by
          rw [heq]
          exact Finset.sum_congr rfl fun e _ => by simp [e.2.2.2]
        rw [hE_eq]
        unfold dirichletEnergy localDirichlet
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
          (by norm_num)
        split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      linarith [dirichletEnergy_nonneg H g])
  let bad2 : Finset (Fin ts.k → Bool) := Finset.univ.filter (fun ω : Fin ts.k → Bool =>
    ∃ g ∈ Spec.spectralSubspace H (1 / 8), (β / 2) * dirichletEnergy H g <
      |∑ t : Fin ts.k, (B₁ t ω g g - P.expect (fun ω' => B₁ t ω' g g))|)
  refine ⟨bad2, ?_, ?_⟩
  · -- Tail bound `< 1/4`.
    have hexp_ge : 2 * T + 4 ≤
        ((β / 2) / (1 : ℕ)) ^ 2 / (2 * (M₁ * 1 + M₁ * ((β / 2) / (1 : ℕ)) / 3)) := by
      simp only [Nat.cast_one, div_one]
      have hden_le : 2 * (M₁ * 1 + M₁ * (β / 2) / 3) ≤ 4 * M₁ := by nlinarith
      have hden_pos : 0 < 2 * (M₁ * 1 + M₁ * (β / 2) / 3) := by positivity
      have hstep1 : (β / 2) ^ 2 / (4 * M₁) ≤ (β / 2) ^ 2 / (2 * (M₁ * 1 + M₁ * (β / 2) / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      have hstep2 : 2 * T + 4 ≤ (β / 2) ^ 2 / (4 * M₁) := by
        have hM1_eq : 4 * M₁ = (40 * (L_tr : ℝ)) / T ^ 12 := by
          have hz : T ^ (-12 : ℤ) = (T ^ 12)⁻¹ := by
            rw [zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
          simp only [M₁, hz, div_eq_mul_inv]; ring
        rw [hM1_eq, div_div_eq_mul_div, le_div_iff₀ (by positivity)]
        have h1 : 40 * (L_tr : ℝ) ≤ (β / 2) ^ 2 * T := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (β / 2) ^ 2)).mp (by linarith : 40 * (L_tr : ℝ) / (β / 2) ^ 2 ≤ T)
          linarith
        have hT11 : (2 * T + 4) * T ≤ T ^ 12 := by
          have h4 : (4 : ℝ) ≤ T := hT
          have hT2 : 16 ≤ T ^ 2 := by nlinarith
          have hT4 : 256 ≤ T ^ 4 := by nlinarith
          have hT8 : 65536 ≤ T ^ 8 := by nlinarith
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * T + 4)
        have hmul2 := mul_le_mul_of_nonneg_left hT11 (sq_nonneg (β / 2))
        linarith
      exact le_trans hstep2 hstep1
    have hneg_le : -((β / 2) / (1 : ℕ)) ^ 2 /
        (2 * (M₁ * 1 + M₁ * ((β / 2) / (1 : ℕ)) / 3)) ≤ -(2 * T + 4) := by
      rw [neg_div]; linarith
    calc P.prob bad2
        ≤ 2 * ((1 : ℕ) : ℝ) * (Fintype.card V : ℝ) *
            Real.exp (-((β / 2) / (1 : ℕ)) ^ 2 /
              (2 * (M₁ * 1 + M₁ * ((β / 2) / (1 : ℕ)) / 3))) := h43_bound
      _ ≤ 2 * 1 * Real.exp T * Real.exp (-(2 * T + 4)) := by
          simp only [Nat.cast_one]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hV_card (by norm_num))
            (Real.exp_le_exp.mpr hneg_le) (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (-(T + 4)) := by
          rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ < 1 / 4 := two_mul_exp_neg_lt_quarter hT
  · intro ω hω g hg
    have hle : |∑ t : Fin ts.k, (B₁ t ω g g - P.expect (fun ω' => B₁ t ω' g g))| ≤
        (β / 2) * dirichletEnergy H g := by
      by_contra hgt
      push Not at hgt
      exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hgt⟩)
    rw [hsum_B₁_diff ω g, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle
    linarith

/-- Trail support `trailSupp54 ts x`: trails touching vertex `x`. -/
noncomputable def trailSupp54 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    {bp : BlockPartition H L R r}
    {F : SimpleGraph V} [DecidableRel F.Adj] {L_tr : ℕ}
    (ts : TrailSigning54 H L R bp F L_tr) (x : V) : Finset (Fin ts.k) := by
  classical
  exact (Finset.univ.filter (fun e : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R)) =>
    e.1.1 = x ∨ e.1.2 = x)).image ts.trailId

/-- Each vertex's trail support intersects at most `80 * D * L_tr` other vertices' trail supports. -/
lemma trailSupp54_dep_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    {bp : BlockPartition H L R r}
    {F : SimpleGraph V} [DecidableRel F.Adj] (hFH : F ≤ H)
    {D : ℝ} (hdeg : ∀ x : V, (H.degree x : ℝ) ≤ 4 * D)
    {L_tr : ℕ} (ts : TrailSigning54 H L R bp F L_tr) (x : V)
    [DecidablePred (fun y : V => ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y))] :
    ((Finset.univ.filter (fun y : V =>
      ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y))).card : ℝ) ≤ 80 * D * (L_tr : ℝ) := by
  let Sdep : Finset V := Finset.univ.filter (fun y : V =>
    ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y))
  change (Sdep.card : ℝ) ≤ 80 * D * (L_tr : ℝ)
  classical
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  let E := BipEdge F Lf Rf
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp huR).2
  have hsupp_card : (trailSupp54 ts x).card ≤ H.degree x := by
    calc (trailSupp54 ts x).card
        ≤ (Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x)).card := Finset.card_image_le
      _ ≤ (H.neighborFinset x).card := by
          refine Finset.card_le_card_of_injOn
            (fun e : E => if e.1.1 = x then e.1.2 else e.1.1) ?_ ?_
          · intro e he
            rcases (Finset.mem_filter.mp he).2 with h1 | h2
            · simp only [h1, ↓reduceIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
              exact hFH (h1 ▸ e.2.2.2)
            · have hne : e.1.1 ≠ x := fun h1 =>
                Finset.disjoint_left.mp hLR_disj (h1 ▸ e.2.1) (h2 ▸ e.2.2.1)
              simp only [hne, ↓reduceIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
              exact hFH (h2 ▸ e.2.2.2.symm)
          · intro e₁ he₁ e₂ he₂ heq
            rcases (Finset.mem_filter.mp he₁).2 with h1 | h1 <;>
            rcases (Finset.mem_filter.mp he₂).2 with h2 | h2
            · simp only [h1, h2, ↓reduceIte] at heq
              apply Subtype.ext; exact Prod.ext (h1.trans h2.symm) heq
            · exact False.elim (Finset.disjoint_left.mp hLR_disj (h1 ▸ e₁.2.1) (h2 ▸ e₂.2.2.1))
            · exact False.elim (Finset.disjoint_left.mp hLR_disj (h2 ▸ e₂.2.1) (h1 ▸ e₁.2.2.1))
            · have hn1 : e₁.1.1 ≠ x := fun h => Finset.disjoint_left.mp hLR_disj (h ▸ e₁.2.1) (h1 ▸ e₁.2.2.1)
              have hn2 : e₂.1.1 ≠ x := fun h => Finset.disjoint_left.mp hLR_disj (h ▸ e₂.2.1) (h2 ▸ e₂.2.2.1)
              simp only [hn1, hn2, ↓reduceIte] at heq
              apply Subtype.ext; exact Prod.ext heq (h1.trans h2.symm)
      _ = H.degree x := SimpleGraph.card_neighborFinset_eq_degree H x
  let vertsOf : Fin ts.k → Finset V := fun t =>
    (Finset.univ.filter (fun e : E => ts.trailId e = t)).biUnion (fun e => {e.1.1, e.1.2})
  have hverts_card : ∀ t : Fin ts.k, (vertsOf t).card ≤ 20 * L_tr := by
    intro t
    calc (vertsOf t).card
        ≤ ∑ e ∈ Finset.univ.filter (fun e : E => ts.trailId e = t), ({e.1.1, e.1.2} : Finset V).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : E => ts.trailId e = t), 2 :=
          Finset.sum_le_sum fun e _ => Finset.card_le_two
      _ = (Finset.univ.filter (fun e : E => ts.trailId e = t)).card * 2 := by simp
      _ ≤ (10 * L_tr) * 2 := Nat.mul_le_mul_right 2 (ts.trail_card_le t)
      _ = 20 * L_tr := by ring
  have hsub : Sdep ⊆ (trailSupp54 ts x).biUnion vertsOf := by
    intro y hy
    have hnd : ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y) := (Finset.mem_filter.mp hy).2
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨t, htx, hty⟩ := hnd
    refine Finset.mem_biUnion.mpr ⟨t, htx, ?_⟩
    obtain ⟨e, he_f, het⟩ := Finset.mem_image.mp hty
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, het⟩, ?_⟩
    rcases (Finset.mem_filter.mp he_f).2 with h1 | h2
    · simp [h1]
    · simp [h2]
  have hcard_nat : Sdep.card ≤ H.degree x * (20 * L_tr) := by
    calc Sdep.card
        ≤ ((trailSupp54 ts x).biUnion vertsOf).card := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ trailSupp54 ts x, (vertsOf t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ trailSupp54 ts x, (20 * L_tr) := Finset.sum_le_sum fun t _ => hverts_card t
      _ = (trailSupp54 ts x).card * (20 * L_tr) := by simp
      _ ≤ H.degree x * (20 * L_tr) := Nat.mul_le_mul_right _ hsupp_card
  have hcast : (Sdep.card : ℝ) ≤ (H.degree x : ℝ) * (20 * (L_tr : ℝ)) := by
    exact_mod_cast hcard_nat
  have h2 := mul_le_mul_of_nonneg_right (hdeg x) (by positivity : (0 : ℝ) ≤ 20 * (L_tr : ℝ))
  exact le_trans hcast (le_trans h2 (le_of_eq (by ring)))

/-- Pure real-analysis helper for the Event 3 Matrix-Bernstein tail exponent. -/
private lemma event3_tail_exp_ge {T β C3 : ℝ} (hT : 4 ≤ T) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hC3_ge1 : 1 ≤ C3) (hT_big : 4 / ((β ^ 2 / 2) / C3) ^ 2 + 10 ≤ T) :
    3 * T + 4 ≤
      ((β ^ 2 / 2) / C3) ^ 2 /
        (2 * (T ^ (-12 : ℤ) * (β ^ 2 / 2) + T ^ (-12 : ℤ) * ((β ^ 2 / 2) / C3) / 3)) := by
  have hT_pos : 0 < T := by linarith
  have hC3_pos : 0 < C3 := by linarith
  have hβ2_le : β ^ 2 / 2 ≤ 1 := by nlinarith
  have hε3_le1 : (β ^ 2 / 2) / C3 ≤ 1 := (div_le_one hC3_pos).mpr (le_trans hβ2_le hC3_ge1)
  have hM2_pos : 0 < T ^ (-12 : ℤ) := zpow_pos hT_pos _
  have hden_le : 2 * (T ^ (-12 : ℤ) * (β ^ 2 / 2) + T ^ (-12 : ℤ) * ((β ^ 2 / 2) / C3) / 3) ≤
      4 * T ^ (-12 : ℤ) := by nlinarith
  have hden_pos : 0 < 2 * (T ^ (-12 : ℤ) * (β ^ 2 / 2) +
      T ^ (-12 : ℤ) * ((β ^ 2 / 2) / C3) / 3) := by positivity
  have hstep1 : ((β ^ 2 / 2) / C3) ^ 2 / (4 * T ^ (-12 : ℤ)) ≤
      ((β ^ 2 / 2) / C3) ^ 2 /
        (2 * (T ^ (-12 : ℤ) * (β ^ 2 / 2) + T ^ (-12 : ℤ) * ((β ^ 2 / 2) / C3) / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hstep2 : 3 * T + 4 ≤ ((β ^ 2 / 2) / C3) ^ 2 / (4 * T ^ (-12 : ℤ)) := by
    have hM2_eq : 4 * T ^ (-12 : ℤ) = 4 / T ^ 12 := by
      have hz : T ^ (-12 : ℤ) = (T ^ 12)⁻¹ := by
        rw [zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
      rw [hz, div_eq_mul_inv]
    rw [hM2_eq, div_div_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 ≤ ((β ^ 2 / 2) / C3) ^ 2 * T := by
      have hpos : 0 < ((β ^ 2 / 2) / C3) ^ 2 := by positivity
      have hdiv : 4 / ((β ^ 2 / 2) / C3) ^ 2 ≤ T := by linarith
      linarith [(div_le_iff₀ hpos).mp hdiv]
    have hT11 : (3 * T + 4) * T ≤ T ^ 12 := by
      have hT2 : 16 ≤ T ^ 2 := by nlinarith
      have hT4 : 256 ≤ T ^ 4 := by nlinarith
      have hT8 : 65536 ≤ T ^ 8 := by nlinarith
      nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * T + 4)
    have hmul2 := mul_le_mul_of_nonneg_left hT11 (sq_nonneg ((β ^ 2 / 2) / C3))
    linarith
  exact le_trans hstep2 hstep1

/-- Per-vertex expectation bound for the squared signed gradient in Event 3. -/
private lemma event3_B2_expect_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    (bp : BlockPartition H L R r)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFH : F ≤ H)
    {L_tr : ℕ} (ts : TrailSigning54 H L R bp F L_tr)
    (x : V) (g : V → ℝ) :
    let P := FinProbSpace.pi (fun _ : Fin ts.k => fairCoin54)
    P.expect (fun ω => (1 / (H.degree x : ℝ)) *
      (∑ y ∈ H.neighborFinset x, ts.σ ω x y * (g x - g y)) *
      (∑ y ∈ H.neighborFinset x, ts.σ ω x y * (g x - g y))) ≤
      (10 * (L_tr : ℝ) / (H.degree x : ℝ)) * localDirichlet H x g := by
  classical
  intro P
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  let E := BipEdge F Lf Rf
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp huR).2
  let grad : (Fin ts.k → Bool) → ℝ := fun ω =>
    ∑ y ∈ H.neighborFinset x, ts.σ ω x y * (g x - g y)
  let Ex : Fin ts.k → Finset E := fun t =>
    Finset.univ.filter (fun e : E => ts.trailId e = t ∧ (e.1.1 = x ∨ e.1.2 = x))
  let other : E → V := fun e => if e.1.1 = x then e.1.2 else e.1.1
  let a : Fin ts.k → ℝ := fun t => ∑ e ∈ Ex t, ts.baseSign e * (g x - g (other e))
  have hgrad_split : ∀ ω : Fin ts.k → Bool,
      grad ω = ∑ t : Fin ts.k, (if ω t then (1 : ℝ) else -1) * a t := by
    intro ω
    have h1 : grad ω =
        ∑ y ∈ (H.neighborFinset x).filter (fun y => F.Adj x y), ts.σ ω x y * (g x - g y) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
      have hnotF : ¬ F.Adj x y := fun hF => hy (Finset.mem_filter.mpr ⟨‹_›, hF⟩)
      rw [ts.σ_off_F ω x y hnotF, zero_mul]
    have h2 : ∑ y ∈ (H.neighborFinset x).filter (fun y => F.Adj x y),
          ts.σ ω x y * (g x - g y) =
        ∑ e ∈ Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x),
          ts.σ ω e.1.1 e.1.2 * (g x - g (other e)) := by
      symm
      refine Finset.sum_bij (fun e _ => other e) ?_ ?_ ?_ ?_
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with h1 | h2
        · simp only [other, h1, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          have hF : F.Adj x e.1.2 := h1 ▸ e.2.2.2
          exact ⟨hFH hF, hF⟩
        · have hne : e.1.1 ≠ x := fun h1 =>
            Finset.disjoint_left.mp hLR_disj (h1 ▸ e.2.1) (h2 ▸ e.2.2.1)
          simp only [other, hne, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          have hF : F.Adj x e.1.1 := h2 ▸ e.2.2.2.symm
          exact ⟨hFH hF, hF⟩
      · intro e₁ he₁ e₂ he₂ heq
        rcases (Finset.mem_filter.mp he₁).2 with h1 | h1 <;>
        rcases (Finset.mem_filter.mp he₂).2 with h2 | h2
        · simp only [other, h1, h2, ↓reduceIte] at heq
          apply Subtype.ext; exact Prod.ext (h1.trans h2.symm) heq
        · exact False.elim (Finset.disjoint_left.mp hLR_disj (h1 ▸ e₁.2.1) (h2 ▸ e₂.2.2.1))
        · exact False.elim (Finset.disjoint_left.mp hLR_disj (h2 ▸ e₂.2.1) (h1 ▸ e₁.2.2.1))
        · have hn1 : e₁.1.1 ≠ x := fun h => Finset.disjoint_left.mp hLR_disj (h ▸ e₁.2.1) (h1 ▸ e₁.2.2.1)
          have hn2 : e₂.1.1 ≠ x := fun h => Finset.disjoint_left.mp hLR_disj (h ▸ e₂.2.1) (h2 ▸ e₂.2.2.1)
          simp only [other, hn1, hn2, ↓reduceIte] at heq
          apply Subtype.ext; exact Prod.ext heq (h1.trans h2.symm)
      · intro y hy
        have hF : F.Adj x y := (Finset.mem_filter.mp hy).2
        rcases bp.bipartite.edges_between (hFH hF) with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
        · let e : E := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR⟩, hF⟩
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simp [other, e]⟩
        · let e : E := ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, hF.symm⟩
          have hne : y ≠ x := hF.ne'
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, by simp [other, e, hne]⟩
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with h1 | h2
        · simp only [other, h1, ↓reduceIte]
        · have hne : e.1.1 ≠ x := fun h1 =>
            Finset.disjoint_left.mp hLR_disj (h1 ▸ e.2.1) (h2 ▸ e.2.2.1)
          simp only [other, hne, ↓reduceIte]
          rw [← h2, ts.σ_symm]
    rw [h1, h2]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := ts.trailId)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfilt : (Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x)).filter
        (fun e : E => ts.trailId e = t) = Ex t := by ext e; simp [Ex, and_comm]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [ts.σ_edge_eq ω e, (Finset.mem_filter.mp he).2.1]
    ring
  have hexp_sq : P.expect (fun ω => (grad ω) ^ 2) = ∑ t : Fin ts.k, (a t) ^ 2 := by
    have hexp_expand : ∀ ω : Fin ts.k → Bool,
        (grad ω) ^ 2 = ∑ t₁ : Fin ts.k, ∑ t₂ : Fin ts.k,
          ((if ω t₁ then (1 : ℝ) else -1) * (if ω t₂ then (1 : ℝ) else -1)) * (a t₁ * a t₂) := by
      intro ω
      rw [hgrad_split ω, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ => by ring
    simp_rw [hexp_expand, P.expect_sum]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_eq_single t₁]
    · have hsq1 : ∀ ω : Fin ts.k → Bool,
          ((if ω t₁ then (1 : ℝ) else -1) * (if ω t₁ then (1 : ℝ) else -1)) * (a t₁ * a t₁) =
            (a t₁) ^ 2 := fun ω => by by_cases h : ω t₁ <;> simp [h, sq]
      simp_rw [hsq1, P.expect_const]
    · intro t₂ _ hne
      have hrew : (fun ω : Fin ts.k → Bool =>
          ((if ω t₁ then (1 : ℝ) else -1) * (if ω t₂ then (1 : ℝ) else -1)) * (a t₁ * a t₂)) =
          fun ω => (a t₁ * a t₂) * ((if ω t₁ then (1 : ℝ) else -1) * (if ω t₂ then (1 : ℝ) else -1)) := by
        ext ω; ring
      rw [hrew, P.expect_smul]
      have hfac := FinProbSpace.pi_expect_mul_of_disjoint_support
        (fun _ : Fin ts.k => fairCoin54) (Finset.disjoint_singleton.mpr hne.symm)
        (g₁ := fun ω : Fin ts.k → Bool => if ω t₁ then (1 : ℝ) else -1)
        (g₂ := fun ω : Fin ts.k → Bool => if ω t₂ then (1 : ℝ) else -1)
        (fun ω₁ ω₂ h => by rw [h t₁ (Finset.mem_singleton_self t₁)])
        (fun ω₁ ω₂ h => by rw [h t₂ (Finset.mem_singleton_self t₂)])
      change (a t₁ * a t₂) * (FinProbSpace.pi (fun _ : Fin ts.k => fairCoin54)).expect _ = 0
      rw [hfac, FinProbSpace.pi_expect_coord (fun _ : Fin ts.k => fairCoin54) t₁
        (fun b : Bool => if b then (1 : ℝ) else -1),
        fairCoin54_expect_sign, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ t₁) h
  have hsum_a_sq : ∑ t : Fin ts.k, (a t) ^ 2 ≤ 10 * (L_tr : ℝ) * localDirichlet H x g := by
    have ha_le : ∀ t : Fin ts.k,
        (a t) ^ 2 ≤ (10 * (L_tr : ℝ)) * ∑ e ∈ Ex t, (g x - g (other e)) ^ 2 := by
      intro t
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ex t)
        (fun e => ts.baseSign e) (fun e => g x - g (other e))
      have hunit : ∑ e ∈ Ex t, (ts.baseSign e) ^ 2 = ((Ex t).card : ℝ) := by
        have h1 : ∀ e : E, (ts.baseSign e) ^ 2 = 1 := fun e => by
          rcases ts.baseSign_unit e with h | h <;> simp [h]
        simp [h1]
      rw [hunit] at hcs
      have hcard : ((Ex t).card : ℝ) ≤ 10 * (L_tr : ℝ) := by
        have hsub : Ex t ⊆ Finset.univ.filter (fun e : E => ts.trailId e = t) := by
          intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
        exact_mod_cast le_trans (Finset.card_le_card hsub) (ts.trail_card_le t)
      exact le_trans hcs (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have htot_e : ∑ t : Fin ts.k, ∑ e ∈ Ex t, (g x - g (other e)) ^ 2 ≤ localDirichlet H x g := by
      have hfib : ∑ t : Fin ts.k, ∑ e ∈ Ex t, (g x - g (other e)) ^ 2 =
          ∑ e ∈ Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x), (g x - g (other e)) ^ 2 := by
        have hfilt_eq : ∀ t : Fin ts.k,
            Ex t = (Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x)).filter
              (fun e : E => ts.trailId e = t) := fun t => by ext e; simp [Ex, and_comm]
        simp_rw [hfilt_eq]
        exact Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x))
          (t := Finset.univ) (g := ts.trailId)
          (f := fun e : E => (g x - g (other e)) ^ 2) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      have himg : (Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x)).image other ⊆
          H.neighborFinset x := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
        rcases (Finset.mem_filter.mp he).2 with h1 | h2
        · simp only [other, h1, ↓reduceIte, SimpleGraph.mem_neighborFinset]
          exact hFH (h1 ▸ e.2.2.2)
        · have hne : e.1.1 ≠ x := fun h1 =>
            Finset.disjoint_left.mp hLR_disj (h1 ▸ e.2.1) (h2 ▸ e.2.2.1)
          simp only [other, hne, ↓reduceIte, SimpleGraph.mem_neighborFinset]
          exact hFH (h2 ▸ e.2.2.2.symm)
      have hinjOn : Set.InjOn other ↑(Finset.univ.filter (fun e : E => e.1.1 = x ∨ e.1.2 = x)) := by
        intro e₁ he₁ e₂ he₂ heq
        rcases (Finset.mem_filter.mp he₁).2 with h1 | h1 <;>
        rcases (Finset.mem_filter.mp he₂).2 with h2 | h2
        · simp only [other, h1, h2, ↓reduceIte] at heq
          apply Subtype.ext; exact Prod.ext (h1.trans h2.symm) heq
        · exact False.elim (Finset.disjoint_left.mp hLR_disj (h1 ▸ e₁.2.1) (h2 ▸ e₂.2.2.1))
        · exact False.elim (Finset.disjoint_left.mp hLR_disj (h2 ▸ e₂.2.1) (h1 ▸ e₁.2.2.1))
        · have hn1 : e₁.1.1 ≠ x := fun h => Finset.disjoint_left.mp hLR_disj (h ▸ e₁.2.1) (h1 ▸ e₁.2.2.1)
          have hn2 : e₂.1.1 ≠ x := fun h => Finset.disjoint_left.mp hLR_disj (h ▸ e₂.2.1) (h2 ▸ e₂.2.2.1)
          simp only [other, hn1, hn2, ↓reduceIte] at heq
          apply Subtype.ext; exact Prod.ext heq (h1.trans h2.symm)
      unfold localDirichlet
      rw [← Finset.sum_image (f := fun y => (g x - g y) ^ 2) hinjOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
    calc ∑ t : Fin ts.k, (a t) ^ 2
        ≤ ∑ t : Fin ts.k, (10 * (L_tr : ℝ)) * ∑ e ∈ Ex t, (g x - g (other e)) ^ 2 :=
          Finset.sum_le_sum fun t _ => ha_le t
      _ = (10 * (L_tr : ℝ)) * ∑ t : Fin ts.k, ∑ e ∈ Ex t, (g x - g (other e)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 10 * (L_tr : ℝ) * localDirichlet H x g :=
          mul_le_mul_of_nonneg_left htot_e (by positivity)
  have hrew : (fun ω : Fin ts.k → Bool => (1 / (H.degree x : ℝ)) * grad ω * grad ω) =
      fun ω => (1 / (H.degree x : ℝ)) * (grad ω) ^ 2 := by ext ω; ring
  change P.expect (fun ω => (1 / (H.degree x : ℝ)) * grad ω * grad ω) ≤ _
  rw [hrew, P.expect_smul, hexp_sq]
  have hmul := mul_le_mul_of_nonneg_left hsum_a_sq (by positivity : (0 : ℝ) ≤ 1 / (H.degree x : ℝ))
  exact le_trans hmul (le_of_eq (by ring))

/-- Event 3: with failure probability `< 1/4`, every `g ∈ Spec.spectralSubspace H (1/8)`
satisfies `∑_x (1 / d_x) (∑_{y ~ x} σ_{xy} (g_x - g_y))^2 <= beta^2 * E(g)`. -/
lemma event3_grad_sq_on_L_prob_lt {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (h43 : Conc43Hyp54)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    (bp : BlockPartition H L R r)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFH : F ≤ H)
    {C_P T D β : ℝ} (hD : 0 < D) (hβ : 0 < β) (hβ1 : β ≤ 1) (hT : 4 ≤ T)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hP : ConditionP H C_P T)
    (hdeg : ∀ x : V, D / 4 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 4 * D)
    (hloc : ∀ g ∈ Spec.spectralSubspace H (1 / 8), ∀ x : V,
      localDirichlet H x g ≤ T ^ (-12 : ℤ) * dirichletEnergy H g)
    {L_tr : ℕ} (hL_tr : 1 ≤ L_tr)
    (hmean_ok : 80 * (L_tr : ℝ) / D ≤ β ^ 2 / 2)
    (hT_cls : ((80 * Nat.ceil D * L_tr + 1 : ℕ) : ℝ) ≤ T)
    (hT_big : 4 / ((β ^ 2 / 2) / ((80 * Nat.ceil D * L_tr + 1 : ℕ) : ℝ)) ^ 2 + 10 ≤ T)
    (ts : TrailSigning54 H L R bp F L_tr) :
    let P := FinProbSpace.pi (fun _ : Fin ts.k => fairCoin54)
    ∃ bad3 : Finset (Fin ts.k → Bool),
      P.prob bad3 < 1 / 4 ∧
      ∀ ω : Fin ts.k → Bool, ω ∉ bad3 →
        ∀ g ∈ Spec.spectralSubspace H (1 / 8),
          ∑ x : V, (1 / (H.degree x : ℝ)) *
            (∑ y ∈ H.neighborFinset x, ts.σ ω x y * (g x - g y)) ^ 2 ≤
            β ^ 2 * dirichletEnergy H g := by
  classical
  intro P
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x => by
    have h1 : (0 : ℝ) < (H.degree x : ℝ) := by linarith [(hdeg x).1]
    exact_mod_cast h1
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  let E := BipEdge F Lf Rf
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp huR).2
  -- Define quadratic forms `B₂ x ω f g`.
  let grad : V → (Fin ts.k → Bool) → (V → ℝ) → ℝ := fun x ω f =>
    ∑ y ∈ H.neighborFinset x, ts.σ ω x y * (f x - f y)
  let B₂ : V → (Fin ts.k → Bool) → (V → ℝ) → (V → ℝ) → ℝ := fun x ω f g =>
    (1 / (H.degree x : ℝ)) * grad x ω f * grad x ω g
  -- Each `B₂ x ω` depends only on `trailSupp54 ts x`.
  have hB₂_supp : ∀ x : V, ∀ ω₁ ω₂ : Fin ts.k → Bool,
      (∀ t ∈ trailSupp54 ts x, ω₁ t = ω₂ t) → B₂ x ω₁ = B₂ x ω₂ := by
    intro x ω₁ ω₂ hagree
    ext f g
    have hgrad_eq : ∀ u : V → ℝ, grad x ω₁ u = grad x ω₂ u := fun u => by
      refine Finset.sum_congr rfl fun y hy => ?_
      congr 1
      by_cases hF : F.Adj x y
      · rcases bp.bipartite.edges_between (hFH hF) with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
        · let e : E := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR⟩, hF⟩
          have ht : ts.trailId e ∈ trailSupp54 ts x :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
          rw [ts.σ_edge_eq ω₁ e, ts.σ_edge_eq ω₂ e, hagree (ts.trailId e) ht]
        · let e : E := ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR⟩, hF.symm⟩
          have ht : ts.trailId e ∈ trailSupp54 ts x :=
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, rfl⟩
          rw [ts.σ_symm ω₁ x y, ts.σ_symm ω₂ x y, ts.σ_edge_eq ω₁ e, ts.σ_edge_eq ω₂ e,
            hagree (ts.trailId e) ht]
      · rw [ts.σ_off_F ω₁ x y hF, ts.σ_off_F ω₂ x y hF]
    simp only [B₂, hgrad_eq f, hgrad_eq g]
  -- Greedy color the trail-sharing dependency graph on `V`.
  let Δ_dep : ℕ := 80 * Nat.ceil D * L_tr
  let Gdep : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y)
      symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun h => hnd h.symm⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hGdep_deg : ∀ x : V, Gdep.degree x ≤ Δ_dep := by
    intro x
    have hsub : Gdep.neighborFinset x ⊆
        Finset.univ.filter (fun y : V => ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y)) := by
      intro y hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((SimpleGraph.mem_neighborFinset Gdep x y).mp hy).2⟩
    have h1 : ((Gdep.degree x : ℕ) : ℝ) ≤ 80 * D * (L_tr : ℝ) := by
      calc (Gdep.degree x : ℝ) = ((Gdep.neighborFinset x).card : ℝ) := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ ((Finset.univ.filter (fun y : V =>
              ¬ Disjoint (trailSupp54 ts x) (trailSupp54 ts y))).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ 80 * D * (L_tr : ℝ) := trailSupp54_dep_card_le hFH (fun u => (hdeg u).2) ts x
    have h2 : 80 * D * (L_tr : ℝ) ≤ (Δ_dep : ℝ) := by
      simp only [Δ_dep, Nat.cast_mul, Nat.cast_ofNat]
      have hceil : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
      have hL0 : (0 : ℝ) ≤ (L_tr : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast le_trans h1 h2
  obtain ⟨cls, hcls⟩ := greedy_coloring_of_maxDegree_le Gdep hGdep_deg
  -- Pointwise upper bound `B₂ x ω g g <= localDirichlet H x g`.
  have hB₂_pt : ∀ x ω (g : V → ℝ), B₂ x ω g g ≤ localDirichlet H x g := by
    intro x ω g
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (H.neighborFinset x)
      (fun y => ts.σ ω x y) (fun y => g x - g y)
    have hσ_sq : ∑ y ∈ H.neighborFinset x, (ts.σ ω x y) ^ 2 ≤ (H.degree x : ℝ) := by
      calc ∑ y ∈ H.neighborFinset x, (ts.σ ω x y) ^ 2
          ≤ ∑ _y ∈ H.neighborFinset x, (1 : ℝ) := by
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hF : F.Adj x y
            · rcases ts.σ_on_F ω x y hF with h | h <;> simp [h]
            · simp [ts.σ_off_F ω x y hF]
        _ = (H.degree x : ℝ) := by simp [SimpleGraph.card_neighborFinset_eq_degree]
    have hdx_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    have hsq_le : (grad x ω g) ^ 2 ≤ (H.degree x : ℝ) * localDirichlet H x g :=
      le_trans hcs (mul_le_mul_of_nonneg_right hσ_sq (localDirichlet_nonneg H x g))
    have hB2_eq : B₂ x ω g g = (1 / (H.degree x : ℝ)) * (grad x ω g) ^ 2 := by
      simp only [B₂]; ring
    rw [hB2_eq]
    calc (1 / (H.degree x : ℝ)) * (grad x ω g) ^ 2
        ≤ (1 / (H.degree x : ℝ)) * ((H.degree x : ℝ) * localDirichlet H x g) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = localDirichlet H x g := by field_simp [hdx_pos.ne']
  -- Expectation bound `P.expect (B₂ x · g g) <= (10 * L_tr / d_x) * localDirichlet H x g`.
  have hB₂_exp : ∀ x (g : V → ℝ),
      P.expect (fun ω => B₂ x ω g g) ≤
        (10 * (L_tr : ℝ) / (H.degree x : ℝ)) * localDirichlet H x g :=
    fun x g => event3_B2_expect_le H L R bp F hFH ts x g
  -- Total mean bound `∑ x, E[B₂ x · g g] <= (β^2 / 2) * dirichletEnergy H g`.
  have hB₂_mean : ∀ g : V → ℝ,
      ∑ x : V, P.expect (fun ω => B₂ x ω g g) ≤ (β ^ 2 / 2) * dirichletEnergy H g := by
    intro g
    have hstep : ∑ x : V, P.expect (fun ω => B₂ x ω g g) ≤
        (80 * (L_tr : ℝ) / D) * dirichletEnergy H g := by
      calc ∑ x : V, P.expect (fun ω => B₂ x ω g g)
          ≤ ∑ x : V, (10 * (L_tr : ℝ) / (H.degree x : ℝ)) * localDirichlet H x g :=
            Finset.sum_le_sum fun x _ => hB₂_exp x g
        _ ≤ ∑ x : V, (40 * (L_tr : ℝ) / D) * localDirichlet H x g := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (localDirichlet_nonneg H x g)
            have h1 : 10 * (L_tr : ℝ) / (H.degree x : ℝ) ≤ 10 * (L_tr : ℝ) / (D / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) (hdeg x).1
            have h2 : 10 * (L_tr : ℝ) / (D / 4) = 40 * (L_tr : ℝ) / D := by field_simp [hD.ne']; ring
            linarith
        _ = (40 * (L_tr : ℝ) / D) * ∑ x : V, localDirichlet H x g := (Finset.mul_sum _ _ _).symm
        _ = (80 * (L_tr : ℝ) / D) * dirichletEnergy H g := by unfold dirichletEnergy; ring
    exact le_trans hstep (mul_le_mul_of_nonneg_right hmean_ok (dirichletEnergy_nonneg H g))
  -- Apply `h43` with `C_cls = Δ_dep + 1`, `M = T^(-12)`, `C_mean = β^2 / 2`, `ε = β^2 / 2`.
  have hT_pos : 0 < T := by linarith
  have h43_bound := h43 H (1 / 8) hP hdeg_pos P B₂
    (fun x ω f g => by simp only [B₂]; ring)
    (fun x ω f₁ f₂ g => by
      have hga : grad x ω (f₁ + f₂) = grad x ω f₁ + grad x ω f₂ := by
        simp only [grad, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp only [B₂, hga]; ring)
    (fun x ω c f g => by
      have hgs : grad x ω (c • f) = c * grad x ω f := by
        simp only [grad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp only [B₂, hgs]; ring)
    (fun x ω g c => by
      have hsh : grad x ω (fun v => g v + c) = grad x ω g :=
        Finset.sum_congr rfl fun y _ => by ring
      simp only [B₂, hsh])
    (fun x ω g _ => by
      have hsq : 0 ≤ grad x ω g * grad x ω g := mul_self_nonneg _
      have hd : (0 : ℝ) ≤ 1 / (H.degree x : ℝ) := by positivity
      simp only [B₂]; nlinarith)
    (C_cls := Δ_dep + 1) (Nat.succ_pos Δ_dep) cls
    (fun c v => by
      let S := Finset.univ.filter (fun x : V => cls x = c)
      let v' : V → (V → ℝ) → (V → ℝ) → ℝ := fun x =>
        if h : x ∈ S then v ⟨x, h⟩ else fun _ _ => 0
      have h1 := pi_prob_forall_eq_of_disjoint_supp (fun _ : Fin ts.k => fairCoin54)
        S B₂ (trailSupp54 ts)
        (fun x _ ω₁ ω₂ h => hB₂_supp x ω₁ ω₂ h)
        (fun x₁ hx₁ x₂ hx₂ hne => by
          by_contra hnd
          have hadj : Gdep.Adj x₁ x₂ := ⟨hne, hnd⟩
          exact hcls x₁ x₂ hadj ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm))
        v'
      refine Eq.trans ?_ (Eq.trans h1 ?_)
      · congr 1
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h j hj
          dsimp only [v']
          rw [dite_eq_left hj]
          exact h ⟨j, hj⟩
        · intro h ⟨j, hj⟩
          have h' := h j hj
          dsimp only [v'] at h'
          rwa [dite_eq_left hj] at h'
      · rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [v']
        rw [dite_eq_left j.2])
    (M := T ^ (-12 : ℤ)) (zpow_pos hT_pos _) (C_mean := β ^ 2 / 2) (by positivity)
    (ε := β ^ 2 / 2) (by positivity)
    (fun x ω g hg => le_trans (hB₂_pt x ω g) (hloc g hg x))
    (fun g _ => hB₂_mean g)
  let bad3 : Finset (Fin ts.k → Bool) := Finset.univ.filter (fun ω : Fin ts.k → Bool =>
    ∃ g ∈ Spec.spectralSubspace H (1 / 8), (β ^ 2 / 2) * dirichletEnergy H g <
      |∑ x : V, (B₂ x ω g g - P.expect (fun ω' => B₂ x ω' g g))|)
  refine ⟨bad3, ?_, ?_⟩
  · -- Tail bound `< 1/4`.
    set C3 : ℝ := ((Δ_dep + 1 : ℕ) : ℝ)
    have hC3_ge1 : 1 ≤ C3 := by
      simp only [C3, Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) Δ_dep]
    have hC3_le_exp : C3 ≤ Real.exp T := le_trans hT_cls (by linarith [Real.add_one_le_exp T])
    have hexp_ge := event3_tail_exp_ge hT hβ hβ1 hC3_ge1 hT_big
    have hneg_le : -((β ^ 2 / 2) / C3) ^ 2 /
        (2 * (T ^ (-12 : ℤ) * (β ^ 2 / 2) + T ^ (-12 : ℤ) * ((β ^ 2 / 2) / C3) / 3)) ≤
        -(3 * T + 4) := by
      rw [neg_div]; linarith
    calc P.prob bad3
        ≤ 2 * C3 * (Fintype.card V : ℝ) *
            Real.exp (-((β ^ 2 / 2) / C3) ^ 2 /
              (2 * (T ^ (-12 : ℤ) * (β ^ 2 / 2) + T ^ (-12 : ℤ) * ((β ^ 2 / 2) / C3) / 3))) :=
          h43_bound
      _ ≤ 2 * Real.exp T * Real.exp T * Real.exp (-(3 * T + 4)) := by
          have hpre : 2 * C3 * (Fintype.card V : ℝ) ≤ 2 * Real.exp T * Real.exp T :=
            mul_le_mul (mul_le_mul_of_nonneg_left hC3_le_exp (by norm_num)) hV_card
              (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul hpre (Real.exp_le_exp.mpr hneg_le) (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (-(T + 4)) := by
          rw [mul_assoc 2 (Real.exp T), mul_assoc 2, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ < 1 / 4 := two_mul_exp_neg_lt_quarter hT
  · intro ω hω g hg
    have hle : |∑ x : V, (B₂ x ω g g - P.expect (fun ω' => B₂ x ω' g g))| ≤
        (β ^ 2 / 2) * dirichletEnergy H g := by
      by_contra hgt
      push Not at hgt
      exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hgt⟩)
    have hsum_eq : ∑ x : V, B₂ x ω g g =
        (∑ x : V, P.expect (fun ω' => B₂ x ω' g g)) +
          ∑ x : V, (B₂ x ω g g - P.expect (fun ω' => B₂ x ω' g g)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hrew : ∑ x : V, (1 / (H.degree x : ℝ)) *
        (∑ y ∈ H.neighborFinset x, ts.σ ω x y * (g x - g y)) ^ 2 = ∑ x : V, B₂ x ω g g :=
      Finset.sum_congr rfl fun x _ => by simp only [B₂, grad]; ring
    rw [hrew, hsum_eq]
    have h1 := (abs_le.mp hle).2
    have h2 := hB₂_mean g
    linarith


end Conjectures.Erdos.P585
