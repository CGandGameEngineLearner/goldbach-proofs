import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Order.Zorn
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.Analysis.Nonarchimedean.NormedSpace.HahnBanach
section
/-!
# Nonarchimedean completeness and Hahn–Banach

Finite-dimensional ultrametric spaces inherit completeness and spherical
completeness from the scalar field. Maps into a spherically complete space
extend from a subspace with the same norm bound. For a complete target,
countably many additional vectors of dense span suffice for an extension
with an arbitrarily small loss in the bound.

A projection which need only be contractive on a prescribed finite family
exists without completeness or a restriction on dimension.
-/

section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open Module IsUltrametricDist

section Complete

variable {K E : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

/-- Transfer a nested balls property of sequences from `K` to `E`. -/
private lemma finite_nested {ι : Type*} [Fintype ι] {b : Basis ι K E}
    {C D : ℝ} (hb : NearOrthogonal K C b) (hD : 0 ≤ D)
    (hK : ∀ (c : ℕ → K) (r : ℕ → ℝ),
      (∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) → ∃ x, ∀ i, dist x (c i) ≤ D * r i)
    (c : ℕ → E) (r : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∃ x, ∀ i, dist x (c i) ≤ (D*C) * r i := by
  have hnonneg (i : ℕ) : 0 ≤ (D*C) * r i :=
    mul_nonneg (mul_nonneg hD hb.nonneg) (dist_nonneg.trans (h i i le_rfl))
  have hcoord (k : ι) : ∃ x, ∀ i, dist x (b.repr (c i) k) * ‖b k‖ ≤ (D*C) * r i := by
    rcases (norm_nonneg (b k)).eq_or_lt with he|hp
    · exact ⟨0, fun i => by rw [← he, mul_zero]; exact hnonneg i⟩
    obtain ⟨x, hx⟩ := hK (fun i => b.repr (c i) k) (fun i => C * r i / ‖b k‖) (by
      intro i j hij
      rw [le_div_iff₀ hp, dist_eq_norm, ← Finsupp.sub_apply, ← map_sub]
      refine (hb.bound_repr _ _).trans ?_
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (h i j hij) hb.nonneg)
    refine ⟨x, fun i => ?_⟩
    rw [← le_div_iff₀ hp, mul_assoc, mul_div_assoc]
    exact hx i
  choose x hx using hcoord
  refine ⟨∑ k, x k • b k, fun i => ?_⟩
  rw [dist_eq_norm, ← b.sum_repr (c i), ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (hnonneg i) fun k _ => ?_
  rw [← sub_smul, norm_smul, ← dist_eq_norm]
  exact hx k i

private lemma compatible_of_nested {X : Type*} [PseudoMetricSpace X]
    {c : ℕ → X} {r : ℕ → ℝ} (h : ∀ i j, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∀ i j, dist (c i) (c j) ≤ max (r i) (r j) := by
  intro i j
  rcases le_total i j with hij|hji
  · exact le_max_of_le_left (h i j hij)
  · rw [dist_comm]
    exact le_max_of_le_right (h j i hji)

variable (K E) [IsUltrametricDist K] [FiniteDimensional K E]

/-- Finite-dimensional seminormed spaces over a complete field are complete. -/
theorem finiteDimensional_complete [CompleteSpace K] : CompleteSpace E := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E one_lt_two
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr
  intro c hc
  obtain ⟨x, hx⟩ := finite_nested hb zero_le_two
    (fun _ _ h => exists_approx_center one_lt_two _ _ (compatible_of_nested h))
    c r (fun i j hij => (hc _ _ _ le_rfl hij).le)
  refine ⟨x, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have ht := hr'.const_mul (2*2 : ℝ)
  rw [mul_zero] at ht
  exact ((tendsto_order.mp ht).2 _ hε).mono fun i hi => by
    rw [dist_comm]
    exact (hx i).trans_lt hi

/-- Over a spherically complete field, finite-dimensional seminormed spaces too
are spherically complete. -/
theorem finiteDimensional_sphericallyComplete [SphericallyComplete K] :
    SphericallyComplete E := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  constructor
  intro c r _ h
  simpa only [one_mul] using finite_nested hb zero_le_one
    (fun _ _ h' => by
      simp only [one_mul]
      exact SphericallyComplete.exists_dist_le _ _ (compatible_of_nested h')) c r h

end Complete

section Extension

variable {K E F : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [SeminormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F]
  [CompleteSpace F]

private def Controlled (f : E →ₗ.[K] F) (C : ℝ) : Prop :=
  ∀ z : f.domain, ‖f z‖ ≤ C * ‖(z : E)‖

omit [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace F] in
private lemma Controlled.mono {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (h : C ≤ D) : Controlled f D :=
  fun z => (hf z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma exists_value {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (h : 1 < D ∨ SphericallyComplete F ∨ Dense (f.domain : Set E))
    (x : E) :
    ∃ y, ∀ z : f.domain, dist y (f z) ≤ D * (C * dist x (z : E)) := by
  let r (z : E) := C * dist x z
  have hdist (z w : f.domain) : dist (f z) (f w) ≤ max (r z) (r w) := by
    rw [dist_eq_norm, ← f.map_sub]
    refine (hf _).trans ?_
    rw [Submodule.coe_sub, ← dist_eq_norm]
    dsimp only [r]
    rw [← mul_max_of_nonneg _ _ hC]
    exact mul_le_mul_of_nonneg_left ((IsUltrametricDist.dist_triangle_max _ x _).trans
      (by rw [dist_comm _ x])) hC
  rcases hD.eq_or_lt with he|hlt
  · subst D
    simp only [one_mul]
    rcases h.resolve_left (lt_irrefl _) with hs|hd
    · exact SphericallyComplete.exists_dist_le f (fun z => r z) hdist
    -- Density improves an approximate center to an exact one
    obtain ⟨y, hy⟩ := exists_approx_center one_lt_two f (fun z => r z) hdist
    refine ⟨y, fun z => ?_⟩
    have ha (w : E) (hw : w ∈ f.domain) :
        dist y (f z) ≤ max (2 * r w) (max (r w) (r z)) :=
      (IsUltrametricDist.dist_triangle_max _ (f ⟨w, hw⟩) _).trans
        (max_le_max (hy ⟨w, hw⟩) (hdist ⟨w, hw⟩ z))
    have hr : Continuous r := continuous_const.mul (continuous_const.dist continuous_id)
    have := le_on_closure ha continuousOn_const
      (((continuous_const.mul hr).max (hr.max continuous_const)).continuousOn) (hd x)
    have hz := mul_nonneg hC (dist_nonneg (x := x) (y := (z : E)))
    simpa only [r, dist_self, mul_zero, max_eq_right hz] using this
  · exact exists_approx_center hlt f (fun z => r z) hdist

private lemma extension_step {f : E →ₗ.[K] F} {C D : ℝ} (hf : Controlled f C)
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (h : 1 < D ∨ SphericallyComplete F ∨ Dense (f.domain : Set E))
    {x : E} (hx : x ∉ f.domain) :
    ∃ g, f ≤ g ∧ x ∈ g.domain ∧ Controlled g (D * C) := by
  obtain ⟨y, hy⟩ := exists_value hf hC hD h x
  refine ⟨f.supSpanSingleton x y hx, ?_,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), ?_⟩
  · refine ⟨le_sup_left, ?_⟩
    rintro ⟨z, hz⟩ ⟨w, hw⟩ hzw
    change z = w at hzw
    subst w
    exact (f.supSpanSingleton_apply_mk_of_mem y hx hz).symm
  rintro ⟨z, hz⟩
  change z ∈ f.domain ⊔ Submodule.span K ({x} : Set E) at hz
  obtain ⟨w, hw, z', hz', rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  rw [f.supSpanSingleton_apply_mk _ _ _ w hw a, RingHom.id_apply]
  change ‖f ⟨w, hw⟩ + a • y‖ ≤ _ * ‖w + a • x‖
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul, add_zero]
    exact hf.mono (le_mul_of_one_le_left hC hD) ⟨_, hw⟩
  specialize hy (-(a⁻¹ • (⟨w, hw⟩ : f.domain)))
  rw [dist_eq_norm, dist_eq_norm, f.map_neg, f.map_smul,
    Submodule.coe_neg, Submodule.coe_smul_of_tower,
    sub_neg_eq_add, sub_neg_eq_add] at hy
  have h' := mul_le_mul_of_nonneg_left hy (norm_nonneg a)
  rw [← mul_assoc D, mul_left_comm _ (D*C), ← norm_smul, ← norm_smul, smul_add, smul_add,
    smul_inv_smul₀ ha, smul_inv_smul₀ ha] at h'
  rwa [add_comm, add_comm w]

omit [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace F] in
private lemma controlled_sSup {s : Set (E →ₗ.[K] F)}
    (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s)
    {C : ℝ} (h : ∀ f ∈ s, Controlled f C) :
    Controlled (LinearPMap.sSup s hd) C := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, hx'⟩ := (LinearPMap.mem_domain_sSup_iff hs hd).mp hx
  rw [show (LinearPMap.sSup s hd) ⟨x, hx⟩ = f ⟨x, hx'⟩ from
    LinearPMap.sSup_apply hd hf ⟨_, hx'⟩]
  exact h f hf ⟨_, hx'⟩

private lemma exists_extension_of_controlled {p : Submodule K E} (f : p →ₗ[K] F)
    {C D : ℝ} (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    (v : ℕ → E) (hD : 1 ≤ D)
    (h : SphericallyComplete F ∨
      (1 < D ∧ Dense ((p ⊔ Submodule.span K (Set.range v) : Submodule K E) : Set E))) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  classical
  -- The admissible loss increases strictly unless the target is spherically complete.
  obtain ⟨b, hb₁, hbD, hbm, hbs⟩ : ∃ b : ℕ → ℝ, (∀ n, 1 ≤ b n) ∧ (∀ n, b n ≤ D) ∧
      Monotone b ∧ (StrictMono b ∨ SphericallyComplete F) := by
    rcases h with hs|⟨hlt, -⟩
    · exact ⟨fun _ => 1, fun _ => le_rfl, fun _ => hD, monotone_const, .inr hs⟩
    · obtain ⟨b, hs, hb, -⟩ := exists_seq_strictMono_tendsto' hlt
      exact ⟨b, fun n => (hb n).1.le, fun n => (hb n).2.le, hs.monotone, .inl hs⟩
  -- Keep the tighter bound while the domain omits the n-th vector.
  let s : Set (E →ₗ.[K] F) := {g | Controlled g (D * C) ∧
    ∀ n, v n ∉ g.domain → Controlled g (b n * C)}
  let f₀ : E →ₗ.[K] F := ⟨p, f⟩
  have hf₀ : Controlled f₀ C := hf
  have hmem : f₀ ∈ s :=
    ⟨hf₀.mono (le_mul_of_one_le_left hC hD), fun n _ =>
      hf₀.mono (le_mul_of_one_le_left hC (hb₁ n))⟩
  obtain ⟨g, hfg, ⟨hg, hg'⟩, hmax⟩ := zorn_le_nonempty₀ s (by
    intro t ht hc a ha
    have hn : t.Nonempty := ⟨a, ha⟩
    have hd := hc.directedOn
    refine ⟨LinearPMap.sSup t hd, ⟨controlled_sSup hn hd (fun _ hk => (ht hk).1), ?_⟩,
      fun _ => LinearPMap.le_sSup hd⟩
    intro n hv
    exact controlled_sSup hn hd (fun _ hk => (ht hk).2 n
      (fun hh => hv ((LinearPMap.le_sSup hd hk).1 hh)))) _ hmem
  have hv : ∀ n, v n ∈ g.domain := by
    by_contra! hex
    let n := Nat.find hex
    have hn : v n ∉ g.domain := Nat.find_spec hex
    have hpos : 0 < b n := zero_lt_one.trans_le (hb₁ n)
    obtain ⟨g', hgg, hv', hg'⟩ := extension_step (hg' n hn)
      (mul_nonneg hpos.le hC)
      ((one_le_div hpos).mpr (hbm (Nat.le_succ n)))
      (hbs.imp (fun h' => (one_lt_div hpos).mpr (h' (Nat.lt_succ_self _))) Or.inl) hn
    rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hg'
    refine hn ((hmax ?_ hgg).1 hv')
    refine ⟨hg'.mono (mul_le_mul_of_nonneg_right (hbD _) hC), fun m hm => ?_⟩
    have hlt : n < m := lt_of_le_of_ne
      (Nat.find_min' hex (fun hh => hm (hgg.1 hh)))
      (fun e => hm (e ▸ hv'))
    exact hg'.mono (mul_le_mul_of_nonneg_right (hbm hlt) hC)
  have hfinal : SphericallyComplete F ∨ Dense (g.domain : Set E) := by
    refine h.imp_right (fun h' => h'.2.mono ?_)
    exact sup_le hfg.1 (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv))
  have hall (x : E) : x ∈ g.domain := by
    by_contra hx
    obtain ⟨g', hgg, hx', hg'⟩ := extension_step hg
      (mul_nonneg (zero_le_one.trans hD) hC) le_rfl (.inr hfinal) hx
    rw [one_mul] at hg'
    exact hx ((hmax ⟨hg', fun n hn => (hn (hgg.1 (hv n))).elim⟩ hgg).1 hx')
  exact ⟨g.toFun.comp (LinearMap.id.codRestrict _ hall),
    fun z => (@hfg.2 z ⟨z, hall z⟩ rfl).symm, fun x => hg ⟨x, hall x⟩⟩

variable {p : Submodule K E} {C D : ℝ}

omit [CompleteSpace F] in
/-- Ultrametric Hahn–Banach into a spherically complete space. -/
theorem exists_extension_of_sphericallyComplete [SphericallyComplete F] (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  simpa only [one_mul] using exists_extension_of_controlled f hC hf (fun _ => 0) le_rfl (.inl ‹_›)

/-- Approximate Hahn–Banach into a complete space if adjoining countably many vectors
to `p` gives dense span. -/
theorem exists_extension_of_countable_span (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((p ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨v, hv⟩ := (hs.insert 0).exists_eq_range ⟨0, Set.mem_insert ..⟩
  refine exists_extension_of_controlled f hC hf v hD.le (.inr ⟨hD, hd.mono ?_⟩)
  rw [← hv]
  change p ⊔ Submodule.span K s ≤ p ⊔ Submodule.span K (insert 0 s)
  exact sup_le_sup le_rfl (Submodule.span_mono (Set.subset_insert ..))

/-- Contractive projection onto a spherically complete subspace. -/
theorem exists_retraction_of_sphericallyComplete (p : Submodule K E) [SphericallyComplete p] :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ ‖x‖ := by
  simpa only [one_mul, LinearMap.id_apply] using
    exists_extension_of_sphericallyComplete (p := p) LinearMap.id zero_le_one (by simp)

/-- Close to contractive projection onto a complete subspace. -/
theorem exists_retraction_of_countable_span (p : Submodule K E) [CompleteSpace p]
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((p ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ D * ‖x‖ := by
  simpa only [mul_one, LinearMap.id_apply] using
    exists_extension_of_countable_span (p := p) LinearMap.id zero_le_one (by simp) hs hd hD

theorem exists_retraction_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K]
    [FiniteDimensional K E] (p : Submodule K E) (hD : 1 < D) :
    ∃ g : E →ₗ[K] p, (∀ z : p, g z = z) ∧ ∀ x, ‖g x‖ ≤ D * ‖x‖ := by
  have := finiteDimensional_complete K p
  exact exists_retraction_of_countable_span p (Set.countable_range (finBasis K E))
    (by rw [Basis.span_eq, sup_top_eq]; exact dense_univ) hD

omit [CompleteSpace F] [IsUltrametricDist F] in
theorem exists_extension_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K]
    [FiniteDimensional K E] (f : p →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖z‖)
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z : p, g z = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨π, hπ, hπ'⟩ := exists_retraction_of_finiteDimensional p hD
  refine ⟨f.comp π, fun z => congrArg f (hπ z), fun x => (hf _).trans ?_⟩
  rw [mul_comm D, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hπ' x) hC

end Extension

section Factor

variable {K E F V : Type*} [NormedField K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [NormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F]
  [AddCommGroup V] [Module K V]
  {C D : ℝ}

omit [IsUltrametricDist E] [IsUltrametricDist F] in
private lemma factor_range (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖) :
    ∃ g : e.range →ₗ[K] F, (∀ z, g (e.rangeRestrict z) = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  obtain ⟨s, hs⟩ := e.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  have he (x : e.range) : e (s x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  refine ⟨f.comp s, fun z => ?_, fun x => (hf _).trans ?_⟩
  · rw [LinearMap.comp_apply, ← sub_eq_zero, ← norm_le_zero_iff, ← map_sub]
    refine (hf _).trans ?_
    rw [map_sub, he, LinearMap.codRestrict_apply, sub_self, norm_zero, mul_zero]
  · rw [he]
    exact le_rfl

/-- Factor a map to a spherically complete space through a linear map `e`, given an
appropriate bound. -/
theorem exists_factor_of_sphericallyComplete [SphericallyComplete F] (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ C * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_sphericallyComplete g hC hg'
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

theorem exists_factor_of_countable_span [CompleteSpace F] (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖)
    {s : Set E} (hs : s.Countable)
    (hd : Dense ((e.range ⊔ Submodule.span K s : Submodule K E) : Set E))
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_countable_span g hC hg' hs hd hD
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

omit [IsUltrametricDist F] in
theorem exists_factor_of_finiteDimensional [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (e : V →ₗ[K] E) (f : V →ₗ[K] F)
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C * ‖e z‖)
    (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ z, g (e z) = f z) ∧ ∀ x, ‖g x‖ ≤ (D * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := factor_range e f hf
  obtain ⟨k, hk, hk'⟩ := exists_extension_of_finiteDimensional g hC hg' hD
  exact ⟨k, fun z => (hk (e.rangeRestrict z)).trans (hg z), hk'⟩

variable {ι : Type*} {v : ι → E} {d : ℝ}

/-- Interpolate arbitrary controlled values on a nearly orthogonal family. -/
lemma NearOrthogonal.exists_map_of_sphericallyComplete [SphericallyComplete F]
    (hv : NearOrthogonal K C v) (w : ι → F)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖) :
    ∃ g : E →ₗ[K] F, (∀ i, g (v i) = w i) ∧ ∀ x, ‖g x‖ ≤ d * C * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := exists_factor_of_sphericallyComplete _ _
    (mul_nonneg hd hv.nonneg) (hv.norm_linearCombination_le hd hw)
  exact ⟨g, fun i => by simpa using hg (Finsupp.single i 1), hg'⟩

lemma NearOrthogonal.exists_map_of_finiteDimensional
    [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (hv : NearOrthogonal K C v) (w : ι → F)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖) (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, (∀ i, g (v i) = w i) ∧ ∀ x, ‖g x‖ ≤ D * (d * C) * ‖x‖ := by
  obtain ⟨g, hg, hg'⟩ := exists_factor_of_finiteDimensional _ _
    (mul_nonneg hd hv.nonneg) (hv.norm_linearCombination_le hd hw) hD
  exact ⟨g, fun i => by simpa using hg (Finsupp.single i 1), hg'⟩

variable (K)

lemma exists_map_singleton_of_sphericallyComplete [SphericallyComplete F] (x : E) (y : F)
    (hd : 0 ≤ d) (hy : ‖y‖ ≤ d * ‖x‖) :
    ∃ g : E →ₗ[K] F, g x = y ∧ ∀ z, ‖g z‖ ≤ d * ‖z‖ := by
  have h : NearOrthogonal K 1 (fun _ : Unit => x) := .subsingleton
  obtain ⟨g, hg, hg'⟩ := h.exists_map_of_sphericallyComplete (fun _ => y) hd (fun _ => hy)
  rw [mul_one] at hg'
  exact ⟨g, hg (), hg'⟩

lemma exists_map_singleton_of_finiteDimensional
    [CompleteSpace K] [IsUltrametricDist K] [FiniteDimensional K E]
    (x : E) (y : F) (hd : 0 ≤ d) (hy : ‖y‖ ≤ d * ‖x‖) (hD : 1 < D) :
    ∃ g : E →ₗ[K] F, g x = y ∧ ∀ z, ‖g z‖ ≤ D * d * ‖z‖ := by
  have h : NearOrthogonal K 1 (fun _ : Unit => x) := .subsingleton
  obtain ⟨g, hg, hg'⟩ := h.exists_map_of_finiteDimensional (fun _ => y) hd (fun _ => hy) hD
  rw [mul_one] at hg'
  exact ⟨g, hg (), hg'⟩

end Factor

/-!
## Projections contractive on a finite family

Choose a linear functional vanishing on the target submodule. Among the
vectors on which it is nonzero, minimize the ratio of vector norm to absolute
value of the functional. A rank-one correction kills this vector without
increasing norms on the family, so induction on the family applies.
-/

variable {K M : Type*} [NormedField K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [IsUltrametricDist M]

private theorem exists_map_annihilating_vector (S : Submodule K M) {ι : Type*} (s : Finset ι) (x : ι → M)
    (h : ¬ ∀ i ∈ s, x i ∈ S) :
    ∃ j ∈ s, ∃ p : M →ₗ[K] M,
      (∀ y ∈ S, p y = y) ∧ p (x j) = 0 ∧ ∀ i ∈ s, ‖p (x i)‖ ≤ ‖x i‖ := by
  let : NormedSpace K M := { norm_smul_le := norm_smul_le }
  classical
  obtain ⟨k, hk, hnk⟩ : ∃ k ∈ s, x k ∉ S := by simpa using h
  obtain ⟨f, hn, hf⟩ := Submodule.exists_le_ker_of_notMem hnk
  obtain ⟨j, hj, hm⟩ := (s.filter (fun i => f (x i) ≠ 0)).exists_min_image
    (fun i => ‖x i‖ / ‖f (x i)‖) ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩⟩
  obtain ⟨hj, hnj⟩ := Finset.mem_filter.mp hj
  let v := (f (x j))⁻¹ • x j
  refine ⟨j, hj, LinearMap.id - f.smulRight v, ?_, ?_, ?_⟩
  · intro y hy
    have zero : f y = 0 := hf hy
    change y - f y • v = y
    simp [zero]
  · change x j - f (x j) • v = 0
    simp [v, smul_smul, hnj]
  · intro i hi
    change ‖x i - f (x i) • v‖ ≤ ‖x i‖
    rw [sub_eq_add_neg]
    refine (norm_add_le_max ..).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_smul]
    by_cases hni : f (x i) = 0
    · simpa only [hni, norm_zero, zero_mul] using norm_nonneg (x i)
    apply (le_div_iff₀' (norm_pos_iff.mpr hni)).mp
    simpa only [v, norm_smul, norm_inv, div_eq_inv_mul] using
      hm i (Finset.mem_filter.mpr ⟨hi, hni⟩)

/-- There is a projection onto a given submodule which does not increase
the norm of any member of a prescribed finite family. -/
theorem exists_projection_on_finset (S : Submodule K M) {ι : Type*} (s : Finset ι) (x : ι → M) :
    ∃ p : M →ₗ[K] S,
      (∀ y : S, p y = y) ∧ ∀ i ∈ s, ‖p (x i)‖ ≤ ‖x i‖ := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, x i ∈ S
    · obtain ⟨p, hp⟩ := (LinearMap.id : S →ₗ[K] S).exists_extend
      have hp' (y : S) : p y = y := LinearMap.congr_fun hp y
      refine ⟨p, hp', fun i hi => ?_⟩
      let yi : S := ⟨x i, h i hi⟩
      change ‖p yi‖ ≤ ‖yi‖
      rw [hp']
    · obtain ⟨j, hj, f, hs, hz, hf⟩ := exists_map_annihilating_vector S s x h
      obtain ⟨p, hp, hle⟩ := ih _ (Finset.erase_ssubset hj) (fun i => f (x i))
      refine ⟨p ∘ₗ f, fun y => ?_, fun i hi => ?_⟩
      · rw [LinearMap.comp_apply, hs y y.property, hp]
      · rw [LinearMap.comp_apply]
        by_cases hij : i = j
        · rw [hij, hz, map_zero, norm_zero]
          exact norm_nonneg _
        · exact (hle i (Finset.mem_erase.mpr ⟨hij, hi⟩)).trans (hf i hi)

variable {X : Type*} [SeminormedAddCommGroup X] [Module K X]

/-- An injection admits a left inverse whose corresponding projection is
contractive on any prescribed finite family. -/
theorem exists_retraction_on_finset (f : X →ₗ[K] M) (hf : Function.Injective f)
    {ι : Type*} (s : Finset ι) (m : ι → M) :
    ∃ p : M →ₗ[K] X, p ∘ₗ f = LinearMap.id ∧ ∀ i ∈ s, ‖f (p (m i))‖ ≤ ‖m i‖ := by
  obtain ⟨p, hp, hle⟩ := exists_projection_on_finset (LinearMap.range f) s m
  let e := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap ∘ₗ p, LinearMap.ext fun x => ?_, fun i hi => ?_⟩
  · change e.symm (p (e x)) = x
    rw [hp, e.symm_apply_apply]
  · change ‖e (e.symm (p (m i)))‖ ≤ _
    rw [e.apply_symm_apply]
    exact hle i hi

end OAI.Analysis.Nonarchimedean.NormedSpace
end
-- <<< OAI.Analysis.Nonarchimedean.NormedSpace.HahnBanach


-- >>> OAI.Analysis.Nonarchimedean.Tate.Basic
section
/-!
# The Tate algebra of a closed disc

We index coefficients by natural numbers and express restriction, coefficient
maps and evaluation in one variable. The Gauss norm at the given radius is
the supremum of the weighted coefficient norms.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- The Tate algebra in one variable on the closed disc of radius `r`. -/
abbrev Tate (R : Type*) [NormedCommRing R] [IsUltrametricDist R] (r : Radius) :=
  MvTate R (fun _ : Unit => r)

namespace Tate

/-! ## Coefficients and the Gauss norm -/

section

open Filter
open scoped Topology

private abbrev exponentEquiv : ℕ ≃ (Unit →₀ ℕ) := (Finsupp.uniqueEquiv ()).symm

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {r : Radius}

/-- PowerSeries view (also definitional via `.toSeries`). -/
def toPowerSeries : Tate R r →+* PowerSeries R := MvTate.toSeriesHom

theorem toPowerSeries_injective :
    Function.Injective (toPowerSeries : Tate R r →+* PowerSeries R) :=
  MvTate.toSeries_injective

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (n : ℕ) : Tate R r →L[R] R :=
  MvTate.coeff (Finsupp.single () n)

theorem coeff_def (n : ℕ) :
    (coeff n : Tate R r →L[R] R) = MvTate.coeff (Finsupp.single () n) := rfl

@[simp] theorem coeff_toPowerSeries (f : Tate R r) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = coeff n f := rfl

/-- Univariate extensionality (the `ext` tactic uses multivariate). -/
theorem ext {f g : Tate R r} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  toPowerSeries_injective (PowerSeries.ext h)

omit [IsUltrametricDist R] in
theorem isRestricted_iff (f : PowerSeries R) :
    MvPowerSeries.IsRestricted (fun _ : Unit => (r : ℝ)) f ↔
      Tendsto (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
  let g d := ‖MvPowerSeries.coeff d f‖ * MvTate.weight (fun _ => r) d
  have hg : g ∘ exponentEquiv =
      (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) := by
    funext n
    simp only [Function.comp_apply, g, exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single]
    rfl
  rw [← hg, ← Nat.cofinite_eq_atTop]
  change Tendsto g _ _ ↔ _
  constructor
  · exact fun h => h.comp exponentEquiv.injective.tendsto_cofinite
  · intro h; simpa [Function.comp_assoc] using h.comp exponentEquiv.symm.injective.tendsto_cofinite

def ofPowerSeries (f : PowerSeries R)
    (hf : Tendsto (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) atTop (𝓝 0)) :
    Tate R r :=
  ⟨f, (isRestricted_iff f).mpr hf⟩

@[simp] theorem toPowerSeries_ofPowerSeries (f : PowerSeries R) (hf) :
    toPowerSeries (ofPowerSeries (r := r) f hf) = f := rfl

@[simp] theorem coeff_ofPowerSeries (f : PowerSeries R) (hf) (n : ℕ) :
    coeff n (ofPowerSeries (r := r) f hf) = PowerSeries.coeff n f := rfl

theorem tendsto_norm_coeff_mul_weight (f : Tate R r) :
    Tendsto (fun n => ‖coeff n f‖ * (r : ℝ)^n) atTop (𝓝 0) :=
  (isRestricted_iff (toPowerSeries f)).mp f.isRestricted

theorem norm_coeff_le (f : Tate R r) (n : ℕ) :
    ‖coeff n f‖ * (r : ℝ)^n ≤ ‖f‖ := by
  simpa only [coeff_def, MvTate.weight_single]
    using MvTate.norm_coeff_le f (Finsupp.single () n)

theorem norm_le_iff {f : Tate R r} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ n, ‖coeff n f‖ * (r : ℝ)^n ≤ c := by
  rw [MvTate.norm_le_iff, ← exponentEquiv.forall_congr_right]
  simp only [exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single, coeff_def]

theorem norm_lt_iff {f : Tate R r} {c : ℝ} :
    ‖f‖ < c ↔ ∀ n, ‖coeff n f‖ * (r : ℝ)^n < c := by
  rw [MvTate.norm_lt_iff, ← exponentEquiv.forall_congr_right]
  simp only [exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single, coeff_def]

theorem coeff_mul (n : ℕ) (f g : Tate R r) :
    coeff n (f * g) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g :=
  PowerSeries.coeff_mul n _ _

@[simp] theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (n : ℕ) (a : A) (f : Tate R r) :
    coeff n (a • f) = a • coeff n f := rfl

theorem coeff_lt_of_isUnit [NormMulClass R] [Nontrivial R] {f : Tate R r} (hf : IsUnit f)
    {n : ℕ} (hn : n ≠ 0) :
    ‖coeff n f‖ * (r : ℝ)^n < ‖f‖ := by
  have : Finsupp.single () n ≠ 0 := by simp [hn]
  simpa only [coeff_def, MvTate.weight_single] using MvTate.coeff_lt_of_isUnit hf this

def monomial (n : ℕ) : R →ₗ[R] Tate R r :=
  MvTate.monomial (Finsupp.single () n)

@[simp] theorem toPowerSeries_monomial (n : ℕ) (a : R) :
    toPowerSeries (monomial n a : Tate R r) = PowerSeries.monomial n a := rfl

theorem coeff_monomial (m n : ℕ) (a : R) :
    coeff m (monomial n a : Tate R r) = if m = n then a else 0 :=
  PowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (n : ℕ) (a : R) :
    ‖(monomial n a : Tate R r)‖ = ‖a‖ * (r : ℝ)^n := by simp [monomial]

theorem hasSum (f : Tate R r) : HasSum (fun n => monomial n (coeff n f)) f :=
  (exponentEquiv.hasSum_iff (f := fun d => MvTate.monomial d (MvTate.coeff d f))).mpr (MvTate.hasSum f)

def X : Tate R r := MvTate.X ()

@[simp] theorem toPowerSeries_X :
    toPowerSeries (X : Tate R r) = PowerSeries.X := rfl

theorem coeff_X (n : ℕ) :
    coeff n (X : Tate R r) = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

theorem norm_X_eq : ‖(X : Tate R r)‖ = ‖(1 : R)‖ * (r : ℝ) := MvTate.norm_X_eq ()

@[simp] theorem norm_X [NormOneClass R] : ‖(X : Tate R r)‖ = (r : ℝ) := MvTate.norm_X ()

/-- The embedding of polynomials as series with finite support. -/
def ofPolynomial (r : Radius) :
    Polynomial R →ₐ[R] Tate R r where
  toFun p := ofPowerSeries p (by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop p.natDegree] with n hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hn])
  map_add' p q := toPowerSeries_injective (Polynomial.coe_add p q)
  map_zero' := toPowerSeries_injective Polynomial.coe_zero
  map_mul' p q := toPowerSeries_injective (Polynomial.coe_mul p q)
  map_one' := toPowerSeries_injective Polynomial.coe_one
  commutes' a := toPowerSeries_injective (Polynomial.coe_C a)

@[simp] theorem toPowerSeries_ofPolynomial (p : Polynomial R) :
    toPowerSeries (ofPolynomial r p) = p := rfl

@[simp] theorem coeff_ofPolynomial (p : Polynomial R) (n : ℕ) :
    coeff n (ofPolynomial r p) = p.coeff n :=
  Polynomial.coeff_coe ..

theorem ofPolynomial_injective :
    Function.Injective (ofPolynomial (R := R) r) :=
  fun _ _ h => Polynomial.coe_injective R (congrArg toPowerSeries h)

@[simp] theorem ofPolynomial_X :
    ofPolynomial r (Polynomial.X : Polynomial R) = X :=
  toPowerSeries_injective Polynomial.coe_X

theorem ofPolynomial_C_eq_constantHom (a : R) :
    ofPolynomial r (Polynomial.C a) = MvTate.constantHom a :=
  toPowerSeries_injective (Polynomial.coe_C a)

@[simp] theorem ofPolynomial_monomial (n : ℕ) (a : R) :
    ofPolynomial r (Polynomial.monomial n a) = monomial n a :=
  toPowerSeries_injective (Polynomial.coe_monomial n a)

theorem denseRange_ofPolynomial : DenseRange (ofPolynomial (R := R) r) := by
  intro f
  refine mem_closure_of_tendsto (hasSum f) (Eventually.of_forall fun s => ?_)
  exact ⟨∑ n ∈ s, Polynomial.monomial n (coeff n f), by simp⟩

def lift {A : Type*} [CommRing A] (a : A →+* PowerSeries R)
    (h : ∀ x, Tendsto (fun n => ‖PowerSeries.coeff n (a x)‖ * (r : ℝ)^n) atTop (𝓝 0)) :
    A →+* Tate R r where
  toFun x := ofPowerSeries (a x) (h x)
  map_zero' := toPowerSeries_injective (map_zero a)
  map_add' x y := toPowerSeries_injective (map_add a x y)
  map_one' := toPowerSeries_injective (map_one a)
  map_mul' x y := toPowerSeries_injective (map_mul a x y)

@[simp] theorem toPowerSeries_lift {A : Type*} [CommRing A] (a : A →+* PowerSeries R) (h) (x) :
    toPowerSeries (lift (r := r) a h x) = a x := rfl

theorem coeff_lt_of_field {E : Type*} [NormedField E] [NormMulClass R] [Nontrivial R]
    {s : ℝ} (hs : 0 < s) (a : E →+* PowerSeries R)
    (hb : ∀ x n, ‖PowerSeries.coeff n (a x)‖ * s ^ n ≤ ‖x‖)
    (ht : ∀ x, Tendsto (fun n => ‖PowerSeries.coeff n (a x)‖ * s ^ n) atTop (𝓝 0))
    {x} (hx : x ≠ 0) {n} (hn : n ≠ 0) :
    ‖PowerSeries.coeff n (a x)‖ * s ^ n < ‖x‖ := by
  let φ := lift (r := ⟨s, hs⟩) a ht
  exact (coeff_lt_of_isUnit ((isUnit_iff_ne_zero.mpr hx).map φ) hn).trans_le
    (norm_le_iff.mpr (hb x))

end

/-! ## Restriction and coefficient maps -/

section

open Filter
open scoped Topology

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

variable {r s : Radius}

theorem norm_X_le [NormOneLeOne R] : ‖(X : Tate R r)‖ ≤ r := MvTate.norm_X_le ()

abbrev C :ContractiveHom R (Tate R r) := MvTate.C

abbrev constantCoeff :ContractiveHom (Tate R r) R := MvTate.constantCoeff

abbrev restrict (h : s ≤ r) :ContractiveHom (Tate R r) (Tate R s) :=
  MvTate.restrict fun _ => h

abbrev map (φ :ContractiveHom R S) :ContractiveHom (Tate R r) (Tate S r) := MvTate.map φ

@[simp] theorem toPowerSeries_C (a : R) :
    toPowerSeries (C a : Tate R r) = PowerSeries.C a := rfl

theorem coeff_C (n : ℕ) (a : R) :
    coeff n (C a : Tate R r) = if n = 0 then a else 0 := PowerSeries.coeff_C ..

theorem ofPolynomial_C (a : R) :
    ofPolynomial r (Polynomial.C a) = C a := ofPolynomial_C_eq_constantHom a

theorem monomial_eq (n : ℕ) (a : R) :
    (monomial n a : Tate R r) = C a * X ^ n := by
  rw [← ofPolynomial_monomial, ← ofPolynomial_C, ← ofPolynomial_X,
    ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

@[simp] theorem coeff_C_mul (n : ℕ) (a : R) (f : Tate R r) :
    coeff n (C a * f) = a * coeff n f := MvTate.coeff_C_mul ..

@[simp] theorem coeff_mul_C (n : ℕ) (a : R) (f : Tate R r) :
    coeff n (f * C a) = coeff n f * a := MvTate.coeff_mul_C ..

theorem coeff_zero_eq (f : Tate R r) :
    coeff 0 f = constantCoeff f := by
  rw [coeff_def, Finsupp.single_zero, MvTate.coeff_zero_eq]

@[simp] theorem constantCoeff_toPowerSeries (f : Tate R r) :
    PowerSeries.constantCoeff (toPowerSeries f) = constantCoeff f := rfl

@[simp] theorem constantCoeff_X :
    constantCoeff (X : Tate R r) = 0 := MvTate.constantCoeff_X ()

variable (h : s ≤ r)

@[simp] theorem toPowerSeries_restrict (f : Tate R r) :
    toPowerSeries (restrict h f) = toPowerSeries f := rfl

@[simp] theorem coeff_restrict (n : ℕ) (f : Tate R r) :
    coeff n (restrict h f) = coeff n f := rfl

@[simp] theorem restrict_monomial (n : ℕ) (a : R) :
    restrict h (monomial n a) = monomial n a := rfl

@[simp] theorem restrict_X : restrict (R := R) h X = X := rfl

@[simp] theorem restrict_ofPolynomial (p : Polynomial R) :
    restrict h (ofPolynomial r p) = ofPolynomial s p := rfl

variable (φ :ContractiveHom R S)

@[simp] theorem toPowerSeries_map (f : Tate R r) :
    toPowerSeries (map φ f) = PowerSeries.map φ.toRingHom (toPowerSeries f) := rfl

@[simp] theorem coeff_map (f : Tate R r) (n : ℕ) :
    coeff n (map φ f) = φ (coeff n f) := rfl

@[simp] theorem map_monomial (n : ℕ) (a : R) :
    map (r := r) φ (monomial n a) = monomial n (φ a) :=
  MvTate.map_monomial ..

@[simp] theorem map_X : map (r := r) φ X = X := MvTate.map_X φ ()

@[simp] theorem map_ofPolynomial (p : Polynomial R) :
    map φ (ofPolynomial r p) = ofPolynomial r (p.map φ.toRingHom) := by
  apply Tate.ext; simp [Polynomial.coeff_map]

end

/-! ## Evaluation -/

section

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S]
  [NormedCommRing T]

variable {r : Radius}

@[simp] theorem norm_mul_X (f : Tate R r) :
    ‖f * X‖ = ‖f‖ * (r : ℝ) := MvTate.norm_mul_X () f

theorem induction_on {motive : Tate R r → Prop} (f : Tate R r)
    (closed : IsClosed {f | motive f})
    (C : ∀ a, motive (C a))
    (add : ∀ f g, ‖f + g‖ = max ‖f‖ ‖g‖ → motive f → motive g → motive (f + g))
    (mul_X : ∀ f, motive f → motive (f * X)) : motive f :=
  MvTate.induction_on f closed C add (fun f _ => mul_X f)

theorem hom_ext {D : Type*} [NormedRing D] {f g :ContractiveHom (Tate R r) D}
    (hC : ∀ a, f (C a) = g (C a))
    (hX : f X = g X) : f = g :=
  MvTate.hom_ext hC (fun _ => hX)

variable [IsUltrametricDist S] [CompleteSpace S]
  (φ :ContractiveHom R S) (x : S) (hx : ‖x‖ ≤ (r : ℝ))

/-- Evaluate on a closed disc. -/
def eval₂ :ContractiveHom (Tate R r) S :=
  MvTate.eval₂ φ (fun _ => x) (fun _ => hx)

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  MvTate.eval₂_C ..

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C φ x hx _

@[simp] theorem eval₂_X : eval₂ φ x hx X = x := MvTate.eval₂_X ..

theorem eval₂_monomial (n) (a : R) :
    eval₂ φ x hx (monomial n a) = φ a * x ^ n := by simp [monomial_eq]

theorem hasSum_eval₂ (f : Tate R r) :
    HasSum (fun n => φ (coeff n f) * x ^ n) (eval₂ φ x hx f) := by
  simpa only [Function.comp_def, eval₂_monomial]
    using (Tate.hasSum f).map (eval₂ φ x hx) (map_continuous _)

@[simp] theorem eval₂_ofPolynomial (p : Polynomial R) :
    eval₂ φ x hx (ofPolynomial r p) = Polynomial.eval₂ φ.toRingHom x p := by
  have h : (eval₂ φ x hx).toRingHom.comp (ofPolynomial r).toRingHom =
      Polynomial.eval₂RingHom φ.toRingHom x := by
    ext <;> simp [ofPolynomial_C]
  exact DFunLike.congr_fun h p

theorem comp_eval₂ [IsUltrametricDist T] [CompleteSpace T] (ψ :ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (ψ x) ((ψ.norm_le _).trans hx) := by
  apply hom_ext <;> simp

theorem eval₂_comp_restrict {s} (hrs : r ≤ s) :
    (eval₂ φ x hx).comp (restrict hrs) =
      eval₂ φ x (hx.trans hrs) := by
  apply hom_ext <;> simp

theorem eval₂_comp_map [IsUltrametricDist T] (ψ :ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_zero (h) :
    eval₂ (r := r) φ 0 h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_C_X [CompleteSpace R] (h) :
    eval₂ (C :ContractiveHom R (Tate R r)) X h = ContractiveHom.id (Tate R r) := by
  apply hom_ext <;> simp

end

end Tate

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.Tate.Basic


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.Evaluation
section
/-!
# Restriction and evaluation on the open unit disc

We embed the unit Tate algebra in the bounded series, restrict to smaller
closed discs, and evaluate at points of norm less than one.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

/-! ## Restriction -/

section

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

open Filter
open scoped Topology

abbrev ofTate :ContractiveHom (Tate R 1) (BoundedSeries R) := MvBoundedSeries.ofTate

@[simp] theorem toPowerSeries_ofTate (f : Tate R 1) :
    toPowerSeries (ofTate f) = Tate.toPowerSeries f := rfl

@[simp] theorem coeff_ofTate (f : Tate R 1) (n) :
    coeff n (ofTate f) = Tate.coeff n f := rfl

@[simp] theorem ofTate_monomial (n) (a : R) :
    ofTate (Tate.monomial n a) = monomial n a := rfl

@[simp] theorem ofTate_X :
    ofTate (R := R) Tate.X = X := rfl

variable {t : Radius} (ht : t < 1)

abbrev restrict :ContractiveHom (BoundedSeries R) (Tate R t) := MvBoundedSeries.restrict fun _ => ht

@[simp] theorem toPowerSeries_restrict (f : BoundedSeries R) :
    Tate.toPowerSeries (restrict ht f) = toPowerSeries f := rfl

@[simp] theorem coeff_restrict (f : BoundedSeries R) (n) :
    Tate.coeff n (restrict ht f) = coeff n f := rfl

@[simp] theorem restrict_monomial (n) (a : R) :
    restrict ht (monomial n a) = Tate.monomial n a := rfl

@[simp] theorem restrict_X : restrict (R := R) ht X = Tate.X := rfl

end

/-! ## Evaluation -/

section

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

theorem hom_ext {f g :ContractiveHom (BoundedSeries R) S}
    (hf : ‖f X‖ < 1)
    (hC : ∀ a, f (C a) = g (C a))
    (hX : f X = g X) : f = g :=
  MvBoundedSeries.hom_ext (fun _ => hf) hC (fun _ => hX)

variable [CompleteSpace S] (φ :ContractiveHom R S) (x : S) (hx : ‖x‖ < 1)

/-- Map coefficients by `φ` and evaluate the resulting series at `x`. -/
def eval₂ :ContractiveHom (BoundedSeries R) S :=
  MvBoundedSeries.eval₂ φ (fun _ => x) (fun _ => hx)

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  MvBoundedSeries.eval₂_C ..

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C ..

@[simp] theorem eval₂_X : eval₂ φ x hx X = x := MvBoundedSeries.eval₂_X ..

theorem eval₂_comp_restrict {r : Radius} (hr : r < 1) (h : ‖x‖ ≤ r) :
    (Tate.eval₂ φ x h).comp (restrict hr) = eval₂ φ x (h.trans_lt hr) :=
  MvBoundedSeries.eval₂_comp_restrict ..

theorem eval₂_comp_ofTate :
    (eval₂ φ x hx).comp ofTate = Tate.eval₂ φ x hx.le :=
  MvBoundedSeries.eval₂_comp_ofTate ..

@[simp] theorem eval₂_ofTate (f : Tate R 1) :
    eval₂ φ x hx (ofTate f) = Tate.eval₂ φ x hx.le f :=
  DFunLike.congr_fun (eval₂_comp_ofTate φ x hx) f

theorem eval₂_monomial (n : ℕ) (a : R) :
    eval₂ φ x hx (monomial n a) = φ a * x ^ n := by
  rw [← ofTate_monomial, eval₂_ofTate, Tate.eval₂_monomial]

theorem hasSum_eval₂ (f : BoundedSeries R) :
    HasSum (fun n => φ (coeff n f) * x ^ n) (eval₂ φ x hx f) := by
  obtain ⟨t, ht, ht'⟩ := MvTate.exists_radius_lt_one (fun _ : Unit => hx)
  rw [← eval₂_comp_restrict φ x ht (ht' ()), ContractiveHom.comp_apply]
  simpa only [coeff_restrict] using Tate.hasSum_eval₂ φ x (ht' ()) (restrict ht f)

theorem comp_eval₂ [CompleteSpace T] (ψ :ContractiveHom S T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (ψ x) ((ψ.norm_le _).trans_lt hx) :=
  MvBoundedSeries.comp_eval₂ ..

theorem eval₂_comp_map (ψ :ContractiveHom T R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx :=
  MvBoundedSeries.eval₂_comp_map ..

@[simp] theorem eval₂_zero (h) :
    eval₂ φ 0 h = φ.comp constantCoeff :=
  MvBoundedSeries.eval₂_zero ..

end

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.Evaluation


-- >>> OAI.Analysis.Nonarchimedean.Tensor.Seminorm
section
/-!
# The ultrametric projective tensor seminorm
Opening scope `OAI.Analysis.Nonarchimedean.Tensor` gives `M ⊗[R] N` the ultrametric projective
seminorm. It is the infimum over all finite decompositions into pure tensors
of the largest product of the norms of the two factors.

* `norm_tmul_le` and `induction_lt` together characterize the seminorm.
* `exists_sum_tmul_of_norm_lt` gives decompositions realizing any strict upper
  bound for the projective seminorm.
* `norm_bound_of_tmul`: sufficient criterion for a map out of the tensor product to be
  bounded, in terms of bounds on pure tensors.
* Instances: besides `SeminormedAddCommGroup` and `IsUltrametricDist`, we get
  `SeminormedCommRing` on tensors of commutative algebras, and instances for action
  bounds inherited from the left factor.
-/

section

noncomputable section
open scoped TensorProduct
open IsUltrametricDist

namespace OAI.Analysis.Nonarchimedean.Tensor

variable {R M N : Type*} [CommRing R]
  [SeminormedAddCommGroup M] [SeminormedAddCommGroup N] [Module R M] [Module R N]

-- The auxiliary predicate says a decomposition exists at a given bound.
private inductive HasBoundedDecomposition (r : ℝ) : M ⊗[R] N → Prop where
  | pure (m : M) (n : N) : ‖m‖ * ‖n‖ ≤ r → HasBoundedDecomposition r (m ⊗ₜ[R] n)
  | add {x y} : HasBoundedDecomposition r x → HasBoundedDecomposition r y → HasBoundedDecomposition r (x + y)

private theorem HasBoundedDecomposition.mono {r s : ℝ} {x : M ⊗[R] N}
    (h : HasBoundedDecomposition r x) (le : r ≤ s) :
    HasBoundedDecomposition s x := by
  induction h with
  | pure m n h => exact .pure m n (h.trans le)
  | add _ _ hx hy => exact .add hx hy

private theorem HasBoundedDecomposition.neg {r : ℝ} {x : M ⊗[R] N}
    (h : HasBoundedDecomposition r x) : HasBoundedDecomposition r (-x) := by
  induction h with
  | pure m n h =>
    rw [← TensorProduct.neg_tmul]
    exact .pure _ _ (by simpa)
  | add _ _ hx hy =>
    rw [neg_add]
    exact .add hx hy

private theorem hasBoundedDecomposition_zero : HasBoundedDecomposition 0 (0 : M ⊗[R] N) := by
  simpa using HasBoundedDecomposition.pure (R := R) (r := 0) (0 : M) (0 : N) (by simp)

private theorem exists_bounded_decomposition (x : M ⊗[R] N) : {r | HasBoundedDecomposition r x}.Nonempty := by
  change ∃ r, HasBoundedDecomposition r x
  induction x with
  | tmul m n => exact ⟨_, .pure m n le_rfl⟩
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨max r s, .add (hr.mono (le_max_left ..)) (hs.mono (le_max_right ..))⟩

private theorem HasBoundedDecomposition.nonneg {r : ℝ} {x : M ⊗[R] N}
    (h : HasBoundedDecomposition r x) : 0 ≤ r := by
  induction h with
  | pure m n h => exact (mul_nonneg (norm_nonneg m) (norm_nonneg n)).trans h
  | add _ _ h _ => exact h

private def projectiveSeminorm (x : M ⊗[R] N) : ℝ := sInf {r | HasBoundedDecomposition r x}

private theorem HasBoundedDecomposition.bound {r : ℝ} {x : M ⊗[R] N} (h : HasBoundedDecomposition r x) :
    projectiveSeminorm x ≤ r :=
  csInf_le ⟨0, fun _ h => HasBoundedDecomposition.nonneg h⟩ h

private theorem hasBoundedDecomposition_of_lt {r : ℝ} {x : M ⊗[R] N}
    (h : projectiveSeminorm x < r) : HasBoundedDecomposition r x := by
  obtain ⟨_, hs, lt⟩ := exists_lt_of_csInf_lt (exists_bounded_decomposition x) h
  exact HasBoundedDecomposition.mono hs lt.le

private theorem projectiveSeminorm_neg_le (x : M ⊗[R] N) : projectiveSeminorm (-x) ≤ projectiveSeminorm x :=
  le_csInf (exists_bounded_decomposition x) fun _ h => (HasBoundedDecomposition.neg h).bound

/-- The ultrametric projective tensor seminorm. -/
def seminorm : NonarchAddGroupSeminorm (M ⊗[R] N) := {
  toFun := projectiveSeminorm
  map_zero' := hasBoundedDecomposition_zero.bound.antisymm
    (le_csInf (exists_bounded_decomposition _) fun _ h => HasBoundedDecomposition.nonneg h)
  neg' x := (projectiveSeminorm_neg_le x).antisymm (by simpa using projectiveSeminorm_neg_le (-x))
, add_le_max' x y := le_of_forall_gt_imp_ge_of_dense <| by
    intro r hr
    obtain ⟨hx, hy⟩ := max_lt_iff.mp hr
    exact ((hasBoundedDecomposition_of_lt hx).add (hasBoundedDecomposition_of_lt hy)).bound
}

scoped instance : SeminormedAddCommGroup (M ⊗[R] N) :=
  AddGroupSeminorm.toSeminormedAddCommGroup {
    toFun := seminorm
    map_zero' := map_zero _
  , add_le' := map_add_le_add seminorm
    neg' := seminorm.neg' }

scoped instance : IsUltrametricDist (M ⊗[R] N) :=
  isUltrametricDist_of_forall_norm_add_le_max_norm seminorm.add_le_max'

variable (R) in
theorem norm_tmul_le (m : M) (n : N) :
    ‖m ⊗ₜ[R] n‖ ≤ ‖m‖ * ‖n‖ :=
  (HasBoundedDecomposition.pure m n le_rfl).bound

/-- Induction on tensors of norm less than `r`, via small pure tensors and sums. -/

theorem induction_lt {r : ℝ} {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N) (hz : ‖z‖ < r)
    (tmul : ∀ m n, ‖m‖ * ‖n‖ < r → motive (m ⊗ₜ[R] n))
    (add : ∀ x y, ‖x‖ < r → ‖y‖ < r → motive x → motive y → motive (x + y)) :
    motive z := by
  obtain ⟨s, h, lt⟩ := exists_lt_of_csInf_lt (exists_bounded_decomposition z) hz
  clear hz
  change HasBoundedDecomposition s z at h
  induction h with
  | pure m n h => exact tmul m n (h.trans_lt lt)
  | add hx hy ix iy => exact add _ _ (hx.bound.trans_lt lt) (hy.bound.trans_lt lt) ix iy

open Filter Topology

/-- A uniform seminorm bound on pure tensors extends to the whole tensor product. -/
theorem bound_of_tmul (g : M ⊗[R] N → ℝ) (add : ∀ x y, g (x + y) ≤ max (g x) (g y))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ m n, g (m ⊗ₜ[R] n) ≤ C * (‖m‖ * ‖n‖))
    (z : M ⊗[R] N) :
    g z ≤ C * ‖z‖ := by
  have lim : Tendsto (C * ·) (𝓝[>] ‖z‖) (𝓝 (C * ‖z‖)) :=
    (continuous_const.mul continuous_id').continuousWithinAt
  apply ge_of_tendsto lim
  apply eventually_nhdsWithin_of_forall
  intro r hr
  change ‖z‖ < r at hr
  change g z ≤ C * r
  refine induction_lt (motive := fun z => g z ≤ C * r) z hr ?_ ?_
  · exact fun m n lt => (h m n).trans (mul_le_mul_of_nonneg_left lt.le hC)
  · exact fun x y _ _ hx hy => (add x y).trans (max_le hx hy)

section

variable {P : Type*} [SeminormedAddCommGroup P] [IsUltrametricDist P]
  {F : Type*} [FunLike F (M ⊗[R] N) P] [AddMonoidHomClass F (M ⊗[R] N) P]

theorem norm_bound_of_tmul (f : F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m n, ‖f (m ⊗ₜ[R] n)‖ ≤ C * (‖m‖ * ‖n‖)) (z : M ⊗[R] N) :
    ‖f z‖ ≤ C * ‖z‖ :=
  bound_of_tmul (fun x => ‖f x‖) (fun x y => by rw [map_add]; apply norm_add_le_max) hC h z

theorem norm_le_of_tmul (f : F) (h : ∀ m n, ‖f (m ⊗ₜ[R] n)‖ ≤ ‖m‖ * ‖n‖) (z : M ⊗[R] N) :
    ‖f z‖ ≤ ‖z‖ := by
  simpa only [one_mul] using norm_bound_of_tmul f zero_le_one
    (fun m n => by simpa only [one_mul] using h m n) z

end

theorem exists_sum_tmul_of_norm_lt (z : M ⊗[R] N) {r : ℝ} (hz : ‖z‖ < r) :
    ∃ (k : ℕ) (m : Fin k → M) (n : Fin k → N),
      z = ∑ i, m i ⊗ₜ[R] n i ∧ ∀ i, ‖m i‖ * ‖n i‖ < r := by
  refine induction_lt (motive := fun z => ∃ (k : ℕ) (m : Fin k → M) (n : Fin k → N), z = ∑ i, m i ⊗ₜ[R] n i ∧ ∀ i, ‖m i‖ * ‖n i‖ < r) z hz ?_ ?_
  · exact fun m n h => ⟨1, fun _ => m, fun _ => n, by simp, fun _ => h⟩
  · rintro _ _ _ _ ⟨k, m, n, rfl, h⟩ ⟨l, m', n', rfl, h'⟩
    refine ⟨_, Fin.addCases m m', Fin.addCases n n', ?_, ?_⟩
    · simp [Fin.sum_univ_add]
    · intro i
      cases i using Fin.addCases <;> simp [h, h']

scoped instance boundedSMul (S : Type*) [SeminormedRing S] [Module S M]
    [SMulCommClass R S M] [IsBoundedSMul S M] : IsBoundedSMul S (M ⊗[R] N) := by
  refine IsBoundedSMul.of_norm_smul_le fun s =>
    bound_of_tmul (fun z : M ⊗[R] N => ‖s • z‖) ?_ (norm_nonneg s) ?_
  · exact fun _ _ => by rw [smul_add]; apply norm_add_le_max
  · intro m n
    rw [TensorProduct.smul_tmul', ← mul_assoc]
    exact (norm_tmul_le R _ _).trans
      (mul_le_mul_of_nonneg_right (norm_smul_le ..) (norm_nonneg n))

scoped instance normedSpace (K : Type*) [NormedField K] [Module K M]
    [SMulCommClass R K M] [IsBoundedSMul K M] : NormedSpace K (M ⊗[R] N) where
  norm_smul_le := norm_smul_le

section

variable {R' M' N' : Type*} [CommRing R']
  [SeminormedAddCommGroup M'] [SeminormedAddCommGroup N'] [Module R' M'] [Module R' N']

theorem norm_le_of_tmul_bi {P : Type*} [SeminormedAddCommGroup P] [IsUltrametricDist P]
    (f : M ⊗[R] N → M' ⊗[R'] N' → P)
    (add_left : ∀ x y z, f (x + y) z = f x z + f y z)
    (add_right : ∀ x y z, f x (y + z) = f x y + f x z)
    (h : ∀ m n m' n', ‖f (m ⊗ₜ[R] n) (m' ⊗ₜ[R'] n')‖ ≤ ‖m‖ * ‖n‖ * (‖m'‖ * ‖n'‖))
    (x : M ⊗[R] N) (y : M' ⊗[R'] N') :
    ‖f x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [mul_comm]
  refine bound_of_tmul (fun z => ‖f z y‖) (fun _ _ => by rw [add_left]; apply norm_add_le_max)
    (norm_nonneg y) (fun m n => ?_) x
  rw [mul_comm]
  exact bound_of_tmul (fun z => ‖f _ z‖) (fun _ _ => by rw [add_right]; apply norm_add_le_max)
    (mul_nonneg (norm_nonneg m) (norm_nonneg n)) (h m n) y

end

section Algebras

variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B] [Algebra R A] [Algebra R B]

scoped instance : SeminormedCommRing (A ⊗[R] B) where
  __ : CommRing (A ⊗[R] B) := inferInstance
  __ : SeminormedAddCommGroup (A ⊗[R] B) := inferInstance
  norm_mul_le := norm_le_of_tmul_bi (· * ·) add_mul mul_add (by
    intro m n m' n'
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_mul_mul_comm]
    exact (norm_tmul_le R _ _).trans (mul_le_mul (norm_mul_le ..) (norm_mul_le ..)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

scoped instance normedAlgebra (K : Type*) [NormedField K] [Algebra K A]
    [SMulCommClass R K A] [IsBoundedSMul K A] :
    NormedAlgebra K (A ⊗[R] B) where
  norm_smul_le := norm_smul_le

scoped instance [NormOneLeOne A] [NormOneLeOne B] : NormOneLeOne (A ⊗[R] B) where
  norm_one_le := (norm_tmul_le R (1 : A) (1 : B)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) norm_one_le).trans norm_one_le)

end Algebras

section Map

variable {R' M' N' : Type*} [CommRing R']
  [SeminormedAddCommGroup M'] [SeminormedAddCommGroup N'] [Module R' M'] [Module R' N']
  {σ : R →+* R'}

theorem norm_map_le (f : M →ₛₗ[σ] M') (g : N →ₛₗ[σ] N')
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ d * ‖x‖)
    (z : M ⊗[R] N) :
    ‖TensorProduct.map f g z‖ ≤ c * d * ‖z‖ :=
  norm_bound_of_tmul _ (mul_nonneg hc hd) (by
    intro m n
    rw [TensorProduct.map_tmul, mul_mul_mul_comm]
    exact (norm_tmul_le R' _ _).trans
      (mul_le_mul (hf m) (hg n) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))) z

theorem norm_map_le_of_le (f : M →ₛₗ[σ] M') (g : N →ₛₗ[σ] N')
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (hg : ∀ x, ‖g x‖ ≤ ‖x‖)
    (z : M ⊗[R] N) :
    ‖TensorProduct.map f g z‖ ≤ ‖z‖ := by
  simpa only [one_mul] using norm_map_le f g zero_le_one zero_le_one
    (by simpa only [one_mul] using hf) (by simpa only [one_mul] using hg) z

private theorem norm_comm_le (z : M ⊗[R] N) : ‖TensorProduct.comm R M N z‖ ≤ ‖z‖ :=
  norm_le_of_tmul _ (fun m n => by rw [TensorProduct.comm_tmul, mul_comm]; apply norm_tmul_le) z

theorem norm_comm (z : M ⊗[R] N) : ‖TensorProduct.comm R M N z‖ = ‖z‖ := by
  refine (norm_comm_le z).antisymm ?_
  have h := norm_comm_le (TensorProduct.comm R M N z)
  rwa [← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply] at h

variable {S : Type*} [SeminormedCommRing S] [Module S M]
  [IsBoundedSMul S M] [IsUltrametricDist M]

theorem norm_lid_le (z : S ⊗[S] M) : ‖TensorProduct.lid S M z‖ ≤ ‖z‖ :=
  norm_le_of_tmul _ (fun _ _ => by rw [TensorProduct.lid_tmul]; exact norm_smul_le ..) z

theorem norm_lid (hS : ‖(1 : S)‖ ≤ 1) (z : S ⊗[S] M) : ‖TensorProduct.lid S M z‖ = ‖z‖ := by
  refine (norm_lid_le z).antisymm ?_
  nth_rw 1 [← (TensorProduct.lid S M).symm_apply_apply z]
  exact (norm_tmul_le S (1 : S) _).trans (mul_le_of_le_one_left (norm_nonneg _) hS)

end Map

end OAI.Analysis.Nonarchimedean.Tensor

/-!
## Projective seminorm over a field

The retractions of `NormedSpace.HahnBanach` let us pull a near-optimal
tensor decomposition back along an injection of either factor. This proves
`le_norm_map`: tensoring preserves lower bounds. Applying it to a map from
a line yields the product formula for the norm of a pure tensor.
-/

namespace OAI.Analysis.Nonarchimedean.Tensor

variable {K M : Type*} [NormedField K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [IsUltrametricDist M]

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [Module K X] [Module K Y]

private theorem le_sum_aux {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    {ι : Type*} (s : Finset ι) (a : ι → G)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h : ∀ i ∈ s, c * ‖a i‖ ≤ r) :
    c * ‖∑ i ∈ s, a i‖ ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · obtain ⟨i, hi, hle⟩ := (Finset.le_sup'_iff hs).mp (hs.norm_sum_le_sup'_norm a)
    exact (mul_le_mul_of_nonneg_left hle hc).trans (h i hi)

variable {N : Type*} [SeminormedAddCommGroup N] [Module K N] [IsBoundedSMul K N] [IsUltrametricDist N]

/-- Lower bounds are preserved on tensoring over an ultrametric field. -/
theorem le_norm_map (f : X →ₗ[K] M) (g : Y →ₗ[K] N)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcf : ∀ x, c * ‖x‖ ≤ ‖f x‖) (hdg : ∀ y, d * ‖y‖ ≤ ‖g y‖)
    (z : X ⊗[K] Y) :
    c * d * ‖z‖ ≤ ‖TensorProduct.map f g z‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨k, m, n, h, hlt⟩ := exists_sum_tmul_of_norm_lt _ hr
  obtain ⟨p, hp, hpl⟩ := NormedSpace.exists_retraction_on_finset f hf Finset.univ m
  obtain ⟨q, hq, hql⟩ := NormedSpace.exists_retraction_on_finset g hg Finset.univ n
  replace h := congrArg (TensorProduct.map p q) h
  rw [TensorProduct.map_map, hp, hq, TensorProduct.map_id, LinearMap.id_apply, map_sum] at h
  rw [h]
  refine le_sum_aux _ _ (mul_nonneg hc hd) ((norm_nonneg _).trans hr.le) fun i hi => ?_
  rw [TensorProduct.map_tmul]
  refine (mul_le_mul_of_nonneg_left (norm_tmul_le K ..) (mul_nonneg hc hd)).trans ?_
  rw [mul_mul_mul_comm]
  exact (mul_le_mul ((hcf _).trans (hpl i hi)) ((hdg _).trans (hql i hi))
    (mul_nonneg hd (norm_nonneg _)) (norm_nonneg _)).trans (hlt i).le

theorem norm_map (f : X →ₗ[K] M) (g : Y →ₗ[K] N)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hf' : ∀ x, ‖f x‖ = ‖x‖) (hg' : ∀ y, ‖g y‖ = ‖y‖)
    (z : X ⊗[K] Y) :
    ‖TensorProduct.map f g z‖ = ‖z‖ := by
  refine (norm_map_le_of_le f g (fun x => (hf' x).le) (fun y => (hg' y).le) _).antisymm ?_
  simpa only [one_mul] using le_norm_map f g hf hg zero_le_one zero_le_one
    (fun x => by rw [hf', one_mul]) (fun y => by rw [hg', one_mul]) z

variable (K) in
theorem norm_tmul (m : M) (n : N) :
    ‖m ⊗ₜ[K] n‖ = ‖m‖ * ‖n‖ := by
  refine (norm_tmul_le ..).antisymm ?_
  let : NormedSpace K M := { norm_smul_le := norm_smul_le }
  by_cases hm : m = 0
  · simp [hm]
  have hi : Function.Injective (LinearMap.toSpanSingleton K M m) :=
    (injective_iff_map_eq_zero _).2 fun _ hz => (smul_eq_zero.mp hz).resolve_right hm
  have h := le_norm_map _ LinearMap.id hi (fun _ _ => id) (norm_nonneg m) zero_le_one
    (fun x => by rw [LinearMap.toSpanSingleton_apply, norm_smul, mul_comm])
    (fun y => by rw [LinearMap.id_apply, one_mul]) ((1 : K) ⊗ₜ[K] n)
  rw [mul_one, TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.id_apply, ← norm_lid (S := K) (by simp),
      TensorProduct.lid_tmul, one_smul] at h
  exact h

section Ring
variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B]
  [Algebra K A] [Algebra K B]
  [IsBoundedSMul K A] [IsBoundedSMul K B]
  [IsUltrametricDist A] [IsUltrametricDist B]

scoped instance [NormOneClass A] [NormOneClass B] : NormOneClass (A ⊗[K] B) where
  norm_one := by rw [Algebra.TensorProduct.one_def, norm_tmul, norm_one, norm_one, one_mul]

end Ring

end OAI.Analysis.Nonarchimedean.Tensor
end
-- <<< OAI.Analysis.Nonarchimedean.Tensor.Seminorm


-- >>> OAI.Analysis.Nonarchimedean.Tensor.Pushout
section
/-!
# Pushouts of Banach rings

Pushouts among ultrametric complete normed commutative rings with contractive
homomorphisms, implemented via the ultrametric projective tensor seminorm
(`OAI.Analysis.Nonarchimedean.Tensor`). We allow inputs which are only seminormed; we assume
`‖1‖ ≤ 1` in both target rings of the span.

* `IsPushout f g i j`: the universal property. See `IsPushout.lift`,
  `IsPushout.exists_lift`, `IsPushout.hom_ext`.
* `IsPushout.flip`, `IsPushout.paste_horiz`, `IsPushout.of_left`, `IsPushout.equiv`.
* `IsPushout.induction`, `IsPushout.exists_approximation_of_norm_lt`: closure-induction,
  approximation by finite sums of pure tensors with norm control.
* `IsPushout.dist_eq`: metric aspect of the universal property.
* `IsPushout.exists_dense_isometry`: isometric dense map from the algebraic tensor product.
* `Pushout f g : BanachRing`: a chosen pushout. `Pushout.inl`, `Pushout.inr`,
  `Pushout.isPushout`.

This API parallels `RingHom.IsPushout` for commutative rings.
-/

section
noncomputable section

universe u v

namespace OAI.Analysis.Nonarchimedean.Tensor

open scoped Tensor TensorProduct
open UniformSpace

variable {R : Type*} {S : Type u} {T : Type v} {P : Type*}
  [SeminormedCommRing R] [SeminormedCommRing S] [SeminormedCommRing T]
  [NormedCommRing P]

/-- Pushout with respect to complete ultrametric targets.
See `IsPushout.exists_lift` and `IsPushout.hom_ext` for universe-polymorphic statements. -/
structure IsPushout [NormOneLeOne S] [NormOneLeOne T] [CompleteSpace P] [IsUltrametricDist P]
    (f :ContractiveHom R S) (g :ContractiveHom R T) (i :ContractiveHom S P) (j :ContractiveHom T P) : Prop where
  comm : i.comp f = j.comp g
  exists_lift_small {X : Type (max u v)}
      [NormedCommRing X] [CompleteSpace X] [IsUltrametricDist X] [NormOneLeOne X]
      (a :ContractiveHom S X) (b :ContractiveHom T X) (w : a.comp f = b.comp g) :
      ∃ l :ContractiveHom P X, l.comp i = a ∧ l.comp j = b
  hom_ext_self {l l' :ContractiveHom P P}
      (hi : l.comp i = l'.comp i) (hj : l.comp j = l'.comp j) : l = l'

variable {X : Type*} [NormedCommRing X]
  {f :ContractiveHom R S} {g :ContractiveHom R T} {i :ContractiveHom S P} {j :ContractiveHom T P}

namespace IsPushout

section Tensor
open Algebra.TensorProduct
variable [Algebra R S] [Algebra R T]

/-- Any cocone induces a map from the seminormed tensor product. -/
private theorem exists_tensorLift [IsUltrametricDist X]
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T)
    (a :ContractiveHom S X) (b :ContractiveHom T X) (w : a.comp f = b.comp g) :
    ∃ l :ContractiveHom (S ⊗[R] T) X, ∀ s t, l (s ⊗ₜ[R] t) = a s * b t := by
  let := (a.comp f).toRingHom.toAlgebra
  let a' : S →ₐ[R] X :=
    { a.toRingHom with commutes' := by intro; rw [← hf]; rfl }
  let b' : T →ₐ[R] X :=
    { b.toRingHom with commutes' := by intro; rw [← hg]; exact DFunLike.congr_fun w.symm _ }
  let l := Algebra.TensorProduct.lift a' b' (fun _ _ => mul_comm ..)
  have hl (s t) : l (s ⊗ₜ[R] t) = a s * b t := lift_tmul a' b' (fun _ _ => mul_comm ..) s t
  refine ⟨⟨l.toRingHom, ?_⟩, hl⟩
  refine Tensor.norm_le_of_tmul l (fun s t => ?_)
  rw [hl]
  exact (norm_mul_le ..).trans (mul_le_mul (a.norm_le s) (b.norm_le t)
    (norm_nonneg _) (norm_nonneg _))

private theorem exists_of_tensor [CompleteSpace X] [IsUltrametricDist X]
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T)
    (l :ContractiveHom (S ⊗[R] T) P) (hi : Isometry l) (hd : DenseRange l)
    (hl : ∀ s t, l (s ⊗ₜ[R] t) = i s * j t)
    (a :ContractiveHom S X) (b :ContractiveHom T X) (w : a.comp f = b.comp g) :
    ∃ k :ContractiveHom P X, k.comp i = a ∧ k.comp j = b := by
  obtain ⟨v, hv⟩ := exists_tensorLift hf hg a b w
  refine ⟨v.extendOfDense l hi hd, ContractiveHom.ext (fun s => ?_), ContractiveHom.ext (fun t => ?_)⟩
  · rw [ContractiveHom.comp_apply,
        ← show l (s ⊗ₜ[R] 1) = i s from by simp [hl],
        ContractiveHom.extendOfDense_apply, hv, map_one, mul_one]
  · rw [ContractiveHom.comp_apply,
        ← show l (1 ⊗ₜ[R] t) = j t from by simp [hl],
        ContractiveHom.extendOfDense_apply, hv, map_one, one_mul]

private theorem ext_of_tensor
    (l :ContractiveHom (S ⊗[R] T) P) (hd : DenseRange l)
    (hl : ∀ s t, l (s ⊗ₜ[R] t) = i s * j t)
    {k k' :ContractiveHom P X}
    (hi : k.comp i = k'.comp i) (hj : k.comp j = k'.comp j) : k = k' := by
  refine ContractiveHom.ext_of_denseRange l hd fun z => ?_
  induction z with
  | tmul s t =>
    rw [hl, map_mul, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hi s) (DFunLike.congr_fun hj t)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable [NormOneLeOne S] [NormOneLeOne T] [CompleteSpace P] [IsUltrametricDist P]

/-- Recognize a pushout from an isometric dense map from the tensor product. -/
theorem of_tensor
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T)
    (w : i.comp f = j.comp g)
    (l :ContractiveHom (S ⊗[R] T) P) (hi : Isometry l) (hd : DenseRange l)
    (hl : ∀ s t, l (s ⊗ₜ[R] t) = i s * j t) :
    IsPushout f g i j where
  comm := w
  exists_lift_small := exists_of_tensor hf hg l hi hd hl
  hom_ext_self := ext_of_tensor l hd hl

private theorem completeCocone
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T) :
    ∃ (a :ContractiveHom S (Completion (S ⊗[R] T))) (b :ContractiveHom T (Completion (S ⊗[R] T))),
      a.comp f = b.comp g ∧ ∀ s t, (s ⊗ₜ[R] t : S ⊗[R] T) = (a s * b t : Completion _) := by
  let a :ContractiveHom S (S ⊗[R] T) :=
    ⟨(includeLeft : S →ₐ[R] _).toRingHom, fun s =>
      (Tensor.norm_tmul_le R s (1 : T)).trans
        (mul_le_of_le_one_right (norm_nonneg _) norm_one_le)⟩
  let b :ContractiveHom T (S ⊗[R] T) :=
    ⟨includeRight.toRingHom, fun t =>
      (Tensor.norm_tmul_le R (1 : S) t).trans
        (mul_le_of_le_one_left (norm_nonneg _) norm_one_le)⟩
  have w : a.comp f = b.comp g := ContractiveHom.ext fun r => by
    change (includeLeft : S →ₐ[R] S ⊗[R] T) (f.toRingHom r) = includeRight (g.toRingHom r)
    rw [hf, hg, AlgHom.commutes, AlgHom.commutes]
  refine ⟨(ContractiveHom.toCompletion _).comp a, (ContractiveHom.toCompletion _).comp b,
    by rw [ContractiveHom.comp_assoc, ContractiveHom.comp_assoc, w], fun s t => ?_⟩
  simp only [ContractiveHom.comp_apply, ContractiveHom.toCompletion_apply, ← Completion.coe_mul]
  congr 1
  change _ = (s ⊗ₜ[R] (1 : T)) * ((1 : S) ⊗ₜ[R] t)
  simp

/-- The map from the algebraic tensor product to a pushout is an isometry
with dense image. It sends pure tensors to products of the two images. -/
theorem exists_dense_isometry (h : IsPushout f g i j)
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T) :
    ∃ l :ContractiveHom (S ⊗[R] T) P, Isometry l ∧ DenseRange l ∧
      ∀ s t, l (s ⊗ₜ[R] t) = i s * j t := by
  obtain ⟨a, b, w, hab⟩ := completeCocone hf hg
  obtain ⟨v, va, vb⟩ := h.exists_lift_small a b w
  obtain ⟨l, hl⟩ := exists_tensorLift hf hg i j h.comm
  -- `v` is one-sided inverse to the extension of `l`, by tensor extensionality.
  have e (z : S ⊗[R] T) : v (l z) = z := by
    induction z with
    | tmul s t =>
      rw [hl, map_mul, hab]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun va s) (DFunLike.congr_fun vb t)
    | add x y hx hy => rw [map_add, map_add, hx, hy, Completion.coe_add]
  refine ⟨l, Isometry.of_dist_eq (fun x y => ?_), ?_, hl⟩
  · exact (l.dist_le x y).antisymm (by simpa [e, Completion.dist_eq] using v.dist_le (l x) (l y))
  · -- It is inverse on the other side by `hom_ext_self`, giving density.
    have el (s t) : l.extension (v (i s * j t)) = i s * j t := by
      rw [← hl, e, l.extension_coe]
    have eq : l.extension.comp v = .id P :=
      h.hom_ext_self
        (ContractiveHom.ext fun s => by simpa using el s 1)
        (ContractiveHom.ext fun t => by simpa using el 1 t)
    have surj : Function.Surjective l.extension := fun x => ⟨_, DFunLike.congr_fun eq x⟩
    have eq' : ⇑l = l.extension ∘ (↑) := funext fun z => (l.extension_coe z).symm
    rw [eq']
    exact surj.denseRange.comp Completion.denseRange_coe l.extension.continuous

end Tensor

variable [NormOneLeOne S] [NormOneLeOne T] [CompleteSpace P] [IsUltrametricDist P]

/-- The completion of the projective tensor product realizes the pushout
of a pair of contractive homomorphisms. -/
theorem exists_pushout (f :ContractiveHom R S) (g :ContractiveHom R T) :
    ∃ (P : BanachRing.{max u v}) (i :ContractiveHom S P) (j :ContractiveHom T P), IsPushout f g i j := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨a, b, w, hab⟩ := completeCocone (f := f) (g := g) rfl rfl
  exact ⟨BanachRing.of (Completion (S ⊗[R] T)), a, b, of_tensor rfl rfl w (ContractiveHom.toCompletion _)
    ContractiveHom.isometry_toCompletion ContractiveHom.denseRange_toCompletion hab⟩

theorem comm_apply (h : IsPushout f g i j) (r : R) : i (f r) = j (g r) :=
  DFunLike.congr_fun h.comm r

theorem hom_ext (h : IsPushout f g i j) {l l' :ContractiveHom P X}
    (hi : l.comp i = l'.comp i) (hj : l.comp j = l'.comp j) : l = l' := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, -, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  exact ext_of_tensor v hd hv hi hj

section Lift

variable [CompleteSpace X] [IsUltrametricDist X]
  (h : IsPushout f g i j) (a :ContractiveHom S X) (b :ContractiveHom T X) (w : a.comp f = b.comp g)

include h w in
theorem exists_lift :
    ∃ l :ContractiveHom P X, l.comp i = a ∧ l.comp j = b := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, hi, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  exact exists_of_tensor rfl rfl v hi hd hv a b w

/-- The homomorphism out of the pushout associated to a compatible pair of maps. -/
def lift :ContractiveHom P X :=
  (h.exists_lift a b w).choose

@[simp] theorem lift_comp_left : (h.lift a b w).comp i = a :=
  (h.exists_lift a b w).choose_spec.1

@[simp] theorem lift_comp_right : (h.lift a b w).comp j = b :=
  (h.exists_lift a b w).choose_spec.2

@[simp] theorem lift_left (s : S) : h.lift a b w (i s) = a s :=
  DFunLike.congr_fun (h.lift_comp_left ..) _

@[simp] theorem lift_right (t : T) : h.lift a b w (j t) = b t :=
  DFunLike.congr_fun (h.lift_comp_right ..) _

@[simp] theorem lift_self : h.lift i j h.comm = .id P :=
  h.hom_ext (by simp) (by simp)

theorem lift_unique {l :ContractiveHom P X} (hi : l.comp i = a) (hj : l.comp j = b) :
    h.lift a b w = l :=
  h.hom_ext (by simp [hi]) (by simp [hj])

end Lift

theorem flip (h : IsPushout f g i j) : IsPushout g f j i where
  comm := h.comm.symm
  exists_lift_small b a w := (h.exists_lift a b w.symm).imp fun _ => And.symm
  hom_ext_self hj hi := h.hom_ext hi hj

theorem id_left [NormOneLeOne R] [NormOneLeOne P] (g :ContractiveHom R P) :
    IsPushout (.id R) g g (.id P) where
  comm := rfl
  exists_lift_small _ b w := ⟨b, w.symm, rfl⟩
  hom_ext_self _ hj := hj

theorem id_right [NormOneLeOne R] [NormOneLeOne P] (f :ContractiveHom R P) :
    IsPushout f (.id R) (.id P) f :=
  (id_left f).flip

-- Pasting squares of contractive homomorphisms.
section Paste

open ContractiveHom

variable [NormOneLeOne P]
  {S' P' : Type*} [SeminormedCommRing S'] [NormOneLeOne S'] [NormedCommRing P']
  [CompleteSpace P'] [IsUltrametricDist P']
  {f' :ContractiveHom S S'} {i' :ContractiveHom S' P'} {j' :ContractiveHom P P'}

/--
Paste two squares horizontally.
```
R → S → S'
↓   ↓   ↓
T → P → P'
```
-/
theorem paste_horiz (h : IsPushout f g i j) (h' : IsPushout f' i i' j') :
    IsPushout (f'.comp f) g i' (j'.comp j) where
  comm := by rw [← comp_assoc, h'.comm, comp_assoc, h.comm, comp_assoc]
  exists_lift_small a b w := by
    obtain ⟨l, li, lj⟩ := h.exists_lift (a.comp f') b w
    obtain ⟨l', li', lj'⟩ := h'.exists_lift a l li.symm
    exact ⟨l', li', by rw [← comp_assoc, lj', lj]⟩
  hom_ext_self hi hj := h'.hom_ext hi (h.hom_ext
    (by rw [comp_assoc, comp_assoc, ← h'.comm, ← comp_assoc, hi, comp_assoc]) hj)

theorem of_left (H : IsPushout (f'.comp f) g i' (j'.comp j))
    (w : i'.comp f' = j'.comp i) (h : IsPushout f g i j) : IsPushout f' i i' j' where
  comm := w
  exists_lift_small a b w' := by
    obtain ⟨l, li, lj⟩ := H.exists_lift a (b.comp j)
      (by rw [← comp_assoc, w', comp_assoc, h.comm, comp_assoc])
    exact ⟨l, li, h.hom_ext (by rw [comp_assoc, ← w, ← comp_assoc, li, w']) lj⟩
  hom_ext_self hi hj := H.hom_ext hi (by rw [← comp_assoc, hj, comp_assoc])

end Paste

section Equiv

open ContractiveHom
variable [CompleteSpace X] [IsUltrametricDist X]
  {a :ContractiveHom S X} {b :ContractiveHom T X}

section
variable (h : IsPushout f g i j) (h' : IsPushout f g a b)

theorem lift_comp_lift :
    (h'.lift i j h.comm).comp (h.lift a b h'.comm) = .id P :=
  h.hom_ext (by simp [comp_assoc]) (by simp [comp_assoc])

/-- Canonical comparison between two pushouts. -/
def equiv :IsometricRingEquiv P X :=
  .ofHomInv _ _ (h.lift_comp_lift h') (h'.lift_comp_lift h)

theorem equiv_hom : (h.equiv h').hom = h.lift a b h'.comm := rfl

@[simp] theorem equiv_symm : (h.equiv h').symm = h'.equiv h := rfl

@[simp] theorem equiv_comp_left : (h.equiv h').hom.comp i = a := h.lift_comp_left a b h'.comm

@[simp] theorem equiv_comp_right : (h.equiv h').hom.comp j = b := h.lift_comp_right a b h'.comm

@[simp] theorem equiv_left (s : S) : h.equiv h' (i s) = a s := h.lift_left ..

@[simp] theorem equiv_right (t : T) : h.equiv h' (j t) = b t := h.lift_right ..

end

theorem of_equiv (h : IsPushout f g i j) (e :IsometricRingEquiv P X) :
    IsPushout f g (e.hom.comp i) (e.hom.comp j) where
  comm := by rw [comp_assoc, h.comm, comp_assoc]
  exists_lift_small a b w :=
    ⟨(h.lift a b w).comp e.symm.hom,
      by rw [comp_assoc, ← comp_assoc _ e.hom, e.symm_comp_self, id_comp, lift_comp_left],
      by rw [comp_assoc, ← comp_assoc _ e.hom, e.symm_comp_self, id_comp, lift_comp_right]⟩
  hom_ext_self := by
    intro l l' hi hj
    have hl : l.comp e.hom = l'.comp e.hom := h.hom_ext hi hj
    rw [← comp_id l, ← e.self_comp_symm, ← comp_assoc, hl, comp_assoc, e.self_comp_symm, comp_id]

theorem iff_isometry_surjective (h : IsPushout f g i j) (l :ContractiveHom P X)
    (hi : l.comp i = a) (hj : l.comp j = b) :
    IsPushout f g a b ↔ Isometry l ∧ Function.Surjective l := by
  constructor
  · intro h'
    have : (h.equiv h').hom = l := h.hom_ext (by simp [hi]) (by simp [hj])
    rw [← this]
    exact ⟨(h.equiv h').isometry, (h.equiv h').surjective⟩
  · rintro ⟨hl, hs⟩
    rw [← hi, ← hj]
    exact h.of_equiv (.ofBijective l ⟨hl.injective, hs⟩ hl)

end Equiv

/-- Induction via pure tensors, addition, closure. -/

theorem induction (h : IsPushout f g i j) {motive : P → Prop} (z : P)
    (pure : ∀ s t, motive (i s * j t))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (closed : IsClosed {x | motive x}) :
    motive z := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, -, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  refine hd.induction_on z closed (fun x => ?_)
  induction x with
  | tmul s t => rw [hv]; exact pure s t
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

/-- Approximation by finite sums of pure tensors, with cost arbitrarily close
to the norm. -/
theorem exists_approximation_of_norm_lt (h : IsPushout f g i j) (z : P) {r : ℝ} (hz : ‖z‖ < r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → S) (t : Fin n → T),
      ‖z - ∑ k, i (s k) * j (t k)‖ < ε ∧ ∀ k, ‖s k‖ * ‖t k‖ < r := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, hi, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  have hopen : IsOpen ({x : P | ‖x‖ < r} ∩ {x | ‖z - x‖ < ε}) :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨x, hx⟩ := hd.exists_mem_open hopen ⟨z, by simp [hz, he]⟩
  change ‖v x‖ < r ∧ ‖z - v x‖ < ε at hx
  rw [(AddMonoidHomClass.isometry_iff_norm v).mp hi x] at hx
  obtain ⟨n, s, t, rfl, hst⟩ := Tensor.exists_sum_tmul_of_norm_lt x hx.1
  exact ⟨n, s, t, by simpa only [map_sum, hv] using hx.2, hst⟩

/-- A bound on pure tensors suffices. -/
theorem bound_of_pure (h : IsPushout f g i j) (F : P → ℝ)
    (c : Continuous F) (add : ∀ x y, F (x + y) ≤ max (F x) (F y))
    {C : ℝ} (hC : 0 ≤ C) (pure : ∀ s t, F (i s * j t) ≤ C * (‖s‖ * ‖t‖))
    (z : P) : F z ≤ C * ‖z‖ := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, hi, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  refine hd.induction_on z (isClosed_le c (by fun_prop)) (fun x => ?_)
  rw [(AddMonoidHomClass.isometry_iff_norm v).mp hi x]
  exact Tensor.bound_of_tmul (fun y => F (v y)) (fun _ _ => by rw [map_add]; apply add) hC
    (fun _ _ => by rw [hv]; apply pure) x

open IsUltrametricDist

/-- Metric aspect of the universal property. -/
theorem dist_eq (h : IsPushout f g i j)
    {Y : Type*} [SeminormedRing Y] [IsUltrametricDist Y] (l l' :ContractiveHom P Y) :
    dist l l' = max (dist (l.comp i) (l'.comp i)) (dist (l.comp j) (l'.comp j)) := by
  apply le_antisymm _ (max_le (i.dist_precomp_le ..) (j.dist_precomp_le ..))
  set C : ℝ := max (dist (l.comp i) (l'.comp i)) (dist (l.comp j) (l'.comp j))
  have hc : 0 ≤ C := by unfold C; positivity
  have hi := (ContractiveHom.dist_le_iff hc).mp (le_max_left ..)
  have hj := (ContractiveHom.dist_le_iff hc).mp (le_max_right ..)
  refine (ContractiveHom.dist_le_iff hc).mpr
    (h.bound_of_pure (fun x => ‖l x - l' x‖) (by fun_prop) (fun x y => ?_) hc (fun s t => ?_))
  · rw [map_add, map_add, add_sub_add_comm]; exact norm_add_le_max ..
  · rw [map_mul, map_mul, ← sub_add_sub_cancel _ (l' (i s) * l (j t)),
        ← sub_mul, ← mul_sub]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · rw [← mul_assoc]
      exact mul_le_mul (hi s) ((l.comp j).norm_le t) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))
    · rw [mul_left_comm C]
      exact mul_le_mul ((l'.comp i).norm_le s) (hj t) (norm_nonneg _) (norm_nonneg _)

theorem dist_lift (h : IsPushout f g i j)
    [CompleteSpace X] [IsUltrametricDist X]
    (a a' :ContractiveHom S X) (b b' :ContractiveHom T X)
    (w : a.comp f = b.comp g) (w' : a'.comp f = b'.comp g) :
    dist (h.lift a b w) (h.lift a' b' w') = max (dist a a') (dist b b') := by
  rw [h.dist_eq]
  simp

end IsPushout

variable [NormOneLeOne S] [NormOneLeOne T]

/-- Chosen pushout, i.e., completed projective tensor product. -/
def Pushout (f :ContractiveHom R S) (g :ContractiveHom R T) : BanachRing.{max u v} :=
  (IsPushout.exists_pushout f g).choose

namespace Pushout

/-- Left inclusion. -/
def inl (f :ContractiveHom R S) (g :ContractiveHom R T) :ContractiveHom S (Pushout f g) :=
  (IsPushout.exists_pushout f g).choose_spec.choose

/-- Right inclusion. -/
def inr (f :ContractiveHom R S) (g :ContractiveHom R T) :ContractiveHom T (Pushout f g) :=
  (IsPushout.exists_pushout f g).choose_spec.choose_spec.choose

theorem isPushout (f :ContractiveHom R S) (g :ContractiveHom R T) : IsPushout f g (inl f g) (inr f g) :=
  (IsPushout.exists_pushout f g).choose_spec.choose_spec.choose_spec

theorem comm (f :ContractiveHom R S) (g :ContractiveHom R T) :
    (inl f g).comp f = (inr f g).comp g :=
  (isPushout f g).comm

theorem comm_apply (f :ContractiveHom R S) (g :ContractiveHom R T) (r : R) :
    inl f g (f r) = inr f g (g r) :=
  (isPushout f g).comm_apply r

theorem hom_ext {l l' :ContractiveHom (Pushout f g) X}
    (hi : l.comp (inl f g) = l'.comp (inl f g))
    (hj : l.comp (inr f g) = l'.comp (inr f g)) : l = l' :=
  (isPushout f g).hom_ext hi hj

variable [CompleteSpace X] [IsUltrametricDist X]
  (a :ContractiveHom S X) (b :ContractiveHom T X) (w : a.comp f = b.comp g)

/-- The homomorphism out of the pushout. -/
abbrev lift :ContractiveHom (Pushout f g) X :=
  (isPushout f g).lift a b w

end Pushout

end OAI.Analysis.Nonarchimedean.Tensor
end
-- <<< OAI.Analysis.Nonarchimedean.Tensor.Pushout


-- >>> OAI.Analysis.Nonarchimedean.Tensor.Isometry
section
/-!
# Isometries and pushouts over fields

Over a normed field `K`, for two ultrametric algebras:
* In their Banach-ring pushout, the norm of a pure tensor is multiplicative
  (`IsPushout.norm_tmul`).
* In particular, the inclusions are isometries provided the opposite factors
  have `‖1‖ = 1` (`IsPushout.isometry_left`, `IsPushout.isometry_right`).
* Applying isometric embeddings of the factors induces an isometry on pushouts
  (`IsPushout.isometry_map`).

There is no completeness or nontrivial-norm assumption on `K`.
-/

section

namespace OAI.Analysis.Nonarchimedean.Tensor

open scoped Tensor TensorProduct

variable {K P : Type*} [NormedField K]
  [NormedCommRing P] [IsUltrametricDist P] [CompleteSpace P]

section

variable {S T : Type*} [SeminormedCommRing S] [SeminormedCommRing T]
  [IsUltrametricDist S] [IsUltrametricDist T]
  {f :ContractiveHom K S} {g :ContractiveHom K T} {i :ContractiveHom S P} {j :ContractiveHom T P}

namespace IsPushout

theorem norm_tmul [NormOneLeOne S] [NormOneLeOne T] (h : IsPushout f g i j)
    (s : S) (t : T) : ‖i s * j t‖ = ‖s‖ * ‖t‖ := by
  let := f.toNormedAlgebra
  let := g.toNormedAlgebra
  obtain ⟨v, hi, -, hv⟩ := h.exists_dense_isometry rfl rfl
  rw [← hv, (AddMonoidHomClass.isometry_iff_norm v).mp hi, Tensor.norm_tmul]

theorem norm_left [NormOneLeOne S] [NormOneClass T] (h : IsPushout f g i j)
    (s : S) : ‖i s‖ = ‖s‖ := by
  simpa using h.norm_tmul s 1

theorem norm_right [NormOneClass S] [NormOneLeOne T] (h : IsPushout f g i j)
    (t : T) : ‖j t‖ = ‖t‖ :=
  h.flip.norm_left t

theorem isometry_left [NormOneLeOne S] [NormOneClass T] (h : IsPushout f g i j) :
    Isometry i :=
  (AddMonoidHomClass.isometry_iff_norm i).mpr h.norm_left

theorem isometry_right [NormOneClass S] [NormOneLeOne T] (h : IsPushout f g i j) :
    Isometry j :=
  h.flip.isometry_left

theorem normOneClass [NormOneClass S] [NormOneClass T] (h : IsPushout f g i j) :
    NormOneClass P :=
  ⟨by simpa using h.norm_left 1⟩

end IsPushout

namespace Pushout

variable (f g)

instance [NormOneClass S] [NormOneClass T] : NormOneClass (Pushout f g) :=
  (isPushout f g).normOneClass

theorem isometry_inl [NormOneLeOne S] [NormOneClass T] : Isometry (inl f g) :=
  (isPushout f g).isometry_left

theorem isometry_inr [NormOneClass S] [NormOneLeOne T] : Isometry (inr f g) :=
  (isPushout f g).isometry_right

end Pushout

end

namespace IsPushout

variable {S T S' T' P' : Type*}
  [NormedCommRing S] [NormedCommRing T]
  [SeminormedCommRing S'] [IsUltrametricDist S']
  [SeminormedCommRing T'] [IsUltrametricDist T']
  [NormedCommRing P'] [IsUltrametricDist P'] [CompleteSpace P']
  [NormOneLeOne S] [NormOneLeOne T] [NormOneLeOne S'] [NormOneLeOne T']
  {f :ContractiveHom K S} {g :ContractiveHom K T} {i :ContractiveHom S P} {j :ContractiveHom T P}
  {f' :ContractiveHom K S'} {g' :ContractiveHom K T'} {i' :ContractiveHom S' P'} {j' :ContractiveHom T' P'}

/-- An induced map on pushouts is an isometry if both factor maps are.
Here the first pushout's factors are normed (not just seminormed). -/
theorem isometry_map (h : IsPushout f g i j) (h' : IsPushout f' g' i' j')
    (a :ContractiveHom S S') (b :ContractiveHom T T') (l :ContractiveHom P P')
    (hf : a.comp f = f') (hg : b.comp g = g')
    (hi : l.comp i = i'.comp a) (hj : l.comp j = j'.comp b)
    (ha : Isometry a) (hb : Isometry b) : Isometry l := by
  subst f'
  subst g'
  let := f.toNormedAlgebra
  let := g.toNormedAlgebra
  let := (a.comp f).toNormedAlgebra
  let := (b.comp g).toNormedAlgebra
  obtain ⟨v, hv, hd, he⟩ := h.exists_dense_isometry rfl rfl
  obtain ⟨v', hv', -, he'⟩ := h'.exists_dense_isometry rfl rfl
  let A : S →ₗ[K] S' := AlgHom.toLinearMap { a.toRingHom with commutes' := fun _ => rfl }
  let B : T →ₗ[K] T' := AlgHom.toLinearMap { b.toRingHom with commutes' := fun _ => rfl }
  have sq (x : S ⊗[K] T) : l (v x) = v' (TensorProduct.map A B x) := by
    induction x with
    | tmul s t =>
      rw [he, TensorProduct.map_tmul, he', map_mul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun hi s) (DFunLike.congr_fun hj t)
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine (AddMonoidHomClass.isometry_iff_norm l).mpr fun z => ?_
  induction z using hd.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [sq, (AddMonoidHomClass.isometry_iff_norm v).mp hv,
        (AddMonoidHomClass.isometry_iff_norm v').mp hv']
    exact Tensor.norm_map A B ha.injective hb.injective
      ((AddMonoidHomClass.isometry_iff_norm a).mp ha)
      ((AddMonoidHomClass.isometry_iff_norm b).mp hb) x

end IsPushout
end OAI.Analysis.Nonarchimedean.Tensor
end
-- <<< OAI.Analysis.Nonarchimedean.Tensor.Isometry


-- >>> OAI.Analysis.Nonarchimedean.Tensor.Rank
section
/-!
# Tensor rank

* `rank`: tensor rank (minimal number of pure tensors).
* `zero_of_norm_zero`: ultrametric projective tensor seminorm separates points
  over a complete field.
* `exists_limit_of_bounded_rank` proves completeness for tensors of rank at most
  `r` when both spaces are Banach.

For completeness, after reducing to spaces of countable type, we exploit availability
of enough continuous linear forms to find a persistent pivot. Schur complements then
drop the rank, letting us reconstruct a limit inductively.
-/

section

noncomputable section
open scoped TensorProduct
open Module OAI.Analysis.Nonarchimedean.NormedSpace

namespace OAI.Analysis.Nonarchimedean.Tensor

section Algebraic

variable {K X Y ι : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def sliceLeft (f : X →ₗ[K] K) : X ⊗[K] Y →ₗ[K] Y :=
  (TensorProduct.lid K Y).toLinearMap ∘ₗ f.rTensor _

def sliceRight (g : Y →ₗ[K] K) : X ⊗[K] Y →ₗ[K] X :=
  (TensorProduct.rid K X).toLinearMap ∘ₗ g.lTensor _

theorem sliceLeft_tmul (f : X →ₗ[K] K) (x : X) (y : Y) : sliceLeft f (x ⊗ₜ[K] y) = f x • y := by
  simp [sliceLeft]

theorem sliceRight_tmul (g : Y →ₗ[K] K) (x : X) (y : Y) : sliceRight g (x ⊗ₜ[K] y) = g y • x := by
  simp [sliceRight]

theorem slice_swap (f : X →ₗ[K] K) (g : Y →ₗ[K] K) (z : X ⊗[K] Y) :
    g (sliceLeft f z) = f (sliceRight g z) := by
  induction z with
  | tmul => simp [sliceLeft_tmul, sliceRight_tmul, mul_comm]
  | add _ _ h h' => simp only [map_add, h, h']

theorem ext_sliceRight {z z' : X ⊗[K] Y} (h : ∀ g, sliceRight g z = sliceRight g z') : z = z' := by
  classical
  let b := Module.Free.chooseBasis K Y
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  exact h _

def leftSupport (z : X ⊗[K] Y) : Submodule K X :=
  Submodule.span K (Set.range fun g => sliceRight g z)

theorem slice_mem (g : Y →ₗ[K] K) (z : X ⊗[K] Y) : sliceRight g z ∈ leftSupport z :=
  Submodule.subset_span ⟨g, rfl⟩

theorem leftSupport_le {z : X ⊗[K] Y} {S : Submodule K X}
    (h : ∀ g, sliceRight g z ∈ S) : leftSupport z ≤ S :=
  Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact h g)

variable (K) in
theorem leftSupport_le_span [Fintype ι] (x : ι → X) (y : ι → Y) :
    leftSupport (∑ i, x i ⊗ₜ[K] y i) ≤ Submodule.span K (Set.range x) := by
  refine leftSupport_le fun g => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [sliceRight_tmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

instance leftSupport_finite (z : X ⊗[K] Y) : Module.Finite K (leftSupport z) := by
  obtain ⟨_, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have := Module.Finite.span_of_finite K (Set.finite_range x)
  exact Submodule.finiteDimensional_of_le (leftSupport_le_span K x y)

/-- The dimension of the span of the right slices of a tensor. This is the minimum
number of pure tensors needed to express it by `rank_le_card` and `exists_sum_tmul_rank`. -/
def rank (z : X ⊗[K] Y) : ℕ := finrank K (leftSupport z)

variable (K) in
theorem rank_le_card [Fintype ι] (x : ι → X) (y : ι → Y) :
    rank (∑ i, x i ⊗ₜ[K] y i) ≤ Fintype.card ι := by
  have := Module.Finite.span_of_finite K (Set.finite_range x)
  exact (Submodule.finrank_mono (leftSupport_le_span K x y)).trans (finrank_range_le_card x)

theorem eq_basis_sum (z : X ⊗[K] Y) [Fintype ι] (b : Basis ι K (leftSupport z)) (f : ι → X →ₗ[K] K)
    (hf : ∀ i x, f i x.val = b.coord i x) :
    z = ∑ i, (b i : X) ⊗ₜ[K] sliceLeft (f i) z := by
  refine ext_sliceRight fun g => ?_
  let a : leftSupport z := ⟨_, slice_mem g z⟩
  simp only [map_sum, sliceRight_tmul, slice_swap]
  change a.val = ∑ i, f i a.val • (b i).val
  simp_rw [hf]
  simpa only [Basis.coord_apply, Submodule.coe_subtype, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg (leftSupport z).subtype (b.sum_repr a).symm

theorem exists_basis_sum (z : X ⊗[K] Y) [Fintype ι] (b : Basis ι K (leftSupport z)) :
    ∃ y : ι → Y, z = ∑ i, (b i : X) ⊗ₜ[K] y i := by
  choose f hf using fun i => (b.coord i).exists_extend
  exact ⟨_, eq_basis_sum z b f (fun i x => LinearMap.congr_fun (hf i) x)⟩

theorem exists_sum_tmul_rank (z : X ⊗[K] Y) :
    ∃ (x : Fin (rank z) → X) (y : Fin (rank z) → Y), z = ∑ i, x i ⊗ₜ[K] y i :=
  ⟨_, exists_basis_sum z (Module.finBasis ..)⟩

theorem rank_zero : rank (0 : X ⊗[K] Y) = 0 := by
  simpa using rank_le_card K (0 : Fin 0 → X) (0 : Fin 0 → Y)

theorem zero_of_rank_zero {z : X ⊗[K] Y} (h : rank z = 0) : z = 0 := by
  obtain ⟨x, y, h'⟩ := h ▸ exists_sum_tmul_rank z
  simpa using h'

theorem rank_map_le {X' Y' : Type*}
    [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']
    (f : X →ₗ[K] X') (g : Y →ₗ[K] Y') (z : X ⊗[K] Y) :
    rank (TensorProduct.map f g z) ≤ rank z := by
  obtain ⟨x, y, h⟩ := exists_sum_tmul_rank z
  conv_lhs => rw [h, map_sum]; simp only [TensorProduct.map_tmul]
  simpa only [Fintype.card_fin] using rank_le_card K (fun i => f (x i)) (fun i => g (y i))

theorem rank_add_tmul_le (z : X ⊗[K] Y) (u : X) (v : Y) :
    rank (z + u ⊗ₜ[K] v) ≤ rank z + 1 := by
  obtain ⟨x, y, h⟩ := exists_sum_tmul_rank z
  conv_lhs => rw [add_comm, h]
  simpa [Fin.sum_univ_succ] using rank_le_card K
    (Fin.cons u x : Fin _ → X) (Fin.cons v y : Fin _ → Y)

/-- Rank drops on taking a Schur complement. -/
theorem rank_schurComplement_lt (z : X ⊗[K] Y) (f : X →ₗ[K] K) (g : Y →ₗ[K] K) (ha : g (sliceLeft f z) ≠ 0) :
    rank (z - sliceRight g z ⊗ₜ[K] ((g (sliceLeft f z))⁻¹ • sliceLeft f z)) < rank z := by
  apply Submodule.finrank_lt_finrank_of_lt
  rw [slice_swap] at ha ⊢
  let a := sliceRight g z
  let w := z - a ⊗ₜ[K] ((f a)⁻¹ • sliceLeft f z)
  change leftSupport w < leftSupport z
  have hz : sliceLeft f w = 0 := by
    rw [show w = _ - _ from rfl, map_sub, sliceLeft_tmul, smul_inv_smul₀ ha, sub_self]
  have hk : leftSupport w ≤ LinearMap.ker f := leftSupport_le fun g' => by
    rw [LinearMap.mem_ker, ← slice_swap, hz, map_zero]
  refine lt_of_le_not_ge (leftSupport_le fun g' => ?_) (fun he => ha (hk (he (slice_mem g z))))
  rw [show w = _ - _ from rfl, map_sub, sliceRight_tmul]
  exact Submodule.sub_mem _ (slice_mem _ _) (Submodule.smul_mem _ _ (slice_mem _ _))

end Algebraic

open Filter Topology

variable {K X Y : Type*} [NormedField K]
  [NormedAddCommGroup X] [NormedSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y]

variable (K) in
theorem tendsto_tmul {α : Type*} {l : Filter α} {x : α → X} {y : α → Y} {u : X} {v : Y}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) :
    Tendsto (fun a => x a ⊗ₜ[K] y a) l (𝓝 (u ⊗ₜ[K] v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun a => ‖x a - u‖ * ‖y a‖ + ‖u‖ * ‖y a - v‖) l (𝓝 0) := by
    simpa using ((hx.sub_const u).norm.mul hy.norm).add
      (tendsto_const_nhds (x := ‖u‖) |>.mul (hy.sub_const v).norm)
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) h
  refine (dist_triangle _ (u ⊗ₜ[K] y a) _).trans ?_
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub]
  exact add_le_add (norm_tmul_le ..) (norm_tmul_le ..)

theorem norm_sliceLeft [IsUltrametricDist Y] (f : X →ₗ[K] K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c * ‖x‖) (z : X ⊗[K] Y) : ‖sliceLeft f z‖ ≤ c * ‖z‖ :=
  norm_bound_of_tmul _ hc (by
    intro x y
    rw [sliceLeft_tmul, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)) z

theorem norm_sliceRight [IsUltrametricDist X] (g : Y →ₗ[K] K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ‖g y‖ ≤ c * ‖y‖) (z : X ⊗[K] Y) : ‖sliceRight g z‖ ≤ c * ‖z‖ :=
  norm_bound_of_tmul _ hc (by
    intro x y
    rw [sliceRight_tmul, norm_smul, mul_comm ‖x‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h y) (norm_nonneg _)) z

variable (K X) in
private def HasCountableType : Prop :=
  ∃ s : Set X, s.Countable ∧ Dense (Submodule.span K s : Set X)

section Countable

variable [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist X]

private theorem decomp_bounded (hX : HasCountableType K X) (z : X ⊗[K] Y) :
    ∃ (x : Fin (rank z) → X) (f : Fin (rank z) → X →ₗ[K] K),
      z = ∑ i, x i ⊗ₜ[K] sliceLeft (f i) z ∧
      ∀ i, ∃ c, 0 ≤ c ∧ (∀ u, ‖f i u‖ ≤ c * ‖u‖) ∧ ‖x i‖ * c = 4 := by
  have two : (1 : ℝ) < 2 := by norm_num
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K (leftSupport z) two
  have pos (i) : 0 < ‖b i‖ := norm_pos_iff.mpr (b.ne_zero i)
  obtain ⟨s, hs, hd⟩ := hX
  have hcoord (i) (u : leftSupport z) : ‖b.coord i u‖ ≤ (2 / ‖b i‖) * ‖u‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pos i), Basis.coord_apply]
    exact hb.bound_repr u i
  choose f hf hc using fun i => exists_extension_of_countable_span _ (by positivity) (hcoord i) hs
    (hd.mono (SetLike.coe_subset_coe.mpr le_sup_right)) two
  refine ⟨_, f, eq_basis_sum z b f hf, fun i => ⟨_, by positivity, hc i, ?_⟩⟩
  change ‖b i‖ * _ = 4
  rw [← mul_div_assoc, mul_div_cancel₀ _ (pos i).ne']
  norm_num

variable [IsUltrametricDist Y]

private theorem zero_of_countableType (hX : HasCountableType K X) (z : X ⊗[K] Y) (hz : ‖z‖ = 0) : z = 0 := by
  obtain ⟨x, f, h, hf⟩ := decomp_bounded hX z
  refine h.trans (Finset.sum_eq_zero fun i _ => ?_)
  obtain ⟨c, hc, hi, -⟩ := hf i
  have hi' := norm_sliceLeft _ hc hi z
  rw [hz, mul_zero, norm_le_zero_iff] at hi'
  rw [hi', TensorProduct.tmul_zero]

private theorem persistent [CompleteSpace Y] (hX : HasCountableType K X) (z : ℕ → X ⊗[K] Y)
    (hz : CauchySeq z) (hne : ¬ Tendsto z atTop (𝓝 0)) :
    ∃ (f : X →ₗ[K] K) (c : ℝ), 0 ≤ c ∧ (∀ u, ‖f u‖ ≤ c * ‖u‖) ∧
      ∃ y ≠ 0, Tendsto (fun n => sliceLeft f (z n)) atTop (𝓝 y) := by
  by_contra! h
  apply hne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz (ε / 5) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  obtain ⟨x, f, he, hf⟩ := decomp_bounded hX (z n)
  rw [he]
  refine lt_of_le_of_lt ?_ (show 4 * (ε / 5) < ε by linarith)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
  · positivity
  intro i _
  obtain ⟨c, hc, hi, hc'⟩ := hf i
  rw [← hc', mul_assoc]
  refine (norm_tmul_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((AddMonoidHomClass.lipschitz_of_bound
    _ _ (norm_sliceLeft _ hc hi)).uniformContinuous.comp_cauchySeq hz)
  have hy0 : y = 0 := Classical.byContradiction fun hne => h _ _ hc hi y hne hy
  rw [← dist_zero_right, ← hy0]
  apply le_of_tendsto (tendsto_const_nhds.dist hy)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [Function.comp_apply, dist_eq_norm_sub, ← map_sub]
  refine (norm_sliceLeft _ hc hi _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← dist_eq_norm_sub]
  exact (hN n hn m hm).le

private theorem separates (hX : HasCountableType K X) (x : X) (hne : x ≠ 0) :
    ∃ (f : X →ₗ[K] K) (c : ℝ), 0 ≤ c ∧ (∀ u, ‖f u‖ ≤ c * ‖u‖) ∧ f x ≠ 0 := by
  by_contra! h
  obtain ⟨_, f, he, hf⟩ := decomp_bounded hX (x ⊗ₜ[K] (1 : K))
  have zero : x ⊗ₜ[K] (1 : K) = 0 := he.trans (Finset.sum_eq_zero fun i _ => by
    obtain ⟨c, hc, hi, -⟩ := hf i
    rw [sliceLeft_tmul, h _ _ hc hi, zero_smul, TensorProduct.tmul_zero])
  apply hne
  simpa using congrArg (TensorProduct.rid K X) zero

private theorem limit_of_countableType [CompleteSpace X] [CompleteSpace Y]
    (hX : HasCountableType K X) (hY : HasCountableType K Y)
    (z : ℕ → X ⊗[K] Y) (hz : CauchySeq z) (r : ℕ) (hr : ∀ᶠ n in atTop, rank (z n) ≤ r) :
    ∃ w, rank w ≤ r ∧ Tendsto z atTop (𝓝 w) := by
  induction r generalizing z with
  | zero =>
    refine ⟨0, rank_zero.le, tendsto_const_nhds.congr' ?_⟩
    exact hr.mono fun n hn => (zero_of_rank_zero (Nat.eq_zero_of_le_zero hn)).symm
  | succ r ih =>
    by_cases hne : Tendsto z atTop (𝓝 0)
    · exact ⟨_, by simp [rank_zero], hne⟩
    obtain ⟨f, -, -, -, y, hy0, hy⟩ := persistent hX z hz hne
    obtain ⟨g, c, hc, hg, hgy⟩ := separates hY y hy0
    have ha : Tendsto (fun n => g (sliceLeft f (z n))) atTop (𝓝 (g y)) :=
      ((AddMonoidHomClass.lipschitz_of_bound _ _ hg).continuous.tendsto y).comp hy
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((AddMonoidHomClass.lipschitz_of_bound _ _
      (norm_sliceRight _ hc hg)).uniformContinuous.comp_cauchySeq hz)
    let p (n) := sliceRight g (z n) ⊗ₜ[K] ((g (sliceLeft f (z n)))⁻¹ • sliceLeft f (z n))
    have hp : Tendsto p atTop (𝓝 (x ⊗ₜ[K] ((g y)⁻¹ • y))) :=
      tendsto_tmul K hx ((ha.inv₀ hgy).smul hy)
    have hz' : CauchySeq (fun n => z n - p n) :=
      uniformContinuous_sub.comp_cauchySeq (hz.prodMk hp.cauchySeq)
    obtain ⟨w, hw, ht⟩ := ih _ hz' (by
      filter_upwards [hr, ha.eventually_ne hgy] with n hrn hn
      exact Nat.lt_succ_iff.mp ((rank_schurComplement_lt _ _ _ hn).trans_le hrn))
    refine ⟨w + x ⊗ₜ[K] ((g y)⁻¹ • y), (rank_add_tmul_le ..).trans (Nat.succ_le_succ hw), ?_⟩
    simpa using ht.add hp

end Countable

variable (K) in
private theorem exists_submodule_countableType {ι : Type*} [Countable ι] (x : ι → X) :
    ∃ S : Submodule K X, IsClosed (S : Set X) ∧ HasCountableType K S ∧ ∀ i, x i ∈ S := by
  let V := Submodule.span K (Set.range x)
  let S := V.topologicalClosure
  have hx (i) : x i ∈ S := V.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
  let x' : ι → S := fun i => ⟨_, hx i⟩
  refine ⟨S, V.isClosed_topologicalClosure, ⟨_, Set.countable_range x', ?_⟩, hx⟩
  refine IsInducing.subtypeVal.dense_iff.mpr fun y => ?_
  change y.val ∈ closure (Submodule.map S.subtype (Submodule.span K (Set.range x')) : Set X)
  rw [Submodule.map_span, ← Set.range_comp]
  exact y.property

private theorem reduce_to_countableType (z : ℕ → X ⊗[K] Y) :
    ∃ (S : Submodule K X) (T : Submodule K Y), IsClosed (S : Set X) ∧ IsClosed (T : Set Y) ∧
      HasCountableType K S ∧ HasCountableType K T ∧ ∃ z' : ℕ → S ⊗[K] T,
        TensorProduct.map S.subtype T.subtype ∘ z' = z ∧
        ∀ n, rank (z' n) ≤ rank (z n) := by
  choose x y he using fun n => exists_sum_tmul_rank (z n)
  obtain ⟨S, hS, hS', hx⟩ := exists_submodule_countableType K (Sigma.uncurry x)
  obtain ⟨T, hT, hT', hy⟩ := exists_submodule_countableType K (Sigma.uncurry y)
  let x' (n) (i) : S := ⟨x n i, hx ⟨n, i⟩⟩
  let y' (n) (i) : T := ⟨y n i, hy ⟨n, i⟩⟩
  refine ⟨_, _, hS, hT, hS', hT', fun n => ∑ i, x' n i ⊗ₜ[K] y' n i, ?_, fun n => ?_⟩
  · funext n
    simp only [Function.comp_apply, map_sum, TensorProduct.map_tmul]
    exact (he n).symm
  · simpa only [Fintype.card_fin] using rank_le_card K (x' n) (y' n)

variable [IsUltrametricDist X] [IsUltrametricDist Y]

theorem isometry_subtype (S : Submodule K X) (T : Submodule K Y) :
    Isometry (TensorProduct.map S.subtype T.subtype) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_map _ _ Subtype.val_injective Subtype.val_injective
    (fun _ => rfl) (fun _ => rfl))

variable [IsUltrametricDist K] [CompleteSpace K]

/-- The ultrametric tensor seminorm separates over a complete base. -/
theorem zero_of_norm_zero (z : X ⊗[K] Y) (hz : ‖z‖ = 0) : z = 0 := by
  obtain ⟨S, T, -, -, hS, -, z', he, -⟩ := reduce_to_countableType (fun _ => z)
  have h : TensorProduct.map S.subtype T.subtype (z' 0) = z := congrFun he 0
  have h' : ‖z' 0‖ = 0 := by
    rwa [← (isometry_subtype S T).norm_map_of_map_zero (map_zero _), h]
  rw [← h, zero_of_countableType hS _ h', map_zero]

/-- Completeness for tensors of bounded rank. -/
theorem exists_limit_of_bounded_rank [CompleteSpace X] [CompleteSpace Y] (z : ℕ → X ⊗[K] Y)
    (hz : CauchySeq z) (r : ℕ) (hr : ∀ᶠ n in atTop, rank (z n) ≤ r) :
    ∃ w, rank w ≤ r ∧ Tendsto z atTop (𝓝 w) := by
  obtain ⟨S, T, hS, hT, hS', hT', z', rfl, he⟩ := reduce_to_countableType z
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  have : CompleteSpace T := hT.isComplete.completeSpace_coe
  have hi := isometry_subtype S T
  have hz' : CauchySeq z' := by
    rw [CauchySeq, ← hi.isUniformInducing.cauchy_map_iff, map_map]
    exact hz
  obtain ⟨w, hw, ht⟩ := limit_of_countableType hS' hT' _ hz' r (hr.mono (fun n => (he n).trans))
  exact ⟨_, (rank_map_le ..).trans hw, (hi.continuous.tendsto w).comp ht⟩

end OAI.Analysis.Nonarchimedean.Tensor
end
-- <<< OAI.Analysis.Nonarchimedean.Tensor.Rank


-- >>> OAI.Analysis.Nonarchimedean.Tensor.Idempotent
section
/-!
# Idempotents in the completed tensor product

Over a complete ultrametric field of characteristic p, passing to the completed
tensor product of two Banach algebras does not create new idempotents.
The key point is that iterating Frobenius does not increase tensor rank.

We deduce: if the base is separably closed in the left algebra, idempotents come
from the right algebra. Thus if the latter is connected, so is the completed
tensor product.
-/

section
noncomputable section
open scoped TensorProduct
open Polynomial Module Filter Topology

namespace OAI.Analysis.Nonarchimedean.Tensor

section Algebraic

variable {K S T : Type*} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  (p : ℕ) [CharP K p]

private theorem separable_of_tail {x : S}
    (h : x ∈ Submodule.span K (Set.range fun n : ℕ => x ^ (p ^ (n+1)))) :
    IsSeparable K x := by
  let V := (LinearMap.ker (derivative (R := K))).map (aeval x).toLinearMap
  suffices x ∈ V by
    obtain ⟨f, hf, he⟩ := this
    change derivative f = 0 at hf
    change aeval x f = x at he
    have hs : (X - f).Separable := ⟨0, 1, by simp [hf]⟩
    exact hs.of_dvd (minpoly.dvd _ _ (by simp [he]))
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨n, rfl⟩
  refine ⟨X ^ (p ^ (n+1)), ?_, ?_⟩
  · change derivative (R := K) _ = 0
    rw [derivative_X_pow]
    simp
  · change aeval x _ = _
    simp

private theorem eventually_separable (V : Submodule K S) [Module.Finite K V]
    (x : S) (hx : ∀ n : ℕ, x ^ (p ^ n) ∈ V) :
    ∀ᶠ n : ℕ in atTop, IsSeparable K (x ^ (p ^ n)) := by
  let u (n : ℕ) := x ^ (p ^ n)
  let W (n : ℕ) := Submodule.span K (u '' Set.Ici n)
  have hWV (n) : W n ≤ V := Submodule.span_le.mpr (by rintro _ ⟨m, -, rfl⟩; exact hx m)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := wellFounded_lt.has_min (Set.range fun n => finrank K (W n))
    (Set.range_nonempty _)
  filter_upwards [eventually_ge_atTop m] with n hn
  have := Submodule.finiteDimensional_of_le (hWV m)
  have he : W (n+1) = W m :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (by omega))))
      (le_of_not_gt (hm _ ⟨_, rfl⟩))
  have hun : u n ∈ W (n+1) := he.symm ▸ Submodule.subset_span ⟨n, hn, rfl⟩
  apply separable_of_tail p
  refine Submodule.span_mono ?_ hun
  rintro _ ⟨k, hk : n+1 ≤ k, rfl⟩
  refine ⟨k-n-1, ?_⟩
  dsimp only [u]
  rw [← pow_mul, ← pow_add, show n + (k-n-1 + 1) = k by omega]

variable [Fact (Nat.Prime p)]

private theorem decomp_frob {ι : Type*} [Fintype ι] {z : S ⊗[K] T} {x : ι → S} {y : ι → T}
    (he : z = ∑ i, x i ⊗ₜ[K] y i) (n : ℕ) :
    z ^ (p ^ n) = ∑ i, (x i ^ (p ^ n)) ⊗ₜ[K] (y i ^ (p ^ n)) := by
  cases subsingleton_or_nontrivial (S ⊗[K] T)
  · exact Subsingleton.elim ..
  have := charP_of_injective_algebraMap (algebraMap K (S ⊗[K] T)).injective p
  rw [he, sum_pow_char_pow]
  simp only [Algebra.TensorProduct.tmul_pow]

theorem rank_frobenius_le (z : S ⊗[K] T) (n : ℕ) : rank (z ^ (p ^ n)) ≤ rank z := by
  obtain ⟨x, y, he⟩ := exists_sum_tmul_rank z
  rw [decomp_frob p he n]
  simpa only [Fintype.card_fin] using
    rank_le_card K (fun i => x i ^ (p ^ n)) (fun i => y i ^ (p ^ n))

include p

/-- Idempotents in the algebraic tensor product have a decomposition with
separable left coefficients. Indeed every Frobenius twist of an optimal
decomposition is again optimal; so the Frobenius orbits of the left coefficients
lie in a fixed finite-dimensional space. -/
theorem exists_separable_decomposition (z : S ⊗[K] T) (hz : IsIdempotentElem z) :
    ∃ (x : Fin (rank z) → S) (y : Fin (rank z) → T),
      z = ∑ i, x i ⊗ₜ[K] y i ∧ ∀ i, IsSeparable K (x i) := by
  obtain ⟨x, y, he⟩ := exists_sum_tmul_rank z
  let a (n : ℕ) i := x i ^ (p ^ n)
  let b (n : ℕ) i := y i ^ (p ^ n)
  have he' (n) : z = ∑ i, a n i ⊗ₜ[K] b n i :=
    (hz.pow_eq (pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero)).symm.trans
      (decomp_frob p he n)
  have eq (n) : leftSupport z = Submodule.span K (Set.range (a n)) := by
    have := Module.Finite.span_of_finite K (Set.finite_range (a n))
    apply Submodule.eq_of_le_of_finrank_le
    · conv_lhs => rw [he' n]
      exact leftSupport_le_span K (a n) (b n)
    · exact (finrank_range_le_card (a n)).trans (Fintype.card_fin _).le
  have ev : ∀ᶠ n in atTop, ∀ i, IsSeparable K (a n i) := eventually_all.mpr fun i =>
    eventually_separable p (leftSupport z) _ fun n => by rw [eq n]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := ev.exists
  exact ⟨_, _, he' n, hn⟩

theorem idempotent_eq_right (z : S ⊗[K] T) (hz : IsIdempotentElem z)
    (hsep : ∀ s : S, IsSeparable K s → s ∈ Set.range (algebraMap K S)) :
    ∃ t : T, z = 1 ⊗ₜ[K] t := by
  obtain ⟨x, y, he, hx⟩ := exists_separable_decomposition p z hz
  choose a ha using fun i => hsep _ (hx i)
  refine ⟨∑ i, a i • y i, he.trans ?_⟩
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

end Algebraic

variable {K S T P : Type*} [NormedField K] [NormedCommRing S] [NormedCommRing T] [NormedCommRing P]
  [NormedAlgebra K S] [NormedAlgebra K T]
  [IsUltrametricDist K] [IsUltrametricDist S] [IsUltrametricDist T]
  [CompleteSpace K] [CompleteSpace S] [CompleteSpace T]
  (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]

include p in
/-- Completion does not create new idempotents. -/
theorem idempotent_descends (l : S ⊗[K] T →+* P)
    (hi : Isometry l) (hd : DenseRange l) (e : P) (he : IsIdempotentElem e) :
    ∃ z : S ⊗[K] T, IsIdempotentElem z ∧ l z = e := by
  cases subsingleton_or_nontrivial P
  · exact ⟨0, by simp [IsIdempotentElem], Subsingleton.elim ..⟩
  have := charP_of_injective_ringHom (l.comp (algebraMap K _)).injective p
  have hp : Nat.Prime p := Fact.out
  obtain ⟨x, hx⟩ := hd.exists_dist_lt e zero_lt_one
  rw [dist_comm, dist_eq_norm_sub] at hx
  let u (n : ℕ) := x ^ (p ^ n)
  have lim : Tendsto (l ∘ u) atTop (𝓝 e) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).congr fun n => ?_
    dsimp only [u, Function.comp_apply]
    rw [sub_pow_char_pow, map_pow, he.pow_eq (pow_ne_zero _ hp.ne_zero)]
  have hc : CauchySeq u := by
    rw [CauchySeq, ← hi.isUniformInducing.cauchy_map_iff, map_map]
    exact lim.cauchySeq
  obtain ⟨z, -, hz⟩ := exists_limit_of_bounded_rank u hc (rank x)
    (Eventually.of_forall (rank_frobenius_le p x))
  have hze : l z = e := tendsto_nhds_unique ((hi.continuous.tendsto z).comp hz) lim
  refine ⟨z, ?_, hze⟩
  suffices z * z - z = 0 from sub_eq_zero.mp this
  apply zero_of_norm_zero
  rw [← hi.norm_map_of_map_zero (map_zero _), map_sub, map_mul, hze, he.eq, sub_self, norm_zero]

end OAI.Analysis.Nonarchimedean.Tensor

namespace OAI.Analysis.Nonarchimedean.Tensor.IsPushout

variable {K S T P : Type*} [NormedField K] [NormedCommRing S] [NormedCommRing T] [NormedCommRing P]
  [NormedAlgebra K S]
  [IsUltrametricDist K] [IsUltrametricDist S] [IsUltrametricDist T] [IsUltrametricDist P]
  [CompleteSpace K] [CompleteSpace S] [CompleteSpace T] [CompleteSpace P]
  [NormOneClass S] [NormOneLeOne T]
  {g :ContractiveHom K T} {i :ContractiveHom S P} {j :ContractiveHom T P}
  (h : IsPushout (ContractiveHom.algebraMap K S) g i j)
  (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]

open scoped Tensor

include h p

theorem idempotent_eq_right (hsep : ∀ s : S, IsSeparable K s → s ∈ Set.range (algebraMap K S))
    (e : P) (he : IsIdempotentElem e) :
    ∃ t : T, IsIdempotentElem t ∧ e = j t := by
  let := g.toNormedAlgebra
  obtain ⟨l, hi, hd, hl⟩ := h.exists_dense_isometry rfl rfl
  obtain ⟨z, hz, hze⟩ := Tensor.idempotent_descends p l.toRingHom hi hd e he
  obtain ⟨t, rfl⟩ := Tensor.idempotent_eq_right p z hz hsep
  change l _ = _ at hze
  rw [hl, map_one, one_mul] at hze
  refine ⟨t, h.isometry_right.injective ?_, hze.symm⟩
  rw [map_mul, hze, he.eq]

theorem idempotent_zero_or_one [NoZeroDivisors T]
    (hsep : ∀ s : S, IsSeparable K s → s ∈ Set.range (algebraMap K S))
    (e : P) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨t, ht, rfl⟩ := h.idempotent_eq_right p hsep e he
  have : t * (t - 1) = 0 := by rw [mul_sub, mul_one, ht.eq, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · left; rw [h0, map_zero]
  · right; rw [sub_eq_zero.mp h1, map_one]

end OAI.Analysis.Nonarchimedean.Tensor.IsPushout
end
-- <<< OAI.Analysis.Nonarchimedean.Tensor.Idempotent

