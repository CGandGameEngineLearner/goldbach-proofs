
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.ValuationOrbit

/-!
# Change of prolongation for geometric Frobenius
-/



noncomputable section
namespace LFInfra.LocalGlobalWild.WeilPlaceConjugacy
open AbsoluteInertia FunctionFieldWeilProjection IsLocalRing ValuationOrbit
open scoped Pointwise

open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace LFInfra.LocalGlobalWild.ValuationOrbit

variable {F k : Type*} [Field F] [Field k] [Algebra k F]
  (v : GlobalFunctionFieldPlace k F) (V W : Above v)

theorem inside (a : orbitRing v V) : a.val ∈ W.val := by
  have := integral v V
  have hi := (Algebra.IsIntegral.isIntegral (R := v.valSubring) a).map (orbitRing v V).val
  obtain ⟨q, hm, hq⟩ := hi
  refine integral_root W.val a.val _ (hm.map (algebraMap v.valSubring (SeparableClosure F))) ?_ ?_
  · rw [Polynomial.eval_map]
    exact hq
  intro n
  rw [Polynomial.coeff_map, IsScalarTower.algebraMap_apply v.valSubring F (SeparableClosure F), W.property]
  exact (q.coeff n).property

theorem orbit_le : orbitRing v V ≤ orbitRing v W := by
  intro a ha g
  exact inside v V W (g • (⟨a, ha⟩ : orbitRing v V))

def restrictAt : orbitRing v V →+* ResidueField W.val :=
  (reduce v W).comp (Subalgebra.inclusion (orbit_le v V W)).toRingHom

theorem restrict_ne (b : orbitRing v V) :
    restrictAt v V W b ≠ 0 ↔ b.val ≠ 0 ∧ b.val⁻¹ ∈ W.val :=
  reduce_ne v W (Subalgebra.inclusion (orbit_le v V W) b)

theorem under_eq :
    (prime v V).under v.valSubring = (RingHom.ker (restrictAt v V W)).under v.valSubring := by
  rw [← (lies v V).over, (lies v W).over]
  ext x
  rw [Ideal.mem_under, Ideal.mem_under]
  rfl

theorem field_move : ∃ g : Absolute F, g • V.val = W.val := by
  let : TopologicalSpace (orbitRing v V) := ⊥
  have : DiscreteTopology (orbitRing v V) := ⟨rfl⟩
  have := action_continuous v V
  have : (prime v V).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker (restrictAt v V W)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := v.valSubring) (G := Absolute F) _ _ (under_eq v V W)
  -- Test the same integral elements at the two prolongations.
  have key (b : orbitRing v V) :
      reduce v V b ≠ 0 ↔ restrictAt v V W (g • b) ≠ 0 := by
    change b ∉ prime v V ↔ g • b ∉ RingHom.ker (restrictAt v V W)
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  refine ⟨g, ?_⟩
  ext x
  rw [ValuationSubring.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a,b,hn,hi,ha⟩ := clear_denominator v V y hy
    have hb := ((restrict_ne v V W _).mp ((key b).mp ((reduce_ne v V _).mpr ⟨hn, hi⟩))).2
    have he : g y = g a.val * (g b.val)⁻¹ := by
      rw [← ha, map_mul, mul_inv_cancel_right₀ ((map_ne_zero g).mpr hn)]
    change g y ∈ W.val
    rw [he]
    exact W.val.toSubring.mul_mem (inside v V W (g • a)) hb
  · intro hx
    obtain ⟨a,b,hn,hi,ha⟩ := clear_denominator v W x hx
    let a' : orbitRing v V := Subalgebra.inclusion (orbit_le v W V) a
    let b' : orbitRing v V := Subalgebra.inclusion (orbit_le v W V) b
    have hb : reduce v V (g⁻¹ • b') ≠ 0 := by
      rw [key, smul_inv_smul, restrict_ne]
      exact ⟨hn, hi⟩
    have hu := ((reduce_ne v V _).mp hb).2
    refine ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
    have he : g⁻¹ x = g⁻¹ a.val * (g⁻¹ b.val)⁻¹ := by
      rw [← ha, map_mul, mul_inv_cancel_right₀ ((map_ne_zero g⁻¹).mpr hn)]
    change g⁻¹ x ∈ V.val
    rw [he]
    exact V.val.toSubring.mul_mem (mem_base v V (g⁻¹ • a')) hu

theorem decomposition_closed (A : ValuationSubring (SeparableClosure F)) :
    IsClosed (A.decompositionSubgroup F : Set (Absolute F)) := by
  let : TopologicalSpace (SeparableClosure F) := ⊥
  have : DiscreteTopology (SeparableClosure F) := ⟨rfl⟩
  have : ContinuousSMul (Absolute F) (SeparableClosure F) :=
    continuousSMul_iff_stabilizer_isOpen.mpr (fun x => stabilizer_isOpen_of_isIntegral x)
  have he : (A.decompositionSubgroup F : Set (Absolute F)) =
      ⋂ x : SeparableClosure F, {g : Absolute F | g • x ∈ A ↔ x ∈ A} := by
    ext g
    rw [Set.mem_iInter]
    constructor
    · intro h x
      change g • x ∈ A ↔ x ∈ A
      have hs : g • A = A := h
      simpa only [hs] using (ValuationSubring.smul_mem_pointwise_smul_iff (g := g) (S := A) (x := x))
    · intro h
      apply MulAction.mem_stabilizer_iff.mpr
      ext x
      rw [ValuationSubring.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (h y).mpr hy
      · intro hx
        exact ⟨g⁻¹ • x, (h _).mp (by rwa [smul_inv_smul]), smul_inv_smul g x⟩
  rw [he]
  apply isClosed_iInter
  intro x
  exact (isClosed_discrete {y | y ∈ A ↔ x ∈ A}).preimage
    (continuous_id.smul (continuous_const (y := x)))

open WeilGroupDegree WeilContinuousExtension
theorem weil_factor {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [CompactSpace Γ] (c : Γ →* Multiplicative ProfiniteInt)
    (hc : ContinuousResidues c)
    (u : weilSubgroup c) (hu : degInt c u = 1)
    (D : Subgroup Γ) (hD : IsClosed (D : Set Γ))
    (s : weilSubgroup c) (hs : s.val ∈ D) (hd : 0 < degInt c s)
    (g : Γ) : ∃ w : weilSubgroup c, ∃ d ∈ D, w.val * d = g := by
  let n := degInt c s
  let S := Set.Ico (0 : ℤ) n
  have : Finite S := (Set.finite_Ico _ _).to_subtype
  -- Finitely many degree residues suffice. The remaining two factors are compact.
  let C : Set Γ := ⋃ i : S, ({(u ^ i.val).val} : Set Γ) * (c.ker : Set Γ) * (D : Set Γ)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun _ =>
    ((isCompact_singleton.mul (closed_ker c hc).isCompact).mul hD.isCompact).isClosed
  have hmem : g ∈ C := by
    refine (dense_weil c u hu hc).induction_on (p := fun x => x ∈ C) g hC ?_
    intro w
    let a := degInt c w
    let i : S := ⟨a % n, Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
    let z := a / n
    let b := (u ^ i.val)⁻¹ * w * (s ^ z)⁻¹
    have hpow (r : weilSubgroup c) (m : ℤ) : degInt c (r ^ m) = m * degInt c r := by
      change (degHom c (r ^ m)).toAdd = _
      rw [map_zpow]
      change m • degInt c r = _
      rw [zsmul_eq_mul, Int.cast_id]
    have hker : b.val ∈ c.ker := by
      apply (degInt_eq_zero_iff c b).mp
      simp only [b, degInt_mul, degInt_inv, hpow, hu, mul_one]
      change -(a % n) + a + -(z * n) = 0
      rw [mul_comm z n]
      have hh := Int.emod_add_mul_ediv a n
      dsimp [z]
      omega
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_mul.mpr ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hker,
      _, D.zpow_mem hs z, ?_⟩⟩
    change (u ^ i.val).val * ((u ^ i.val).val⁻¹ * w.val * (s.val ^ z)⁻¹) * (s.val ^ z) = w.val
    group
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨x, hx, d, hd', rfl⟩ := Set.mem_mul.mp hi
  obtain ⟨_, hy, b, hb, rfl⟩ := Set.mem_mul.mp hx
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  rw [← ker_deg_eq_ker_proj c] at hb
  obtain ⟨y, _, rfl⟩ := hb
  exact ⟨u ^ i.val * y, d, hd', rfl⟩

section Transitive
variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
  [Finite k]

include h in
theorem weil_move (l : ℕ) [Fact l.Prime] [CharP k l] :
    ∃ w : weilSubgroup (projection k F l), w.val • V.val = W.val := by
  have : T2Space (Absolute F) := TotallySeparatedSpace.t2Space
  obtain ⟨s, ⟨a, ha, he⟩, hd⟩ := weil_lift v V h l
  obtain ⟨g, hg⟩ := field_move v V W
  obtain ⟨u, hu⟩ := exists_degree_one k F l h
  obtain ⟨w, d, hD, he'⟩ := weil_factor (projection k F l) (continuous_residues k F l) u hu
    _ (decomposition_closed V.val) s (he.symm ▸ a.property) (by rw [hd]; exact_mod_cast degree_pos v h) g
  refine ⟨w, ?_⟩
  rw [← he', mul_smul, show d • V.val = V.val from hD] at hg
  exact hg

end Transitive

section Transport

variable (g : Absolute F) (hg : g • V.val = W.val)

def ringMove (g : Absolute F) (hg : g • V.val = W.val) : V.val ≃+* W.val where
  toFun x := ⟨g x.val, hg ▸ ValuationSubring.smul_mem_pointwise_smul g x.val V.val x.property⟩
  invFun y := ⟨g.symm y.val, by
    change g⁻¹ • y.val ∈ V.val
    have he : g⁻¹ • W.val = V.val := by rw [← hg, inv_smul_smul]
    exact he ▸ ValuationSubring.smul_mem_pointwise_smul g⁻¹ y.val W.val y.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)
  map_add' x y := Subtype.ext (map_add g x.val y.val)

def move (g : Absolute F) (hg : g • V.val = W.val)
    (s : V.val.decompositionSubgroup F) : W.val.decompositionSubgroup F :=
  ⟨g * s.val * g⁻¹, by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, ← hg, inv_smul_smul, mul_smul, show s.val • V.val = V.val from s.property]⟩

theorem transport_residue (s : V.val.decompositionSubgroup F) (z : ResidueField V.val) :
    move v V W g hg s • ResidueField.mapEquiv (ringMove v V W g hg) z =
      ResidueField.mapEquiv (ringMove v V W g hg) (s • z) := by
  obtain ⟨x, rfl⟩ := residue_surjective z
  let e := ringMove v V W g hg
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective e.toRingHom e.surjective
  have he (y : V.val) : ResidueField.mapEquiv e (residue V.val y) = residue W.val (e y) :=
    ResidueField.map_residue e.toRingHom y
  rw [← ResidueField.residue_smul, he, he, ← ResidueField.residue_smul]
  apply congrArg (residue W.val)
  apply Subtype.ext
  change (g * s.val * g⁻¹) • (g • x.val) = g • (s.val • x.val)
  rw [mul_smul, inv_smul_smul, mul_smul]

include hg in
theorem inertia_move (x : Absolute F) (hx : x ∈ inertia V.val) :
    g * x * g⁻¹ ∈ inertia W.val := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨move v V W g hg s, MonoidHom.mem_ker.mpr ?_, rfl⟩
  apply RingEquiv.ext
  intro z
  obtain ⟨y, rfl⟩ := (ResidueField.mapEquiv (ringMove v V W g hg)).surjective z
  have h : s • y = y := DFunLike.congr_fun (MonoidHom.mem_ker.mp hs) y
  exact (transport_residue v V W g hg s y).trans (congrArg _ h)

theorem frob_move (s : V.val.decompositionSubgroup F) (hs : IsGeometricFrob v V s) :
    IsGeometricFrob v W (move v V W g hg s) := by
  intro z
  let e := ResidueField.mapEquiv (ringMove v V W g hg)
  obtain ⟨y, rfl⟩ := e.surjective z
  have he : (move v V W g hg s)⁻¹ = move v V W g hg s⁻¹ := by
    apply Subtype.ext
    change (g * s.val * g⁻¹)⁻¹ = g * s.val⁻¹ * g⁻¹
    group
  rw [he, transport_residue v V W g hg s⁻¹ y, hs, map_pow]

end Transport

variable [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (w : weilSubgroup (projection k F p)) (hw : w.val • V.val = W.val)

include hw in
theorem unram_move {Z : Type*} [Group Z] (ρ : weilSubgroup (projection k F p) →* Z)
    (hu : ∀ a, a.val ∈ inertia V.val → ρ a = 1) :
    ∀ a, a.val ∈ inertia W.val → ρ a = 1 := by
  intro a ha
  have hi : w.val⁻¹ • W.val = V.val := by rw [← hw, inv_smul_smul]
  have hm := inertia_move v W V _ hi a.val ha
  rw [inv_inv] at hm
  have he := hu (w⁻¹ * a * w) hm
  rw [map_mul, map_mul, map_inv, mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel] at he
  exact he

include hw in
theorem lift_move (a : weilSubgroup (projection k F p)) (ha : Lifts v V p a) :
    Lifts v W p (w * a * w⁻¹) := by
  obtain ⟨s, hs, he⟩ := ha
  refine ⟨move v V W _ hw s, frob_move v V W _ hw s hs, ?_⟩
  change w.val * a.val * w.val⁻¹ = w.val * s.val * w.val⁻¹
  rw [he]

include hw in
theorem value_move {Z : Type*} [Group Z] (ρ : weilSubgroup (projection k F p) →* Z)
    (hu : ∀ a, a.val ∈ inertia V.val → ρ a = 1)
    (a b : weilSubgroup (projection k F p)) (ha : Lifts v V p a) (hb : Lifts v W p b) :
    ρ b = ρ w * ρ a * (ρ w)⁻¹ := by
  obtain ⟨s, hs, he⟩ := lift_move v V W p w hw a ha
  obtain ⟨t, ht, he'⟩ := hb
  have h := unramified_value v p W ρ (unram_move v V W p w hw ρ hu)
    t s ht hs b (w * a * w⁻¹) he' he
  rwa [map_mul, map_mul, map_inv] at h

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

include h in
theorem canonical_class {Z : Type*} [Group Z] (ρ : weilSubgroup (projection k F p) →* Z)
    (hu : ∀ a, a.val ∈ inertia V.val → ρ a = 1) :
    ∃! C : ConjClasses Z, ∀ U : Above v, ∀ a, Lifts v U p a → ConjClasses.mk (ρ a) = C := by
  obtain ⟨a, ha, _⟩ := weil_lift v V h p
  refine ⟨ConjClasses.mk (ρ a), ?_, fun C hC => (hC V a ha).symm⟩
  intro U b hb
  obtain ⟨r, hr⟩ := weil_move v V U h p
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
    ⟨ρ r, (value_move v V U p r hr ρ hu a b ha hb).symm⟩)).symm

end LFInfra.LocalGlobalWild.WeilPlaceConjugacy
end
