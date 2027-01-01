import Conjectures.LanglandsBridges.Assembly.FamilyFinite
import Conjectures.LanglandsBridges.BridgeV3NonzeroFiberAllHeckeRelations
open LiuAssembly LiuSynthesis V1Assembly Conjectures.LanglandsBridges
namespace LiuEisenstein
set_option maxHeartbeats 3600000
variable {G S P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ J Q : Subgroup G} {d : P → RadicalData Γ} {Z : P → Subgroup G}
    {ns : S → ℕ} {gs : ∀ j, Fin (ns j) → G} {n : ℕ} {D : Chart n}

/-- Specialize simultaneous Hecke relations without assuming a common denominator,
meromorphic continuation, or uniqueness of solutions. -/
theorem fiberFamilyOpen [Finite P] (one : V3Place J d Z ns gs) (ho : IsOpen (J : Set G))
    (hc : IsCompact (J : Set G)) {H : G → ℝ} (red : V3Reduction d Z H)
    {s : D.Ω → G → ℂ}
    (left : ∀ x, ∀ u ∈ Γ, u ∈ Q → ∀ g, s x (u*g) = s x g)
    (right : ∀ x, ∀ j ∈ J, ∀ g, s x (g*j) = s x g)
    (conv : ∀ x g, Summable (fun y : Cosets Γ Q => s x (y.out.val⁻¹*g)))
    (seed : ∃ U : Set (Fin n → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ D.Ω ∧
      ∀ x : D.Ω, x.val ∈ U → ∃ g, series Γ Q (s x) g ≠ 0)
    (test : ∀ j, ∃ q : TorusRing n, ∀ x g, ∑ i, s x (g*gs j i) = D.ev x q * s x g) :
    ∃ f : G → ℂ, f ≠ 0 ∧ f ∈ locallyConstantQuotient Γ ∧ (∀ j ∈ J, ∀ g, f (g*j) = f g) ∧
      ∀ (k : ℕ) (b : Fin k → G) (r : TorusRing n),
        (∀ x g, ∑ i, s x (g*b i) = D.ev x r * s x g) →
        ∀ g, ∑ i, f (g*b i) = atOne n r * f g := by
  classical
  let E := fun x => series Γ Q (s x)
  let F := fun g => Values.mk (D := D) (fun x => E x g)
  have mem (x) : E x ∈ locallyConstantQuotient Γ := series_loc ho (left x) (right x)
  have fix (x) : ∀ j ∈ J, ∀ g, E x (g*j) = E x g := series_right Q (s x) (right x)
  choose q hq using test
  have fin := familyFinite one ho hc red E mem fix q
    (fun x j => series_hecke Q (s x) Γ (conv x) (gs j) _ (hq j x))
  have faithful (r : TorusRing n) (hr : ∀ g, r • F g = 0) : r = 0 := by
    obtain ⟨U,hop,hne,sub,hseed⟩ := seed
    let liftU : U → D.Ω := fun u => ⟨u.val, sub u.property⟩
    let E₀ : Chart n := {
      Ω := U
      op := hop
      ne := hne
      nz := fun u => D.nz (liftU u)
      ev := fun u => D.ev (liftU u)
      monomial := fun u => D.monomial (liftU u) }
    apply E₀.separates
    intro u
    change D.ev (liftU u) r = D.ev (liftU u) 0
    rw [map_zero]
    obtain ⟨g, hg⟩ := hseed (liftU u) u.property
    have hprod : D.ev (liftU u) r * E (liftU u) g = 0 :=
      congrFun (congrArg Values.val (hr g)) (liftU u)
    exact (mul_eq_zero.mp hprod).resolve_right hg
  obtain ⟨f,nf,eq,he,_⟩ := BridgeV3NonzeroFiberAllHeckeRelations (TorusRing n) (Values D)
    G F (atOne n) fin faithful
  have hfix (j) (hj : j ∈ J) (g) : f (g*j) = f g :=
    eq _ _ (Values.inj (funext fun x => fix x j hj g))
  refine ⟨f,nf,⟨fun γ h g => eq _ _ (Values.inj (funext fun x => (mem x).1 γ h g)),?_⟩,hfix,?_⟩
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro a
    refine ⟨(fun y => a⁻¹*y) ⁻¹' (J : Set G),ho.preimage (continuous_const.mul continuous_id),
      show a⁻¹*a ∈ J by simp,fun y hy => ?_⟩
    simpa using hfix (a⁻¹*y) hy a
  intro k b r hb g
  apply he k (fun i => g*b i) g r
  apply Values.inj
  funext x
  rw [Values.sum, Values.sm]
  exact series_hecke Q (s x) Γ (conv x) b _ (hb x) g
#print axioms fiberFamilyOpen
end LiuEisenstein
