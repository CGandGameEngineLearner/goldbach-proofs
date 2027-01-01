import Conjectures.LanglandsBridges.Assembly.TransferMatches
import Conjectures.LanglandsBridges.Assembly.Core.Transfer

open LiuSynthesis LiuAssembly Conjectures.LanglandsBridges
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

variable {B : Type} [Group B] {U R : Set (Point F k)} {ρ : W k F →* B}
  {tt : B → B} {target : Point F k → B}
  (hm : Matches k F U ρ tt target) (hR : U ⊆ R)

include hm hR in
lemma Matches.subset_goodFor : U ⊆ (goodFor k F R ρ) :=
  fun i hi => ⟨hR hi, hm.unramified i hi⟩

include hm hR in
lemma Matches.cofinite_goodFor : ((goodFor k F R ρ)ᶜ).Finite :=
  hm.cofinite.subset (Set.compl_subset_compl.mpr (hm.subset_goodFor k F hR))

variable (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
  {A : Type} [AddCommGroup A] [Module ℂ A]
  (ρA : Representation ℂ (Adeles G K) A)
  (J X : Point F k → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (χ : ∀ v, B → X v →* ℂˣ)
  (z : ∀ v : goodFor k F R ρ, LiftAt k F v.val)


omit [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
include hm hR in
/-- Use the very same simple subquotient and vector at all the places of
the original problem, without a second choice of level or eigenspace. -/
theorem Matches.restrict_realization (h : (Realizes G K (goodFor k F R ρ) ρA (fun v => J v.val) (fun v => X v.val)
    (fun v => a v.val) (fun v => ev v.val) (fun v => χ v.val (tt (ρ (z v).geometric))))) :
    Realizes G K U ρA (fun v => J v.val) (fun v => X v.val)
      (fun v => a v.val) (fun v => ev v.val) (fun v => χ v.val (target v.val)) := by
  obtain ⟨P,iP,mP,π,hπ,hi,⟨x,hx,hfix⟩,hs⟩ := h
  have huv := hm.subset_goodFor k F hR
  refine ⟨P,iP,mP,π,hπ,hi,⟨x,hx,?_⟩,?_⟩
  · intro g hg
    apply hfix
    constructor
    · intro i _
      by_cases hu : i ∈ U
      · exact hg.1 i hu
      · rw [hg.2 i hu]
        exact (K i).one_mem
    · exact fun i hv => hg.2 i fun hu => hv (huv hu)
  · intro v
    let w : (goodFor k F R ρ) := ⟨v.val,huv v.property⟩
    change Spherical _ _ _ _ (χ v.val (target v.val))
    rw [← hm.value v.val v.property (z w)]
    exact hs w

variable (n : ∀ v : goodFor k F R ρ, J v.val → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
  (hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))

include hm hR hb in
/-- A fixed-level family of finite tests on the full unramified locus of
the transferred parameter suffices for the specified original set U. -/
theorem Matches.of_finite [∀ i, T2Space (G i)] (hK : ∀ i, IsCompact (K i : Set (G i)))
    (cover : ∀ (v : (goodFor k F R ρ)) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v.val j) (K v.val) (K v.val))
    (h : SolvableAtOneLevel G K (goodFor k F R ρ) ρA (fun v => J v.val) (fun v => X v.val)
      (fun v => ev v.val) (fun v => χ v.val (tt (ρ (z v).geometric))) n b) :
    Realizes G K U ρA (fun v => J v.val) (fun v => X v.val)
      (fun v => a v.val) (fun v => ev v.val) (fun v => χ v.val (target v.val)) := by
  apply hm.restrict_realization k F hR G K ρA J X a ev χ z
  exact realize G K (goodFor k F R ρ) ρA _ _ _ _ _ n b hK (hm.cofinite_goodFor k F hR) cover hb h


omit [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
include hm hR hb in
/-- Identify every possible local spherical character with the prescribed
Weyl orbit once the orbit sums are spanned by the Satake transforms. -/
theorem Matches.satake_orbits
    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (σ : ∀ i, Ω i →* MulAut (X i))
    (hspan : ∀ (v : U) (m : X v.val), ∃ D : Finset (J v.val), ∃ c : J v.val → ℂ,
      ∀ t : X v.val →* ℂˣ,
        ∑ w : Ω v.val, (t (σ v.val w m) : ℂ) = ∑ j ∈ D, c j * ev v.val j t)
    (h : (Realizes G K (goodFor k F R ρ) ρA (fun v => J v.val) (fun v => X v.val)
    (fun v => a v.val) (fun v => ev v.val) (fun v => χ v.val (tt (ρ (z v).geometric))))) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs ρA π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v.val) (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (σ v.val) t = orbit (σ v.val) (χ v.val (target v.val)) := by
  obtain ⟨P,iP,mP,π,hπ,hi,⟨x,hx,hfix⟩,hs⟩ := h
  refine ⟨P,iP,mP,π,hπ,hi,x,hx,hfix,?_⟩
  intro v
  let w : (goodFor k F R ρ) := ⟨v.val,hm.subset_goodFor k F hR v.property⟩
  have fixed : ∀ k' ∈ K v.val, π (RestrictedProduct.mulSingle K v.val k') x = x :=
    fun k' hk => hfix _ (fixedSingle G K (goodFor k F R ρ) w k' hk)
  let t₀ := χ v.val (target v.val)
  have hs₀ : Spherical (K v.val) (a v.val) (ev v.val)
      (fun g => π (RestrictedProduct.mulSingle K v.val g)) t₀ := by
    dsimp only [t₀]
    rw [← hm.value v.val v.property (z w)]
    exact hs w
  refine ⟨hs₀,?_⟩
  intro t ht
  have eq (j : J v.val) : ev v.val j t = ev v.val j t₀ := by
    apply smul_left_injective ℂ hx
    exact (ht x fixed j (n w j) (b w j) (hb w j)).symm.trans
      (hs₀ x fixed j (n w j) (b w j) (hb w j))
  refine orbit_eq (σ v.val) ((SatakeOrbitCharacterSeparation _ _ (σ v.val) t t₀).mp ?_)
  intro m
  obtain ⟨D,c,hD⟩ := hspan v m
  rw [hD t, hD t₀]
  exact Finset.sum_congr rfl fun j _ => by rw [eq j]

#print axioms Matches.satake_orbits
#print axioms Matches.restrict_realization
#print axioms Matches.of_finite
end DanusWeil.Places
