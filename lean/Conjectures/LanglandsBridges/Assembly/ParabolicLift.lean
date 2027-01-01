import Conjectures.LanglandsBridges.Assembly.LeviRepresentation
namespace V1Assembly.TraceRoute
variable {H P : Type} [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P]
    {Δ J : Subgroup H} {f y : H → ℂ}
set_option maxHeartbeats 3500000

noncomputable def inflate (ρ : Representation ℂ H (orbit y)) (q : P →* H)
    (c : P →* ℂˣ) : Representation ℂ P (orbit y) where
  toFun g := (c g : ℂ) • ρ (q g)
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [map_mul, Units.val_mul,mul_apply_eq_comp,LinearMap.smul_apply,
      map_smul,mul_smul]
    rw [smul_comm]

def ParabolicLift (Δ : Subgroup H) (Γ : Subgroup P) (q : P →* H)
    (c : P →* ℂˣ) (τ : Representation ℂ P (orbit y)) (ℓ : orbit y →ₗ[ℂ] ℂ) : Prop :=
  ℓ ≠ 0 ∧ (∀ g ∈ Γ, ∀ w, ℓ (τ g w) = ℓ w) ∧
  (∀ w, IsLocallyConstant (fun g => τ g w)) ∧
  (∀ w, w ≠ 0 → Submodule.span ℂ (Set.range (fun g => τ g w)) = ⊤) ∧
  (∀ K : Subgroup P, IsOpen (K : Set P) → IsCompact (K : Set P) →
    ∃ B : Submodule ℂ (orbit y), FiniteDimensional ℂ B ∧
      ∀ x, x ∈ B ↔ ∀ g ∈ K, τ g x = x) ∧
  let Z := (Δ ⊓ Subgroup.center H).comap q
  (∀ z ∈ Z, ∀ w, τ z w = (c z : ℂ) • w) ∧
  ∀ w, ∃ C : Set P, IsCompact C ∧ ∀ g, ℓ (τ g w) ≠ 0 →
    ∃ a ∈ Γ, ∃ z ∈ Z, ∃ t ∈ C, g = a*z*t

theorem parabolicLift (D : Constituent Δ J f y)
    (ρ : Representation ℂ H (orbit y))
    (act : ∀ g w x, (ρ g w).val x = w.val (x*g))
    (sm : ∀ w, IsLocallyConstant (fun g => ρ g w))
    (irr : ∀ w, w ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g w)) = ⊤)
    (Γ : Subgroup P) (q : P →* H) (s : H → P) (c : P →* ℂˣ)
    (cq : Continuous q) (oq : IsOpenMap q) (cs : Continuous s) (sec : ∀ a, q (s a) = a)
    (rat : ∀ g ∈ Γ, q g ∈ Δ ∧ c g = 1)
    (split : ∀ d ∈ Δ, ∃ a ∈ Γ, (q a)⁻¹*d ∈ Δ ⊓ Subgroup.center H)
    (lc : IsLocallyConstant c)
    (unit : ∀ K : Subgroup P, IsCompact (K : Set P) → ∀ g ∈ K, c g = 1) :
    ∃ ℓ : orbit y →ₗ[ℂ] ℂ, ParabolicLift Δ Γ q c (inflate ρ q c) ℓ := by
  classical
  let ℓ : orbit y →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp (orbit y).subtype
  have law (w : orbit y) := (D.2.2.2.2.2.2.1 _ w.property).2
  have ev (g : P) (w : orbit y) : ℓ (inflate ρ q c g w) = (c g : ℂ) * w.val (q g) := by
    change (c g : ℂ) * (ρ (q g) w).val 1 = _
    rw [act,one_mul]
  refine ⟨ℓ,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    apply D.1
    have hy : y ∈ orbit y := Submodule.subset_span ⟨1,by simp⟩
    funext a
    have e := DFunLike.congr_fun h (ρ a ⟨y,hy⟩)
    change (ρ a ⟨y,hy⟩).val 1 = 0 at e
    rwa [act,one_mul] at e
  · intro g hg w
    rw [ev,(rat g hg).2,Units.val_one,one_mul]
    simpa [ℓ] using (law w).1 _ (rat g hg).1 1
  · intro w
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [lc.eventually_eq g, ((sm w).comp_continuous cq).eventually_eq g] with h a b
    change ρ (q h) w = ρ (q g) w at b
    change (c h : ℂ) • ρ (q h) w = (c g : ℂ) • ρ (q g) w
    rw [a,b]
  · intro w hw
    rw [← top_le_iff,← irr w hw]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have mem : inflate ρ q c (s a) w ∈ Submodule.span ℂ (Set.range (fun g => inflate ρ q c g w)) :=
      Submodule.subset_span ⟨s a,rfl⟩
    change (c (s a) : ℂ) • ρ (q (s a)) w ∈ _ at mem
    rw [sec] at mem
    exact (Submodule.smul_mem_iff _ (c (s a)).ne_zero).mp mem
  · intro K ko kc
    let B := (Invariants (orbit y) (K.map q)).comap (orbit y).subtype
    let : FiniteDimensional ℂ (Invariants (orbit y) (K.map q)) :=
      D.2.2.2.2.2.1 _ (oq _ ko)
    have fd : FiniteDimensional ℂ B := by
      let i : B →ₗ[ℂ] Invariants (orbit y) (K.map q) :=
        ((orbit y).subtype.comp B.subtype).codRestrict _ (fun x => x.property)
      exact FiniteDimensional.of_injective i (fun _ _ h => Subtype.ext (Subtype.ext
        (congrArg (fun t : Invariants (orbit y) (K.map q) => t.val) h)))
    refine ⟨B,fd,fun x => ?_⟩
    have red (g) (hg : g ∈ K) : inflate ρ q c g x = ρ (q g) x := by
      change (c g : ℂ) • ρ (q g) x = _
      rw [unit K kc g hg,Units.val_one,one_smul]
    constructor
    · intro hx g hg
      rw [red g hg]
      exact Subtype.ext (funext (fun a => (act _ _ _).trans (hx.2 _ ⟨g,hg,rfl⟩ a)))
    intro hx
    refine ⟨x.property,?_⟩
    rintro _ ⟨g,hg,rfl⟩ a
    change x.val (a * q g) = x.val a
    rw [← act,← red g hg,hx g hg]
  · intro z hz w
    change q z ∈ Δ ⊓ Subgroup.center H at hz
    have e : ρ (q z) w = w := by
      apply Subtype.ext
      funext a
      rw [act,Subgroup.mem_center_iff.mp hz.2 a,(law w).1 _ hz.1]
    change (c z : ℂ) • ρ (q z) w = _
    rw [e]
  intro w
  obtain ⟨C,hc,sup⟩ := (law w).2
  refine ⟨s '' C,hc.image cs,?_⟩
  intro g hg
  rw [ev] at hg
  obtain ⟨d,t,ht,eq⟩ := sup (q g) (right_ne_zero_of_mul hg)
  obtain ⟨a,ha,he⟩ := split d d.property
  refine ⟨a,ha,a⁻¹*g*(s t)⁻¹,?_,s t,⟨t,ht,rfl⟩,by group⟩
  change q _ ∈ Δ ⊓ Subgroup.center H
  rw [map_mul,map_mul,map_inv,map_inv,sec,eq,mul_assoc, mul_inv_cancel_right]
  exact he
#print axioms parabolicLift
end V1Assembly.TraceRoute
