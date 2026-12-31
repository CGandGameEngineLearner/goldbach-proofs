import Conjectures.LanglandsBridges.Assembly.InductionChamber
namespace V1Assembly.TraceRoute
variable {H P : Type} [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P]
    {Δ J : Subgroup H} {f y : H → ℂ}
set_option maxHeartbeats 3500000

theorem explicitLift (D : Constituent Δ J f y)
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
    ∃ ℓ : orbit y →ₗ[ℂ] ℂ, (∀ w, ℓ w = w.val 1) ∧
      (∀ p w a, (inflate ρ q c p w).val a = (c p : ℂ) * w.val (a * q p)) ∧
      ParabolicLift Δ Γ q c (inflate ρ q c) ℓ := by
  classical
  let ℓ : orbit y →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp (orbit y).subtype
  have law (w : orbit y) := (D.2.2.2.2.2.2.1 _ w.property).2
  have ev (g : P) (w : orbit y) : ℓ (inflate ρ q c g w) = (c g : ℂ) * w.val (q g) := by
    change (c g : ℂ) * (ρ (q g) w).val 1 = _
    rw [act,one_mul]
  refine ⟨ℓ,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p w a
    change (c p : ℂ) * (ρ (q p) w).val a = _
    rw [act]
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
#print axioms explicitLift
end V1Assembly.TraceRoute

namespace V1Assembly.TraceRoute
set_option maxHeartbeats 6500000
set_option maxRecDepth 6500
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group H] [TopologicalSpace H] {Δ J : Subgroup H} {f y : H → ℂ}

theorem explicitInduction (D : Constituent Δ J f y) (real : Realized J y)
    (tests : Submodule ℂ ((H ⧸ J →₀ ℂ) × ℂ))
    (he : ∀ n (r : Fin n → H) b, (testSum J r (fun _ => 1),b) ∈ tests →
      ∀ x, ∑ j, y (x*r j) = b * y x)
    (P Γ : Subgroup G) (q : ↥P →* H) (s : H → ↥P)
    (cq : Continuous q) (oq : IsOpenMap q) (cs : Continuous s) (sec : ∀ a, q (s a) = a)
    (N : ℕ) (h : ↥P →* Multiplicative (Fin N → ℤ)) (η : Fin N → ℂˣ)
    (rat : ∀ g : ↥P, g.val ∈ Γ → q g ∈ Δ ∧ h g = 1)
    (split : ∀ d ∈ Δ, ∃ a : ↥P, a.val ∈ Γ ∧ (q a)⁻¹*d ∈ Δ ⊓ Subgroup.center H)
    (lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j)) :
    ∃ (τ : Representation ℂ (↥P) (orbit y)) (ℓ : orbit y →ₗ[ℂ] ℂ) (v : orbit y),
      v.val = y ∧ v ≠ 0 ∧
      (∀ w, ℓ w = w.val 1) ∧
      (∀ p w a, (τ p w).val a = (degreeChar h η p : ℂ) * w.val (a * q p)) ∧
      ParabolicLift Δ (Γ.comap P.subtype) q (degreeChar h η) τ ℓ ∧
      Chamber P Γ τ ℓ h ∧
      (∀ (L : Subgroup G) (O : Type) [CommRing O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt ev : O →ₐ[ℂ] ℂ),
        (∀ p : ↥P, p.val ∈ L → h p = 1 ∧ q p ∈ J) →
        let mon := fun p : ↥P => e (AddMonoidAlgebra.single (h p).toAdd 1)
        ∃ F : G → orbit y, F 1 = v ∧ F ≠ 0 ∧
          (∀ p : ↥P, ∀ g, F (p.val*g) = (ev (mon p) / pt (mon p)) • τ p (F g)) ∧
          ∀ g, ∀ k ∈ L, F (g*k) = F g) ∧
      ∀ (A Λ W S B : Type) [Group A] [AddCommGroup Λ] [Group W] [Fintype W]
        [Group S] [Group B] (φ : S →* B) (C : SatakeChart A Λ W S B φ)
        (P₀ K : Subgroup A) (j : ↥P₀ → ↥P),
        LocalLift J tests q (degreeChar h η) C P₀ K j →
        C.LeviData P₀ K v (fun x => τ (j x) v) := by
  classical
  obtain ⟨ρ,v,hv,nv,act,sm,irr,fix,lin⟩ := real
  let c := degreeChar h η
  have one (g : ↥P) (hg : h g = 1) : c g = 1 := by
    simp [c,degreeChar,hg]
  obtain ⟨ℓ,ev₁,act₁,pl⟩ := explicitLift D ρ act sm irr (Γ.comap P.subtype) q s c cq oq cs sec
    (fun g hg => ⟨(rat g hg).1,one g (rat g hg).2⟩) split (degreeChar_lc h η lc)
    (fun K hc g hg => one g (compactDegree h lc K hc g hg))
  let τ := inflate ρ q c
  refine ⟨τ,ℓ,v,hv,nv,ev₁,act₁,pl,?_,?_,?_⟩
  · intro C L O _ _ _ e pt hc hi
    obtain ⟨_,inv,st,_,_,scalar,sup⟩ := pl
    let Z := (Δ ⊓ Subgroup.center H).comap q
    refine flagToSummability G (orbit y) P C L Γ τ ℓ N O e pt h hc hi
      (fun g hg => ⟨(rat g hg).2,inv g hg⟩) lc st Z (c.comp Z.subtype)
      (fun j => Real.log ‖(η j : ℂ)‖)
      (fun z => ⟨scalar z.val z.property,degreeChar_norm h η z.val⟩) ?_
    intro w
    obtain ⟨bounds,hc',hs⟩ := sup w
    refine ⟨bounds,hc',?_⟩
    intro g hg
    obtain ⟨a,ha,z,hz,t,ht,eq⟩ := hs g hg
    exact ⟨a,⟨z,hz⟩,t,ha,ht,eq⟩
  · intro L O _ _ e pt ev level
    obtain ⟨F,hF,secF⟩ := flatSection P L τ v h e pt ev (fun p hp => by
      obtain ⟨hp',hq⟩ := level p hp
      refine ⟨hp',?_⟩
      change (c p : ℂ) • ρ (q p) v = v
      rw [one p hp',Units.val_one,one_smul,fix _ hq])
    exact ⟨F,hF,fun hz => nv (hF.symm.trans (congrFun hz 1)),secF⟩
  intro A Λ W S B _ _ _ _ _ _ φ C P₀ K j data
  apply data.apply ρ v fix
  intro n r b hb
  simpa only [one_smul] using (lin n r (fun _ => 1) b).mp (by simpa using he n r b hb)
#print axioms explicitInduction
end V1Assembly.TraceRoute
