import Conjectures.LanglandsBridges.Assembly.ChamberInputs
import Conjectures.LanglandsBridges.Assembly.OpenSection
import Conjectures.LanglandsBridges.Assembly.HeightCharacter
import Conjectures.LanglandsBridges.Assembly.LeviChart
namespace V1Assembly.TraceRoute
set_option maxHeartbeats 6500000
set_option maxRecDepth 6500
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group H] [TopologicalSpace H] {Δ J : Subgroup H} {f y : H → ℂ}

def Chamber {V : Type} [AddCommGroup V] [Module ℂ V] (P Γ : Subgroup G)
    (τ : Representation ℂ (↥P) V) (ℓ : V →ₗ[ℂ] ℂ) {N : ℕ}
    (h : ↥P →* Multiplicative (Fin N → ℤ)) : Prop :=
  ∀ (C L : Subgroup G) (O : Type) [CommRing O] [IsDomain O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt : O →ₐ[ℂ] ℂ),
    IsCompact (C : Set G) → (∀ g : G, ∃ p : ↥P, ∃ c : ↥C, g = p.val*c.val) →
      ∀ (K S : Type) [Field K] (F : S → Type) [∀ s, Field (F s)]
        (ι : ∀ s, K →+* F s) (ν : ∀ s, F s → ℤ) (div : K → S →₀ ℤ),
      (∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y)) →
      (∀ x s, div x s = ν s (ι s x)) → (∀ x, (div x).sum (fun _ z => z) = 0) →
      ∀ (r d : ℕ) (o : Fin d)
        (ρ : Fin r → ↥Γ →* Matrix (Fin d) (Fin d) K)
        (R : ∀ s, Fin r → G →* Matrix (Fin d) (Fin d) (F s)),
      (∀ s j γ a b, R s j γ.val a b = ι s (ρ j γ a b)) →
      (∀ γ : ↥Γ, Iff (γ.val ∈ P) (∀ j i, i ≠ o → ρ j γ o i = 0)) →
      (∀ g : G, ∃ A : S →₀ ℕ, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j g a b)) →
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧
        ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) →
      ∀ (W : Matrix (Fin r) (Fin N) ℝ) (D₀ : Matrix (Fin N) (Fin r) ℝ),
      D₀ * W = 1 →
      (∀ (p : ↥P) (j : Fin r), (∀ s i, i ≠ o → R s j p.val o i = 0) ∧
        (∀ s, R s j p.val o o ≠ 0) ∧
        ∃ l : S →₀ ℤ, (∀ s, l s = ν s (R s j p.val o o)) ∧
          (l.sum (fun _ z => z) : ℝ) = ∑ i, W j i * (Multiplicative.toAdd (h p) i : ℝ)) →
      ∀ (D : Type) (δ : D → ↥Γ), (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) →

      ∀ (k : Type) [Field k] [Fintype k] (v₀ : S) (deg : ℕ) (ι₀ : K →+* HahnSeries ℤ k),
      0 < deg → div 0 = 0 →
      (∀ x, div x v₀ = (deg : ℤ) * (ι₀ x).order) →
      (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
      IsOpen (L : Set G) → L ≤ C →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      ∃ Ω : Set (Fin N → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧ (∀ x : Ω, ∀ j, x.val j ≠ 0) ∧
        ∃ ev : Ω → O →ₐ[ℂ] ℂ,
        (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) ∧
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a))))

theorem inductionChamber (D : Constituent Δ J f y) (real : Realized J y)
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
  obtain ⟨ℓ,pl⟩ := parabolicLift D ρ act sm irr (Γ.comap P.subtype) q s c cq oq cs sec
    (fun g hg => ⟨(rat g hg).1,one g (rat g hg).2⟩) split (degreeChar_lc h η lc)
    (fun K hc g hg => one g (compactDegree h lc K hc g hg))
  let τ := inflate ρ q c
  refine ⟨τ,ℓ,v,hv,nv,pl,?_,?_,?_⟩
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
#print axioms inductionChamber
end V1Assembly.TraceRoute
