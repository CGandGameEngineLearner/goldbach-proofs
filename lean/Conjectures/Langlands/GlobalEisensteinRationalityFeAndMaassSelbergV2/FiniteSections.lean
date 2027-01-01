import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Scattering

namespace GlobalSeries
open AdelicHN Matrix IsDedekindDomain
open scoped Matrix
noncomputable section
variable {R S F A : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [CommRing A] {m : ℕ}

/- At any finite index, the two blocks of every section have a common finite
set of representatives modulo the rational and central actions. -/
set_option maxHeartbeats 1000000 in
theorem finite_sections [Infinite F] [Finite (HeightOneSpectrum S)] [NeZero m]
    (hpart : partProperty R S F) {u : (Adele R S F)ˣ} (hu : uniformScale u)
    {D : H m (Adele R S F) → Space F m → ℤ} (hf : frameProperty m u D)
    {K : Subgroup (Big m (Adele R S F))}
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex)
    (iwa : ∀ g : Big m (Adele R S F),
      ∃ (x : Levi m (Adele R S F)) (r : radical (Adele R S F) (m+m) m)
        (k : compactGroup (integers R S F) (m+m)), g = x.val * r.val * k.val)
    (C : Submodule ℂ (Big m (Adele R S F) → ℂ))
    (hc : ∀ f ∈ C, SectionData (AdelicHN.diag R S) K f) : FiniteDimensional ℂ C := by
  classical
  let O := integers R S F
  obtain ⟨U,hU⟩ := shapes hpart hu hf hK false
  obtain ⟨V,hV⟩ := shapes hpart hu hf hK true
  obtain ⟨T,cover⟩ := finite_right_reps K _ hK
  let J := (↥U × ↥V) × ↥T
  let ev : C →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun f z => f.val (pair z.1.1.val z.1.2.val * z.2.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective ev
  apply (injective_iff_map_eq_zero ev).mpr
  intro f he
  have hs := hc f.val f.property
  apply Subtype.ext
  funext g
  change f.val g = 0
  obtain ⟨x,r,k,rfl⟩ := iwa g
  obtain ⟨a,b,hx⟩ := levi_split (m := m) x.property
  rw [hx,remove_radical hs a b r.property]
  by_contra hn
  obtain ⟨α,hα,i,y,hy,v,hv,ea⟩ := hU _ hs a b _ k.property hn
  obtain ⟨β,hβ,j,d,hd,w,hw,eb⟩ := hV _ hs b a _ k.property hn
  obtain ⟨z,hz,t,ht,e⟩ := cover _ (Subgroup.mul_mem _ (compact_pair O hv hw) k.property)
  have hz' : f.val (pair y d * z) = 0 := congrFun he ((⟨y,hy⟩,⟨d,hd⟩),⟨z,hz⟩)
  apply hn
  apply norm_eq_zero.mp
  rw [ea,eb,← pair_mul,← pair_mul,← pair_mul,mul_assoc _ (pair v w),e,
      ← mul_assoc, hs.right t ht, mul_assoc, mul_assoc,
      hs.left (pair α β) ⟨pair_mem α β,pair_rat hα hβ⟩,hs.center,hz',norm_zero]

def sectionSpace (φ : F →+* A) (K : Subgroup (Big m A)) (Z : Aˣ → Aˣ → Big m A)
    (χ ψ : Aˣ →* ℂˣ) : Submodule ℂ (Big m A → ℂ) := {
  carrier := {f | (∀ a ∈ Levi m A ⊓ rationals φ (m+m), ∀ g, f (a*g) = f g) ∧
    (∀ u ∈ radical A (m+m) m, ∀ g, f (u*g) = f g) ∧
    (∀ k ∈ K, ∀ g, f (g*k) = f g) ∧
    (∀ a b : Aˣ, ∀ g, f (Z a b * g) = (χ a : ℂ) * (ψ b : ℂ) * f g) ∧
    (∀ r s, 1 ≤ r → r < m → cuspidal (rationals φ (m+m)) K (smallRad A m r s) f)}, add_mem' := by
    intro f g hf hg
    refine ⟨fun x hx a => congrArg₂ (· + ·) (hf.1 x hx a) (hg.1 x hx a),
      fun x hx a => congrArg₂ (· + ·) (hf.2.1 x hx a) (hg.2.1 x hx a),
      fun x hx a => congrArg₂ (· + ·) (hf.2.2.1 x hx a) (hg.2.2.1 x hx a),?_,?_⟩
    · intro a b x
      simp only [Pi.add_apply,hf.2.2.2.1,hg.2.2.2.1,mul_add]
    · intro r s hr hs x H T hT
      simp only [Pi.add_apply,Finset.sum_add_distrib]
      rw [hf.2.2.2.2 r s hr hs x T hT,hg.2.2.2.2 r s hr hs x T hT,add_zero]
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => (mul_zero _).symm,?_⟩
    intro r s _ _ g H T _
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  smul_mem' := by
    intro c f hf
    refine ⟨fun x hx a => congrArg (c * ·) (hf.1 x hx a),
      fun x hx a => congrArg (c * ·) (hf.2.1 x hx a),
      fun x hx a => congrArg (c * ·) (hf.2.2.1 x hx a),?_,?_⟩
    · intro a b x
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [hf.2.2.2.1,mul_left_comm]
    · intro r s hr hs x H T hT
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      rw [hf.2.2.2.2 r s hr hs x T hT,mul_zero] }

lemma section_props {φ : F →+* A} {K : Subgroup (Big m A)} {Z : Aˣ → Aˣ → Big m A}
    (hz : ∀ a b, pair (central m a) (central m b) = Z a b)
    {χ ψ : Aˣ →* ℂˣ} (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hψ : ∀ a, ‖(ψ a : ℂ)‖ = 1)
    (f : Big m A → ℂ) (hf : f ∈ sectionSpace φ K Z χ ψ) : SectionData φ K f := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1,?_,hf.2.2.2.2⟩
  intro a b x
  rw [hz,hf.2.2.2.1,norm_mul,norm_mul,hχ,hψ,one_mul,one_mul]

end
end GlobalSeries
