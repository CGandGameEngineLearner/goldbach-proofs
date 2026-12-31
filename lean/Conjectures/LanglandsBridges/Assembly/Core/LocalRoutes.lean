import Conjectures.LanglandsBridges.Assembly.Core.CuspidalLocal
import Conjectures.LanglandsBridges.Assembly.CoherentFrobenius
open LiuEisenstein LiuMass LiuPairCount

open LiuSynthesis LiuAssembly Conjectures.LanglandsBridges
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

set_option maxHeartbeats 4800000
set_option Elab.async false


/-- Parameter input for the reciprocity branch. A cofinite initial set
of trivial inertia suffices. Both tests are on the whole good locus,
and the Weil quotient is reconstructed on that larger locus. -/
theorem parameter_local
    (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {B : Type} [Group B] [TopologicalSpace B] [T2Space B]
    (R D : Set (Point F k)) (hR : (Rᶜ).Finite) (hD : (Dᶜ).Finite)
    (ρ : W k F →* B) (hc : Continuous ρ) (tt : B → B)
    (hi : ∀ v ∈ D, inertiaAt k F v ≤ ρ.ker) :
    let U := goodFor k F R ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    R ∩ D ⊆ U ∧
    (∃! τ : WeilOver k F (basePlace F k '' U) →* B, Continuous τ ∧
      τ.comp (project k F (basePlace F k '' U)) = ρ) ∧
    Matches k F U ρ tt t ∧ OrdinaryLocal k F U ρ tt t ∧ CuspidalLocal k F U ρ tt t := by
  intro U t
  have desc := fun T => unramified_iff k F full (charts k F O₁) (basePlace F k) T
    (restricts F k) B ρ hc
  obtain ⟨τ,⟨_,e⟩,_⟩ := (desc D).mp hi
  have h := matches_quotient k F full R D hR hD τ tt
  dsimp only at h
  rw [e] at h
  exact ⟨h.1,(desc U).mp (fun _ hv => hv.2),h.2,h.2.ordinaryLocal k F,h.2.cuspidalLocal k F⟩

/-- Produce one arithmetic transfer first. The test space and periods may then
be constructed for that parameter on its entire unramified locus. -/
theorem transfer_local : (by
  classical
  exact
    ∀ (A B C D : Type)
      (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
      [Group A] [TopologicalSpace A] [T2Space A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group D]
      (S Uπ : Set (Point F k))
      (r : (W k F) →* A) (a : (W k F) →* C) (ι : C ≃* B)
      (p : A →* D) (q : B →* D) (f : A → B)
      (L : Subgroup (A × B)) (T : Subgroup B)
      (Ua : Set A) (Ub : Set B)
      (E : ℕ → Subgroup A) (H : ℕ → Subgroup B)
      (ss : A → A) (tt : B → B)
      (s : (Point F k) → A),
      let d := localDegree k F O₁
      let ν := fun i => (charts k F O₁ i).valuation
      let I := inertia k F ν
      let b := ι.toMonoidHom.comp a
      let pair := fun w => (r w, b w)
      let eval := fun x : A × B => f x.1 * x.2
      let U := {v | v ∈ S ∧ I v ≤ a.ker}
      let red := fun {G : Type} [Group G] (H : Subgroup G) (V : Set G) =>
        ∀ N : Subgroup G, N ≤ H → (N : Set G) ⊆ V →
          (∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) → N = ⊥
      (Sᶜ).Finite → S ⊆ Uπ →
      (∃ O : Set C, IsOpen O ∧ 1 ∈ O ∧
        ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥) →
      Continuous a → Continuous r → Continuous f →
      (∀ v ∈ Uπ, I v ≤ r.ker) →
      (∀ w, p (r w) = q (b w)) →
      (∀ x, q (f x) = 1) →
      Monotone H → (∀ y, ∃ n, y ∈ H n) →
      (∃ n, ∀ w, r w ∈ E n) → (∀ n, ∃ m, ∀ x ∈ E n, f x ∈ H m) →
      (∀ w, pair w ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L, f (x.1*y.1) * x.2 = f x.1 * x.2 * f y.1) →
      red (L.map (MonoidHom.fst A B)) Ua →
      b (Classical.choose (weil_degree k F full).2) ∈ T →
      (∀ x ∈ Ub, ∀ n : ℕ, 0 < n → x^n ∈ T → x = 1) →
      (∀ Z : Finset B, (∀ w, ∃ y ∈ Z, y⁻¹ * b w ∈ T) →
        ∀ x ∈ L, ∃ y ∈ Z, y⁻¹ * x.2 ∈ T) →
      (∀ w, tt (b w) = b w) →
      (∀ h : ↥L →* B, (∀ x, h x = eval x.val) →
        ∀ x : ↥L, tt (h x) = eval (ss x.val.1,tt x.val.2)) →
      (∀ v ∈ Uπ, ∀ z : ArithmeticLift k F (ν v) (d v), ss (r z.geometric) = s v) →
      ∃ ρ : W k F →* B, Continuous ρ ∧
        (∀ w, ρ w = f (r w) * b w) ∧
        (∃ n, ∀ w, ρ w ∈ H n ∧ q (ρ w) = q (b w)) ∧
        Matches k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric) ∧
        CuspidalLocal k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric) ∧
        OrdinaryLocal k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric)) := by
  classical
  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt s d ν I b pair ev U red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss


  obtain ⟨ρ,hρ,eρ,hbnd,hmatch⟩ :=
    transfer_matches k F A B C D full S Uπ r a ι p q f L T Ua Ub E H ss tt s
      hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  exact ⟨ρ,hρ,eρ,hbnd,hmatch,hmatch.cuspidalLocal k F,hmatch.ordinaryLocal k F⟩

end DanusWeil.Places
#print axioms DanusWeil.Places.parameter_local
#print axioms DanusWeil.Places.transfer_local
