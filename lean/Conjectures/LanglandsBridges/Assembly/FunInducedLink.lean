import Conjectures.LanglandsBridges.V4FunInducedConstituentLocalization
import Conjectures.LanglandsBridges.V4FunSphericalQuotientConstantTerm

namespace LiuFunLink
open Conjectures.LanglandsBridges
set_option maxHeartbeats 1200000

/-- Liu v4 Proposition 2.4, Step 2. Keep the prescribed local quotient
while passing from a global induced subquotient to its Hecke eigenvalues.
The local tensor factorization and the normalized action remain inputs. -/
theorem inducedSpherical :
  (by
  classical
  exact
    ∀ (G E V W X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup X] [Module ℂ X]
      (P : Subgroup G) (Q : Subgroup E)
      (σP : Representation ℂ P V) (τ : Representation ℂ Q W)
      (π : Representation ℂ G X) (x : X)
      (Y : Submodule ℂ (G × E → TensorProduct ℂ V W)) (p : Y →ₗ[ℂ] X),
    ∀ (M : Type) [Group M] (K : Subgroup G) (D : Subgroup M)
      [Countable (M ⧸ D)] (q : P →* M) (s : M →* P) (d : M →* ℂˣ)
      (σ : Representation ℂ M V),
    let trY := fun (a : G) (f : G × E → TensorProduct ℂ V W) (b : G × E) =>
      f (b.1 * a, b.2)
    let J := K.comap P.subtype
    let tr := fun (g : G) (u : G → V) (a : G) => u (a*g)
    let right := fun u : G → V => ∀ k ∈ K, tr k u = u
    let fixM := fun v : V => ∀ a ∈ D, σ a v = v
    let fixG := fun y : X => ∀ a ∈ K, π a y = y
    let good := fun {A : Type} [Group A] (H : Subgroup A) (f : A → ℂ) =>
      (∀ a, ∀ b ∈ H, f (b*a) = f a ∧ f (a*b) = f a) ∧
      (Function.support (fun i : A ⧸ H => f (Quotient.out i))).Finite
    let actM := fun (h : M → ℂ) (v : V) =>
      ∑ᶠ i : M ⧸ D, h (Quotient.out i) • σ (Quotient.out i) v
    let actG := fun (f : G → ℂ) (y : X) =>
      ∑ᶠ i : G ⧸ K, f (Quotient.out i) • π (Quotient.out i) y
    let ct := fun (f : G → ℂ) (m : M) =>
      (d m : ℂ) * ∑ᶠ i : ↥(q.ker) ⧸ (J.comap q.ker.subtype),
        f (s m * (Quotient.out i).val).val
    (∀ g : G, ∃ b : P, ∃ k : K, g = b.val * k.val) →
    (∀ m, q (s m) = m) → (∀ b ∈ J, q b ∈ D) →
    (∀ m ∈ D, s m ∈ J ∧ d m = 1) →
    (∀ m : M, (Set.range (fun a : D => (QuotientGroup.mk (a.val*m) : M ⧸ D))).Finite) →
    (∀ v : V, v ≠ 0 → Submodule.span ℂ (Set.range fun m => σ m v) = ⊤) →
    (∀ h l, good D h → good D l → ∀ v, fixM v → actM h (actM l v) = actM l (actM h v)) →
    IsCompact (K : Set G) → (∀ b : P, ∀ v, σP b v = (d (q b) : ℂ) • σ (q b) v) →
    (∃ C : Set E, IsCompact C ∧ ∀ d : E, ∃ b : Q, ∃ c ∈ C, d = b.val * c) →
    (∀ (f : Y) (b : P) (c : Q) g d,
      f.val (b.val * g,c.val * d) = TensorProduct.map (σP b) (τ c) (f.val (g,d))) →
    (∀ f : Y, ∃ (K : Subgroup G) (L : Subgroup E), IsOpen (K : Set G) ∧
      IsOpen (L : Set E) ∧ ∀ g d (k : K) (l : L), f.val (g*k.val,d*l.val) = f.val (g,d)) →
    (∀ (a : G) (f : Y), ∃ h : Y, h.val = trY a f.val ∧ p h = π a (p f)) →
    Function.Surjective p → x ≠ 0 →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range fun a => π a y) = ⊤) →
    fixG x →
    ∃ (v : V) (χ : (M → ℂ) → ℂ), v ≠ 0 ∧ fixM v ∧
      (∀ y, fixG y → ∃ c : ℂ, y = c • x) ∧
      (∀ h, good D h → ∀ v, fixM v → actM h v = χ h • v) ∧
      ∀ f, good K f → good D (ct f) ∧ ∀ y, fixG y → actG f y = χ (ct f) • y) := by
  classical
  intro G E V W X _ _ _ _ _ _ _ _ _ _ _ _ P Q σP τ π x Y p M _ K D _ q s d σ
  intro trY J tr right fixM fixG good actM actG ct pk qs proj sec fin irr comm compact norm
  intro cover ind smooth equiv onto nz simple fixed
  obtain ⟨f,hf⟩ := onto x
  obtain ⟨_,_,_,_,_,_,_,B,b,sur,law,sm,eqv,_⟩ :=
    V4FunInducedConstituentLocalization G E V W X P Q σP τ π x Y p
      ⟨K,compact,by intro g; obtain ⟨b,k,h⟩ := pk g; exact ⟨b,k.val,k.property,h⟩⟩ cover ind smooth equiv onto nz simple f hf
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have orbit (u : B) : (Set.range fun k : K => tr k.val u.val).Finite := by
    obtain ⟨H,ho,hu⟩ := sm u
    apply IsLocallyConstant.range_finite
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro k
    have hc : Continuous (fun l : K => k.val⁻¹ * l.val) := continuous_const.mul continuous_subtype_val
    filter_upwards [(ho.preimage hc).mem_nhds (show k.val⁻¹ * k.val ∈ H by simp)] with l hl
    funext g
    have h := congrFun (hu ⟨_,hl⟩) (g*k.val)
    change u.val (g*k.val * (k.val⁻¹*l.val)) = u.val (g*k.val) at h
    simpa [tr,mul_assoc] using h
  obtain ⟨u,χ,_,_,ne,fixedM,_,_,line,eig,res⟩ :=
    V4FunSphericalQuotientConstantTerm G M V X P K D q s d σ π B b x pk qs proj sec fin irr comm
      (fun u a g => (law u a g).trans (norm a _)) orbit eqv sur nz fixed
  exact ⟨u.val 1,χ,ne,fixedM,line,eig,fun f h => ⟨(res f h).1,(res f h).2.2⟩⟩

#print axioms inducedSpherical
end LiuFunLink
