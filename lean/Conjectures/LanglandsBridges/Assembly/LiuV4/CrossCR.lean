import Conjectures.LanglandsBridges.Assembly.LiuV4.CrossSatake
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition
namespace LiuGlobalTransfer.Dual
open AC AC.Poly
set_option maxHeartbeats 5500000
-- Dimension-independent versions of AC.crPoly, AC.crLift, AC.common and AC.descend.
theorem twocrPoly {Ω : Type} [Group Ω] {n m : ℕ}
    (r : Ω →* (M ℂ m)ˣ) (a b : Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (hr : cr r) (ha : cr a)
    (hp : ∀ i j, ∃ p : Fin n → MvPolynomial (Bool × Fin m × Fin m) ℂ, ∀ g : Ω,
      (b g).val i j = ∑ z, MvPolynomial.eval
        (fun t => if t.1 then (r g).val t.2.1 t.2.2 else (r g).inv t.2.1 t.2.2)
          (p z) * (a g).val z j) : cr b := by
  let x (g : Ω) (t : Bool × Fin m × Fin m) :=
    if t.1 then (r g).val t.2.1 t.2.2 else (r g).inv t.2.1 t.2.2
  have hx : ∀ i, Realized (fun g => x g i) := by
    rintro ⟨(_|_),i,j⟩
    · exact realized_inv r hr i j
    · exact realized_val r hr i j
  apply cr_of_nice
  intro i j
  obtain ⟨p,he⟩ := hp i j
  have eq : (fun g => (b g).val i j) =
      ∑ z, (fun g => MvPolynomial.eval (x g) (p z) * (a g).val z j) := by
    funext g
    rw [Finset.sum_apply]
    exact he g
  rw [eq]
  exact (nice Ω).sum_mem fun z _ => poly_nice x hx (p z) _ (realized_val a ha z j)

theorem twocrLift {k Ω : Type} [Field k] [Group Ω] {n m : ℕ} (ι : k ≃+* ℂ) (r : Ω →* (M k m)ˣ) (a b : Ω →* (Matrix (Fin n) (Fin n) k)ˣ)
    (hr : cr r) (ha : cr a)
    (hp : ∀ i j, ∃ p : Fin n → MvPolynomial (Bool × Fin m × Fin m) k, ∀ g : Ω,
      (b g).val i j = ∑ z, MvPolynomial.eval
        (fun t => if t.1 then (r g).val t.2.1 t.2.2 else (r g).inv t.2.1 t.2.2)
        (p z) * (a g).val z j)
    (hC : ∀ (R : Ω →* (M ℂ m)ˣ) (A B : Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ), cr R → cr A →
      (∀ i j, ∃ p : Fin n → MvPolynomial (Bool × Fin m × Fin m) ℂ, ∀ g : Ω,
        (B g).val i j = ∑ z, MvPolynomial.eval
          (fun t => if t.1 then (R g).val t.2.1 t.2.2 else (R g).inv t.2.1 t.2.2)
          (p z) * (A g).val z j) → cr B) : cr b := by
  apply cr_push ι.symm (liftR ι b) b (fun g i j => (ι.symm_apply_apply _).symm)
  apply hC (liftR ι r) (liftR ι a) (liftR ι b)
    (cr_push ι r _ (fun _ _ _ => rfl) hr) (cr_push ι a _ (fun _ _ _ => rfl) ha)
  intro i j
  obtain ⟨p,hp⟩ := hp i j
  refine ⟨fun z => MvPolynomial.map ι.toRingHom (p z), ?_⟩
  intro g
  change ι.toRingHom ((b g).val i j) = _
  rw [hp, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, MvPolynomial.map_eval]
  have hh : ι.toRingHom ∘ (fun t : Bool × Fin m × Fin m =>
      if t.1 then (r g).val t.2.1 t.2.2 else (r g).inv t.2.1 t.2.2) =
      (fun t => if t.1 then (liftR ι r g).val t.2.1 t.2.2 else (liftR ι r g).inv t.2.1 t.2.2) := by
    funext t
    rcases t with ⟨_|_,u,v⟩ <;> rfl
  rw [hh]
  rfl

theorem twocommon {Γ k : Type} [Group Γ] [Field k] [CharZero k] {n m : ℕ} (r : Γ → (Matrix (Fin n) (Fin n) k)ˣ)
    (S : Subgroup Γ) (d : Γ →* Equiv.Perm (Fin m))
    (hm : ∀ g ∈ S, ∀ h ∈ S, r (g*h) = r g * r h) :
    onSub r S ↔ onSub r (S ⊓ d.ker) := by
  let R := MonoidHom.mk' (fun g : S => r g.val) (fun g h => hm g g.property h h.property)
  let N := (d.comp S.subtype).ker
  rw [subCr r S R (fun _ => rfl),restrictExtend R N]
  exact (via r (S ⊓ d.ker) (fun t : N => t.val.val)
    (fun t => ⟨t.val.property,t.property⟩)
    (fun g hg => ⟨⟨⟨g,hg.1⟩,hg.2⟩,rfl⟩) (R.comp N.subtype) (fun _ => rfl)).symm


theorem pushComplete {Γ k : Type} [Group Γ] [Field k] [CharZero k] {n m : ℕ}
    {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
    {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}
    (ι : k ≃+* ℂ) (A : Subgroup Γ) (f : G →* H) (hf : RegularHom f)
    (a : Γ → H) (ρ : Γ → G) (ha : Cocy A τ a) (hρ : Cocy A σ ρ)
    (red : Complete A σ ρ) (hψ : Cocy A τ (fun g => f (ρ g) * a g))
    (hA : ∀ (N : Subgroup Γ) (q : N →* (M k m)ˣ), (∀ g ∈ N, g ∈ A) →
      (∀ g ∈ N, τ g = 1) → (∀ g : N, q g = (a g.val).val) → cr q) :
    Complete A τ (fun g => f (ρ g) * a g) := by
  classical
  let ψ := fun g => f (ρ g) * a g
  have mul {s : ℕ} (L : Subgroup (M k s)ˣ) (d : Γ →* Equiv.Perm (Fin s))
      (u : Γ → L) (hu : Cocy A d u)
      (g : Γ) (hg : g ∈ A ⊓ d.ker) (h : Γ) (hh : h ∈ A ⊓ d.ker) :
      (u (g*h)).val = (u g).val * (u h).val := by
    apply Units.ext
    rw [hu g hg.1 h hh.1,show d g = 1 from hg.2]
    rfl
  have hR : onSub (fun g => (ρ g).val) (A ⊓ σ.ker) := by
    simpa only [Complete,onSub,Subgroup.mem_inf,MonoidHom.mem_ker,SetLike.mem_coe,and_imp] using red
  let N := A ⊓ σ.ker ⊓ τ.ker
  let r : N →* (M k n)ˣ := MonoidHom.mk' (fun g : N => (ρ g.val).val)
    (fun g h => mul G σ ρ hρ _ g.property.1 _ h.property.1)
  have inc (g : N) : g.val ∈ A ⊓ τ.ker := ⟨g.property.1.1,g.property.2⟩
  let q : N →* (M k m)ˣ := MonoidHom.mk' (fun g : N => (a g.val).val)
    (fun g h => mul H τ a ha _ (inc g) _ (inc h))
  let b : N →* (M k m)ˣ := MonoidHom.mk' (fun g : N => (ψ g.val).val)
    (fun g h => mul H τ ψ hψ _ (inc g) _ (inc h))
  have hr : cr r := (subCr (fun g => (ρ g).val) N r (fun _ => rfl)).mp
    ((twocommon _ _ τ (mul G σ ρ hρ)).mp hR)
  have hq : cr q := hA N q (fun g hg => hg.1.1) (fun _ hg => hg.2) (fun _ => rfl)
  have hb : cr b := by
    refine twocrLift ι r q b hr hq ?_ twocrPoly
    choose Q hQ using hf
    intro i j
    refine ⟨Q i,?_⟩
    intro g
    change ((f (ρ g.val)).val.val * (a g.val).val.val) i j = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [hQ i z]
    rfl
  have hB : onSub (fun g => (ψ g).val) (A ⊓ τ.ker) := by
    apply (twocommon _ _ σ (mul H τ ψ hψ)).mpr
    rw [inf_right_comm]
    exact (subCr (fun g => (ψ g).val) N b (fun _ => rfl)).mpr hb
  simpa only [Complete,ψ,onSub,Subgroup.mem_inf,MonoidHom.mem_ker,SetLike.mem_coe,and_imp] using hB

#print axioms pushComplete
end LiuGlobalTransfer.Dual
