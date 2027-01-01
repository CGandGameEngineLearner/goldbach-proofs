import Conjectures.LanglandsBridges.Assembly.V3Place
import Conjectures.LanglandsBridges.Assembly.Core.LocalFamily
import Conjectures.LanglandsBridges.Assembly.Core.FromPair
open LiuAssembly LiuSynthesis V1Assembly
namespace LiuEisenstein
set_option maxHeartbeats 4400000
variable {I P : Type} (G : I → Type) [∀ i, Group (G i)] (K L : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]
  {Γ : Subgroup (Adeles G K)} (d : P → RadicalData Γ) (Z : P → Subgroup (Adeles G K))

def ParabolicAt (v : I) {X : Type} [CommGroup X] (pol : G v → MonoidAlgebra ℂ X)
    (ns : G v → ℕ) (p : ∀ j, Fin (ns j) → G v) : Prop :=
  let loc := RestrictedProduct.mulSingleMonoidHom K v
  ∃ (B : Subgroup (G v)) (chart : MinimalChart (K v) B pol ns p),
    ∀ i, ∃ (M : Subgroup (Adeles G K)) (r : ℕ) (z : Multiplicative (Fin r → ℤ) →* G v) (U : Subgroup (G v)),
      M ≤ Γ ∧ M ≤ Subgroup.normalizer ((d i).N : Set (Adeles G K)) ∧ U.map loc ≤ (d i).N ∧
      (∀ a, loc (z a) ∈ Subgroup.normalizer ((d i).N ⊔ M : Subgroup (Adeles G K)).carrier) ∧
      StandardParabolic U (K v) B pol ns p chart z ∧
      ∀ t : ↥(Z i), ∃ m ∈ (d i).N ⊔ M, ∃ a, t.val = m * loc (z a)

theorem atProduct (v : I) (good : L v = K v)
    {X W : Type} [CommGroup X] [Group W] [Fintype W]
    (σ : W →* MulAut X) (pol : G v → MonoidAlgebra ℂ X) (ht : X → ℕ)
    (stable : ∀ w m, ht (σ w m) = ht m)
    (inv : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (pol j) = pol j)
    (tri : ∀ m, ∃ j, (pol j).coeff m ≠ 0 ∧ ∀ x, (pol j).coeff x ≠ 0 →
      ht x < ht m ∨ ∃ w, x = σ w m)
    (ns : G v → ℕ) (p : ∀ j, Fin (ns j) → G v) (reps : ∀ j, Reps (K v) j (ns j) (p j))
    (par : ParabolicAt G K d Z v pol ns p) :
    V3Place (productLevel G K L) d Z ns (fun j i => RestrictedProduct.mulSingle K v (p j i)) := by
  classical
  let loc := RestrictedProduct.mulSingleMonoidHom K v
  let ev : Adeles G K →* G v := { toFun := fun x => x v, map_one' := rfl, map_mul' := fun _ _ => rfl }
  obtain ⟨B,chart,all⟩ := par
  refine ⟨G v,X,W,inferInstance,inferInstance,inferInstance,inferInstance,K v,B,loc,ev,p,σ,pol,ht,chart,fun _ _ => rfl,?_,?_,?_,?_,stable,inv,tri,?_,all⟩
  · intro x
    exact Pi.mulSingle_eq_same v x
  · intro b hb x
    change b v = 1 at hb
    show b * loc x = loc x * b
    ext j
    change b j * Pi.mulSingle v x j = Pi.mulSingle v x j * b j
    by_cases hj : j = v
    · subst j; rw [hb,one_mul,mul_one]
    · rw [Pi.mulSingle_eq_of_ne hj,one_mul,mul_one]
  · intro x hx i
    change Pi.mulSingle v x i ∈ L i
    by_cases e : i = v
    · subst i; simpa [good]
    · simp [e]
  · intro x hx
    rw [← good]
    exact hx v
  · intro j k hk
    let M := productLevel G K L
    let b := fun i => RestrictedProduct.mulSingle K v (p j i)
    have hb := globalReps G K L M (fun _ => Iff.rfl) v j (p j) (by rw [good];exact reps j)
    have hk' := left_translate M hb hk
    choose e he using fun i => (hb.1 (k * b i)).mp ((hk'.1 _).mpr ⟨i,by simp [b]⟩)
    have inj : Function.Injective e := by
      intro i l hil
      have hh := he i
      rw [hil] at hh
      apply hk'.2
      simpa only [b, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
        M.mul_mem (M.inv_mem hh) (he l)
    exact ⟨Equiv.ofBijective e ⟨inj,Finite.surjective_of_injective inj⟩,fun i => by
      rw [mul_assoc]; exact he i⟩
#print axioms atProduct
end LiuEisenstein
