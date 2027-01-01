import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.PolyRepBase
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.PolyRepTensor
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Normal

namespace AC
namespace Poly
variable {Ω : Type} [Group Ω] {n : ℕ}

theorem Realized.nice_mem {f : Ω → ℂ} (hf : Realized f) : f ∈ nice Ω := by
  cases hf with
  | mk ρ h L v => exact coeff_nice ρ h L v

theorem poly_nice {ι : Type} (x : Ω → ι → ℂ) (hx : ∀ i, Realized (fun g => x g i))
    (p : MvPolynomial ι ℂ) : ∀ (u : Ω → ℂ), Realized u →
      (fun g => MvPolynomial.eval (x g) p * u g) ∈ nice Ω := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro u hu
    simp only [MvPolynomial.eval_C]
    exact (nice Ω).smul_mem c hu.nice_mem
  | add p q hp hq =>
    intro u hu
    simp only [map_add, add_mul]
    exact (nice Ω).add_mem (hp _ hu) (hq _ hu)
  | mul_X p i hp =>
    intro u hu
    simp only [map_mul,MvPolynomial.eval_X,mul_assoc]
    exact hp _ ((hx i).mul hu)

theorem realized_val (r : Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hr : cr r) (i j : Fin n) : Realized (fun g => (r g).val i j) := by
  have h := col (rep r) ((cr_iff_module r).mp hr) i j
  change Realized (fun g => (r g).val.mulVec (Pi.single j 1) i) at h
  simp only [Matrix.mulVec_single_one] at h
  exact h

theorem realized_inv (r : Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hr : cr r) (i j : Fin n) : Realized (fun g => (r g).inv i j) := by
  have h := inverse_col (rep r) ((cr_iff_module r).mp hr) i j
  change Realized (fun g => (r g⁻¹).val.mulVec (Pi.single j 1) i) at h
  simp only [Matrix.mulVec_single_one,map_inv] at h
  exact h

theorem cr_of_nice (b : Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (h : ∀ i j, (fun g => (b g).val i j) ∈ nice Ω) : cr b := by
  apply (cr_iff_module b).mpr
  apply ss_of_nice
  intro i v
  have he : (fun g => rep b g v i) =
      ∑ j : Fin n, (v j) • (fun g => (b g).val i j) := by
    funext g
    rw [Finset.sum_apply]
    change (b g).val.mulVec v i = _
    simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact (nice Ω).sum_mem (fun j _ => (nice Ω).smul_mem _ (h i j))

end Poly
open Poly

theorem crPoly {Ω : Type} [Group Ω] {n : ℕ}
    (r a b : Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (hr : cr r) (ha : cr a)
    (hp : ∀ i j, ∃ p : Fin n → MvPolynomial (Bool × Fin n × Fin n) ℂ, ∀ g : Ω,
      (b g).val i j = ∑ z, MvPolynomial.eval
        (fun t => if t.1 then (r g).val t.2.1 t.2.2 else (r g).inv t.2.1 t.2.2)
          (p z) * (a g).val z j) : cr b := by
  let x (g : Ω) (t : Bool × Fin n × Fin n) :=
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

end AC
