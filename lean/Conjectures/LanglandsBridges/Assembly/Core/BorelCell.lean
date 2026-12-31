import Conjectures.LanglandsBridges.Assembly.Core.Cosets

open LiuSynthesis
namespace LiuAssembly
noncomputable section
variable {G X : Type} [Group G] [CommGroup X] {K : Subgroup G}

/-- Iwasawa data for the normalized unramified principal series.
For applications weight must be the half modulus of the chosen Borel
and degree the unramified cocharacter quotient. -/
structure BorelData (K : Subgroup G) (X : Type) [CommGroup X] where
  B : Subgroup G
  iw : ∀ g, ∃ b : B, b.val⁻¹*g ∈ K
  degree : B →* X
  weight : B →* ℂˣ
  degK : ∀ b : B, b.val ∈ K → degree b = 1
  wtK : ∀ b : B, b.val ∈ K → weight b = 1

namespace BorelData
variable (D : BorelData K X)

def monomial (b : D.B) : MonoidAlgebra ℂ X :=
  MonoidAlgebra.single (D.degree b) (D.weight b).val

def cell (g : G) : MonoidAlgebra ℂ X := D.monomial (D.iw g).choose

theorem cell_of (g : G) (b : D.B) (h : b.val⁻¹*g ∈ K) : D.cell g = D.monomial b := by
  let a := (D.iw g).choose
  have hab : (b⁻¹*a).val ∈ K := by
    have hu := K.mul_mem h (K.inv_mem (D.iw g).choose_spec)
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,a,mul_inv_rev,inv_inv,mul_assoc,
      mul_inv_cancel_left] using hu
  have ed := D.degK _ hab
  have ew := D.wtK _ hab
  rw [map_mul,map_inv,inv_mul_eq_one] at ed ew
  change D.monomial a = _
  simp only [monomial,ed,ew]

theorem cell_right (u : G) (hu : u ∈ K) (g : G) : D.cell (g*u) = D.cell g := by
  apply D.cell_of _ (D.iw g).choose
  rw [← mul_assoc]
  exact K.mul_mem (D.iw g).choose_spec hu

variable (t : X →* ℂˣ)

def eval : MonoidAlgebra ℂ X →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp t)

def vector (g : G) : ℂ := eval t (D.cell g)

theorem vector_formula (b : D.B) (k : G) (hk : k ∈ K) :
    D.vector t (b.val*k) = (D.weight b).val * (t (D.degree b)).val := by
  have h : b.val⁻¹ * (b.val * k) ∈ K := by simpa using hk
  simp only [vector,D.cell_of _ b h,monomial,eval,MonoidAlgebra.lift_single,
    smul_eq_mul,MonoidHom.comp_apply,Units.coeHom_apply]

theorem vector_one : D.vector t 1 = 1 := by
  simpa using D.vector_formula t 1 1 K.one_mem

theorem vector_right (u : G) (hu : u ∈ K) (g : G) :
    D.vector t (g*u) = D.vector t g := by rw [vector,D.cell_right _ hu];rfl

theorem vector_left (b : D.B) (g : G) :
    D.vector t (b.val*g) = (D.weight b).val * (t (D.degree b)).val * D.vector t g := by
  obtain ⟨a,ha⟩ := D.iw g
  have he := D.vector_formula t (b*a) _ ha
  have h := D.vector_formula t a _ ha
  rw [mul_inv_cancel_left] at h
  rw [Subgroup.coe_mul,mul_assoc,mul_inv_cancel_left] at he
  rw [he,h,map_mul,map_mul,map_mul,Units.val_mul,Units.val_mul]
  ring

def polynomial (a : G) (h : Small K a) : MonoidAlgebra ℂ X :=
  ∑ i, D.cell ((partition K a h).b i)

theorem polynomial_eq (a : G) (h : Small K a) {n : ℕ} {b : Fin n → G}
    (hb : Reps K a n b) :
    D.polynomial a h = ∑ i, D.cell (b i) :=
  sum_unique K D.cell (fun g u hu => D.cell_right u hu g) (partition K a h).reps hb

theorem evaluated (a : G) (h : Small K a) {n : ℕ} {b : Fin n → G}
    (hb : Reps K a n b) :
    eval t (D.polynomial a h) = ∑ i, D.vector t (b i) := by
  rw [D.polynomial_eq a h hb,map_sum]
  rfl

theorem action (a : G) (h : Small K a) {n : ℕ} {b : Fin n → G}
    (hb : Reps K a n b) (g : G) :
    ∑ i, D.vector t (g*b i) = eval t (D.polynomial a h) * D.vector t g := by
  obtain ⟨p,hp⟩ := D.iw g
  have he := sum_left K hb (D.vector t) (D.vector_right t) p.val hp
  have hv := D.vector_formula t p _ hp
  rw [mul_inv_cancel_left] at hv
  simp only [mul_inv_cancel_left] at he
  rw [he,hv,D.evaluated t a h hb,mul_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => D.vector_left t _ _)

end BorelData
end
end LiuAssembly
#print axioms LiuAssembly.BorelData.polynomial_eq
#print axioms LiuAssembly.BorelData.action
