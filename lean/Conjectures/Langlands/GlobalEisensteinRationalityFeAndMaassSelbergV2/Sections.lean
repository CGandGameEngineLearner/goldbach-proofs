import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.OrbitCount
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Compatible

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN Function ConstantTerm
open scoped Classical ComplexConjugate
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}
  {K : Subgroup (Big m A)} {U : Bool → Submodule ℂ (Big m A → ℂ)}
  {h : Big m A → ℤ} {w : Big m A → ℂ} {tw : Family (Big m A)}

abbrev blk (m : ℕ) (z t : Aˣ) := pair (central m z) (central m t)
def Modulus (φ : F →+* A) (K : Subgroup (Big m A)) (h : Big m A → ℤ) (w : Big m A → ℂ) :=
  ∀ z t : Aˣ, ∃ (d : ℤ) (c : ℂ), c ≠ 0 ∧ conj c = c ∧ ∀ g,
    h (blk m z t*g) = h g + d ∧ h (blk m t z*g) = h g - d ∧
    w (blk m z t*g) = c * w g ∧ w (blk m t z*g) = c⁻¹ * w g ∧
    massN φ K (blk m z t*g) = c^2 * massN φ K g

def extraFinite (φ : F →+* A) (K : Subgroup (Big m A)) :=
  ∀ r g, Finite (Unfold.J (gamma φ m) K (radical A (m+m) r) g) ∧
    Finite (Unfold.J (gamma φ m) K (overlap A m r) g)

variable [Nontrivial A]

theorem Modulus.mass (H : Modulus φ K h w) (hp : proper φ K) (B : input φ K h w U tw)
    (z t : Aˣ) (g : Big m A) :
    mass φ K w (blk m z t*g) = mass φ K w g := by
  obtain ⟨d,c,hc,hr,he⟩ := H z t
  obtain ⟨_,_,hv,_,hd⟩ := he g
  rw [mass_eq hp B,mass_eq hp B,← Complex.mul_conj',← Complex.mul_conj',hv,map_mul,hr,hd,
    show c * w g * (c * conj (w g)) = c^2 * (w g * conj (w g)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hc),blk,count_const]

namespace Level
variable (L : Level φ K h w U) (B : input φ K h w U tw)
include L

lemma mean_cusp (fin : extraFinite φ K) (x : space h U) (r) (s : Bool)
    (hr : 1 ≤ r) (hm : r < m) :
    cuspidal (gamma φ m) K (smallRad A m r s) (ct (gamma φ m) (mid A m) K (B.E x)) := by
  have T := L.automorphic B x
  have cut : 1 ≤ boxCut m r s ∧ boxCut m r s < m+m ∧ boxCut m r s ≠ m := by
    unfold boxCut
    split <;> omega
  exact compatible_cusp (compat A hm s) T.1 T.2.1 B.fin
    (fun g => (fin _ g).1) (L.fin r s hr hm) (fun g => (fin _ g).2)
    (T.2.2.2 _ cut.1 cut.2.1 cut.2.2)

omit L [Nontrivial A] in
lemma formula (x : space h U) (g : Big m A) :
    w g * B.M x g = ct (gamma φ m) (mid A m) K (B.E x) g - seed w x g := by
  have e : ct (gamma φ m) (mid A m) K (B.E x) g = w g * (x.val g + B.M x g) :=
    B.decomposition x g
  rw [e,seed,mul_add,add_sub_cancel_left]

lemma M_cusp (fin : extraFinite φ K) (x : space h U) (r) (s : Bool) (hr : 1 ≤ r) (hm : r < m) :
    cuspidal (gamma φ m) K (smallRad A m r s) (B.M x) := by
  intro g H T hT
  have h₁ := L.mean_cusp B fin x r s hr hm g T hT
  have h₂ := L.cusp r s hr hm x g T hT
  apply mul_left_cancel₀ (B.hw g)
  rw [mul_zero,Finset.mul_sum]
  have he (i : smallRad A m r s ⧸ H) :
      w g * B.M x (i.out.val*g) =
        ct (gamma φ m) (mid A m) K (B.E x) (i.out.val*g) - seed w x (i.out.val*g) := by
    rw [← formula B,L.fac _ _ (L.small r s hr hm _ i.out.property g)]
  simp only [he,Finset.sum_sub_distrib]
  exact (congrArg₂ (· - ·) h₁ h₂).trans (sub_zero _)

lemma M_right (x : space h U) (k : Big m A) (hk : k ∈ K) (g : Big m A) :
    B.M x (g*k) = B.M x g := by
  apply mul_left_cancel₀ (B.hw g)
  conv => lhs; lhs; rw [← L.fac _ _ (L.right k hk g)]
  rw [formula B,formula B,ct_right (L.automorphic B x).2.1 k hk,(L.properties B x).right k hk]

lemma M_inv (x : space h U) (u : Big m A) (hu : u ∈ mid A m) (g : Big m A) :
    B.M x (u*g) = B.M x g := by
  have T := L.automorphic B x
  apply mul_left_cancel₀ (B.hw g)
  conv => lhs; lhs; rw [← L.fac _ _ (L.rad u hu g)]
  rw [formula B,formula B,ct_inv radicals_commute
    ⟨fun a ha _ => T.1 a ha,T.2.1⟩ hu,(L.properties B x).inv u hu]

variable [NeZero m]

lemma M_open (x : space h U) (g : Big m A) :
    w g * B.M x g = openTerm φ K (seed w x) g := by
  let : Finite (fibre φ K g) := B.fin g
  have he : ct (gamma φ m) (mid A m) K (B.E x) g =
      seed w x g + openTerm φ K (seed w x) g := two_cells (L.properties B x) L.fin g
  rw [formula B,he,add_sub_cancel_left]

lemma M_rat (hp : proper φ K) (x : space h U) (a : Big m A)
    (ha : a ∈ Levi m A ⊓ gamma φ m) (g : Big m A) : B.M x (a*g) = B.M x g := by
  apply mul_left_cancel₀ (B.hw g)
  conv => lhs; lhs; rw [← L.fac _ _ (L.para a ⟨levi_le ha.1,ha.2⟩ g)]
  rw [L.M_open B,L.M_open B,rational_invariant (L.properties B x) hp B.fin a ha]

end Level
end
end Packet.Cuspidal