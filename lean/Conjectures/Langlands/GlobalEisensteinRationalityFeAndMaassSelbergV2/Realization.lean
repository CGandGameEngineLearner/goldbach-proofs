import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Sections

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN Function ConstantTerm
open scoped Classical ComplexConjugate
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}
  {K : Subgroup (Big m A)} {U : Bool → Submodule ℂ (Big m A → ℂ)}
  {h : Big m A → ℤ} {w : Big m A → ℂ} {tw : Family (Big m A)}

variable [Nontrivial A] [NeZero m]

namespace Level
variable (L : Level φ K h w U) (B : input φ K h w U tw)

include L in
lemma center (hp : proper φ K) (H : Modulus φ K h w)
    {e : Bool} {f : Big m A → ℂ} (hf : f ∈ U e) (i : ℤ)
    (z t : Aˣ) (a : ℂ) (ha : ∀ y, f (blk m t z*y) = a * f y) (g : Big m A) :
    B.M (p h U f (i-h (blk m z t*g))) (blk m z t*g) =
      a * B.M (p h U f (i-h g)) g := by
  obtain ⟨d,c,hc,_,he⟩ := H z t
  let x := p h U f (i-h (blk m z t*g))
  let y := p h U f (i-h g)
  have cov (k : Big m A) : seed w x (blk m t z*k) = (c⁻¹*a) * seed w y k := by
    have ht : h k - d = i - (h g + d) ↔ h k = i - h g := by omega
    dsimp only [x,y]
    rw [seed,seed,p_val hf,p_val hf,strip,strip,(he k).2.1,(he g).1,(he k).2.2.2.1,ha]
    simp only [ht,mul_ite,mul_zero]
    split <;> ring
  have hct : openTerm φ K (seed w x) (blk m z t*g) =
      (c^2*(c⁻¹*a)) * openTerm φ K (seed w y) g :=
    covariance (L.properties B x) (L.properties B y) hp B.fin (central m z) (central m t)
      (c⁻¹*a) (c^2) cov g (he g).2.2.2.2
  have hm := L.M_open B x (blk m z t*g)
  rw [hct,← L.M_open B,(he g).2.2.1] at hm
  change B.M x _ = a * B.M y _
  apply mul_left_cancel₀ (mul_ne_zero hc (B.hw g))
  rw [hm]
  field_simp

include L in
theorem reflected (hp : proper φ K) (fin : extraFinite φ K) (H : Modulus φ K h w)
    (χ : Bool → Aˣ →* ℂˣ) (u : ∀ e, U e = sectionSpace φ K (blk m) (χ e) (χ (!e))) :
    Reflects B := by
  intro e f hf i
  have hx : f ∈ sectionSpace φ K (blk m) (χ e) (χ (!e)) := u e ▸ hf
  rw [u,Bool.not_not]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a ha g
    dsimp only
    rw [L.para _ ⟨levi_le ha.1,ha.2⟩ g,L.M_rat B hp _ _ ha]
  · intro a ha g
    dsimp only
    rw [L.rad _ ha g,L.M_inv B _ _ ha]
  · intro k hk g
    dsimp only
    rw [L.right _ hk g,L.M_right B _ _ hk]
  · intro z t g
    exact L.center B hp H hf i z t _ (fun y => by rw [hx.2.2.2.1,mul_comm (χ e t : ℂ)]) g
  intro r s hr hm g J T hT
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) (L.M_cusp B fin (p h U f (i-h g)) r s hr hm g T hT)
  dsimp only
  rw [L.small r s hr hm _ j.out.property g]

end Level

set_option maxHeartbeats 1200000 in
theorem realize (L : Level φ K h w U) (B : input φ K h w U tw)
    (hp : proper φ K) (fin : extraFinite φ K) (H : Modulus φ K h w)
    (χ : Bool → Aˣ →* ℂˣ) (u : ∀ e, U e = sectionSpace φ K (blk m) (χ e) (χ (!e)))
    (s : Scale h U) (hs : ∀ e, s.a (!e) = (s.a e)⁻¹) (t : Aˣ) (ha : s.act = balanced m t)
    (D : Band φ K) (C : Grid D s) (M : Motion D s) :
    ∃ (D' : Type) (_ : AddCommGroup D') (_ : Module ℂ D')
      (Y : Slices D' (Big m A) h w U),
      (∀ e f, f ∈ U e → ∀ n g, Y.E (Y.packet f n) g = coeffAt h (index φ m) tw f g n) ∧
      (∀ x g, mean (fun j => Y.E x (Slices.shifts (gamma φ m) K g j)) = w g * (Y.view x g + Y.M x g)) ∧
      (∀ x, ShiftSpace.autoLaws (gamma φ m) K (Y.E x)) := by
  have inv (n : ℤ) (g : Big m A) : mass φ K w (s.act n g) = mass φ K w g := by
    rw [ha]
    exact H.mass hp B _ _ g
  obtain ⟨Z,S,R⟩ := C.samples M L hp B inv
  let W := R.measure L B hp
  let Y := W.model hs (L.reflected B hp fin H χ u)
  exact ⟨space h U,inferInstance,inferInstance,Y,fun _ _ hf => B.E_packet hf,
    B.decomposition,L.automorphic B⟩

end
end Packet.Cuspidal