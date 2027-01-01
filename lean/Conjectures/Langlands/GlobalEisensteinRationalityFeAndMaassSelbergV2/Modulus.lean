import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Changing
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Realization

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN IsDedekindDomain ConstantTerm
open scoped Classical ComplexConjugate
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)] {m q : ℕ} {v : HeightOneSpectrum R → ℕ}
  {u : (Adele R S F)ˣ} {K : Subgroup (Big m (Adele R S F))}
  {h : Big m (Adele R S F) → ℤ} {W : Big m (Adele R S F) → ℂ}
  {U : Bool → Submodule ℂ (Big m (Adele R S F) → ℂ)}

open ScaleMeasure

def rho (q m : ℕ) : ℂ := (q : ℂ) ^ (-((m : ℂ)/2))

lemma rho_ne (hq : 1 < q) (m : ℕ) : rho q m ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast (Nat.zero_lt_one.trans hq).ne'))

lemma rho_real (q m : ℕ) : conj (rho q m) = rho q m := by
  have e := Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) q) (-((m:ℝ)/2))
  simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast] at e
  rw [rho,← e,Complex.conj_ofReal]

lemma square_rho (hq : 1 < q) (m : ℕ) (d : ℤ) :
    (rho q m ^ d) ^ 2 = (q:ℂ)^((m:ℤ)*(-d)) := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans hq).ne'
  have e : rho q m ^ 2 = (q:ℂ)^(-(m:ℤ)) := by
    rw [rho,sq,← Complex.cpow_add _ _ hn,show -((m:ℂ)/2) + -((m:ℂ)/2) = -(m:ℂ) by ring,
      Complex.cpow_neg,Complex.cpow_natCast,zpow_neg,zpow_natCast]
  rw [← zpow_natCast,← zpow_mul,mul_comm d,zpow_mul,zpow_natCast,e,← zpow_mul,neg_mul,mul_neg]

lemma central_mass {A : Type} [CommRing A] {φ : F →+* A} {K : Subgroup (Big m A)}
    (t : Aˣ) (g : Big m A) : massN φ K (central (m+m) t*g) = massN φ K g := by
  unfold massN
  rw [lattice_left (fun v _ => (central_commute t v).symm)]

lemma ratio (m : ℕ) {A : Type} [CommRing A] (a b : Aˣ) :
    blk m a b = central (m+m) b * shift m (a*b⁻¹) := by
  rw [blk,central_pair,shift,pair_mul,← central_mul,mul_one,show b*(a*b⁻¹) = a by
    rw [mul_comm a,mul_inv_cancel_left]]

set_option maxHeartbeats 1200000 in
theorem modulus_law [Infinite F]
    (hq : 1 < q) (hp : ProductFormula v (weight (S := S) q) F)
    (hd : 0 < delta (weight (S := S) q)) (hr : finiteResidues R)
    (hs : ∀ I : Ideal S, I ≠ ⊥ → ∃ n : ℕ, I.absNorm = q ^ n)
    (ha : partProperty R S F) (hu : uniformScale u)
    (hk : K ≤ compactGroup (integers R S F) (m+m))
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex)
    (hc : coordinates v (weight (S := S) q) h) (hw : ∀ g, W g = rho q m ^ h g) :
    Modulus (AdelicHN.diag R S) K h W := by
  let O := integers R S F
  let φ : F →+* Adele R S F := AdelicHN.diag R S
  let w := weight (S := S) q
  let B := Maximal O m
  have := base_infinite S F
  have all (H : Subgroup (Big m (Adele R S F))) (hh : (H.subgroupOf B).FiniteIndex) (g) :
      Finite (Unfold.J (gamma φ m) H (mid _ m) g) :=
    finite_average (ad_coding hr (finite_of_powers hq hs)) (scale_approx ha hu)
      ad_denominators ad_units H hh m g
  have hb : (B.subgroupOf B).FiniteIndex := by rw [Subgroup.subgroupOf_self]; infer_instance
  have hi : Decomposes O m := by
    intro g
    obtain ⟨a,b,x,hx,k,hk,e,_⟩ := hc g
    exact ⟨a,b,x,hx,k,hk,e⟩
  have mass (z : (Adele R S F)ˣ) (g : Big m (Adele R S F)) :
      massN φ K (shift m z * g) = modulus v w m hq z * massN φ K g :=
    change_level radical_normal radicals_commute hk hK (all K hK) (all B hb)
      (shift_mem _ _) g _ (scalar_mass hq hp hd hr hs ha hu hi (all B hb) z g)
  intro z t
  let d := volumeDeg v w (central m t) - volumeDeg v w (central m z)
  have he : volumeDeg v w (central m (z*t⁻¹)) = -d := by
    have e := volume_mul v w (central m t⁻¹) (central m t)
    rw [← central_mul,inv_mul_cancel,central_one,volume_unit _ _ (Subgroup.one_mem _)] at e
    rw [central_mul,volume_mul]
    unfold d
    omega
  refine ⟨d,rho q m ^ d,zpow_ne_zero _ (rho_ne hq _),by rw [map_zpow₀,rho_real],fun g => ?_⟩
  have e₁ : h (blk m z t * g) = h g + d := hc.act _ _ g
  have e₂ : h (blk m t z * g) = h g - d := by
    refine (hc.act (central m t) (central m z) g).trans ?_
    rw [sub_eq_add_neg (h g),show -d = volumeDeg v w (central m z) - volumeDeg v w (central m t)
      from neg_sub _ _]
  refine ⟨e₁,e₂,?_,?_,?_⟩
  · rw [hw,hw,e₁,zpow_add₀ (rho_ne hq _),mul_comm]
  · rw [hw,hw,e₂,sub_eq_add_neg,zpow_add₀ (rho_ne hq _),zpow_neg,mul_comm]
  · rw [ratio,mul_assoc,central_mass,mass,square_rho hq]
    change (q:ℂ)^((m:ℤ)*volumeDeg v w (central m (z*t⁻¹))) * massN φ K g = _
    rw [he]

end
end Packet.Cuspidal