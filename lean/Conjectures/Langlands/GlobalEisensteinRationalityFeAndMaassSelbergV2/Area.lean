import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Grid

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN IsDedekindDomain
open scoped Classical
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}

lemma levi_rel [Nontrivial A] {K : Subgroup (Big m A)} {x y : Big m A} (h : related φ K x y) :
    ∃ a ∈ rationals φ m, ∃ b ∈ rationals φ m, ∃ u ∈ mid A m, ∃ k ∈ K, pair a b*x = u*y*k := by
  obtain ⟨p,hp,u,hu,k,hk,he⟩ := (rel_iff ..).mp h
  obtain ⟨a,b,v,ha,hb,hv,rfl⟩ := rational_para hp
  refine ⟨a,ha,b,hb,_,Subgroup.mul_mem _ (pair_conj a b (Subgroup.inv_mem _ hv)) hu,k,hk,?_⟩
  rw [show x = (pair a b * v)⁻¹ * (u*y*k) by rw [← he,inv_mul_cancel_left]]
  group

lemma central_rel [Nontrivial A] {K : Subgroup (Big m A)} {x y : Big m A} (h : related φ K x y)
    (z t : Aˣ) : related φ K (pair (central m z) (central m t) * x)
      (pair (central m z) (central m t) * y) := by
  obtain ⟨a,ha,b,hb,u,hu,k,hk,he⟩ := levi_rel h
  let p := pair (central m z) (central m t)
  have hp : pair a b * p = p * pair a b := by
    unfold p
    rw [pair_mul,pair_mul,central_commute,central_commute t]
  apply (rel_iff ..).mpr
  refine ⟨_,⟨levi_le (pair_mem _ _),pair_rat ha hb⟩,_,pair_conj (central m z) (central m t) hu,k,hk,?_⟩
  change pair a b * (p*x) = p*u*p⁻¹ * (p*y) * k
  rw [← mul_assoc,hp,mul_assoc,he]
  group

variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)] {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {u : (Adele R S F)ˣ} {K : Subgroup (Big m (Adele R S F))}
  {U : Bool → Submodule ℂ (Big m (Adele R S F) → ℂ)} {h : Big m (Adele R S F) → ℤ}

def degreeBand (hp : ProductFormula v w F) (hu : uniformScale u)
    (hd : 0 < delta w) (hm : 1 ≤ m) (hk : K ≤ compactGroup (integers R S F) (m+m)) :
    Band (AdelicHN.diag (F := F) R S) K where
  inside g := 0 ≤ volumeDeg v w g ∧ volumeDeg v w g < 2 * delta w * m
  left := by
    rintro _ ⟨a,rfl⟩ g
    rw [volume_mul,volume_rat _ _ hp,zero_add]
  right := by
    intro k h g
    rw [volume_mul,volume_unit _ _ (hk h),add_zero]
  rad := by
    intro x hx g
    rw [volume_mul,volume_unipotent _ _ hx,zero_add]
  all := by
    intro g
    let d := 2 * delta w * m
    have hpos : 0 < d := mul_pos (mul_pos (by decide) hd) (by exact_mod_cast hm)
    let i := volumeDeg v w g / d
    refine ⟨u^i,?_⟩
    rw [volume_mul,volume_central v w hu,Nat.cast_add,
      show -(delta w * ((m:ℤ)+m) * i) + volumeDeg v w g = volumeDeg v w g % d by
        rw [Int.emod_def]; unfold i d; ring]
    exact ⟨Int.emod_nonneg _ hpos.ne',Int.emod_lt_of_pos _ hpos⟩

lemma degreeMotion [Nontrivial (Adele R S F)] (hp : ProductFormula v w F) (hu : uniformScale u)
    (hd : 0 < delta w) (hm : 1 ≤ m) (hk : K ≤ compactGroup (integers R S F) (m+m))
    (s : Scale h U) (ha : s.act = balanced m u) :
    Motion (degreeBand hp hu hd hm hk) s where
  inside n g hg := by
    change 0 ≤ volumeDeg v w (s.act n g) ∧ volumeDeg v w (s.act n g) < _
    rw [ha,balanced_volume _ _ hu]
    exact hg
  rel n a b e := by
    rw [ha]
    exact central_rel e _ _

end
end Packet.Cuspidal