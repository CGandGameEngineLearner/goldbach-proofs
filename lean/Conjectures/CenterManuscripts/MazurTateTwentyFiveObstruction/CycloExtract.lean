import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloFactor
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloClass

namespace M25.Cyclo
noncomputable section

theorem common_div {x y a b w : O} (hc : IsCoprime x y)
    (ha : a ∣ x+ξ*y) (hb : b ∣ x+w*y) (hw : ξ-w ∣ 5) {d : O}
    (ha' : d ∣ a) (hb' : d ∣ b) : d ∣ 5 := by
  have h1 := dvd_trans ha' ha
  have h2 := dvd_trans hb' hb
  have hy : d ∣ 5*y := by
    refine dvd_trans ?_ (mul_dvd_mul_right hw y)
    convert dvd_sub h1 h2 using 1
    ring
  have hx : d ∣ 5*x := by
    convert dvd_sub (dvd_mul_of_dvd_right h1 5) (dvd_mul_of_dvd_right hy ξ) using 1
    ring
  obtain ⟨p,q,h⟩ := hc
  convert dvd_add (dvd_mul_of_dvd_right hx p) (dvd_mul_of_dvd_right hy q) using 1
  linear_combination -5*h

theorem coprime_norm {x y a b t w : O} (hc : IsCoprime x y)
    (ha : a ∣ x+ξ*y) (hb : b ∣ x+w*y) (hw : ξ-w ∣ 5)
    (ht : IsCoprime (5:O) t) (hat : a ∣ t^5) : IsCoprime a b := by
  letI : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.five_pid L
  apply IsRelPrime.isCoprime
  intro d ha' hb'
  exact ht.pow_right.isUnit_of_dvd' (common_div hc ha hb hw ha' hb') (dvd_trans ha' hat)

theorem extract_power {x y t : ℤ} {e : Fin 2} (hc : IsCoprime x y)
    (hf : form x y = 5^e.val*t^5) (ht : ¬5 ∣ t) (he : e=1 → 5 ∣ x+y) :
    ∃ (j k : Fin 5) (w : O), (x:O)+ξ*y = (1-ξ)^e.val * ξ^j.val * (1+ξ)^k.val * w^5 := by
  letI : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.five_pid L
  have ht' : IsCoprime (5:O) (t:O) := by
    have h5 : Prime (5:ℤ) := by norm_num
    simpa using (h5.coprime_iff_not_dvd.mpr ht).map (Int.castRingHom O)
  have hc' : IsCoprime (x:O) (y:O) := hc.map (Int.castRingHom O)
  obtain ⟨a,b,c,d,ha,hb,hc2,hd,hpow⟩ := normalized_prod hf he
  have hat : a ∣ (t:O)^5 := ⟨_,hpow.symm⟩
  have ha1 : a ∣ (x:O)+ξ*y := ha.symm ▸ dvd_mul_left _ _
  have hab := coprime_norm hc' ha1 (show b ∣ (x:O)+ξ^2*y by rw [hb]; exact dvd_mul_left _ _)
    div_five2 ht' hat
  have hac := coprime_norm hc' ha1 (show c ∣ (x:O)+ξ^3*y by rw [hc2]; exact dvd_mul_left _ _)
    div_five3 ht' hat
  have had := coprime_norm hc' ha1 (show d ∣ (x:O)+ξ^4*y by rw [hd]; exact dvd_mul_left _ _)
    div_five4 ht' hat
  obtain ⟨r,u,hu⟩ := exists_associated_pow_of_associated_pow_mul
    ((hab.mul_right hac).mul_right had) (show Associated ((t:O)^5) (a*(b*c*d)) from
      ⟨1, by simpa using hpow.symm⟩)
  obtain ⟨j,k,z,hz⟩ := class_normal u
  refine ⟨j,k,r*z,?_⟩
  rw [ha,← hu,hz]
  ring

theorem filtered_power {x y : ℤ} (hc : IsCoprime x y) (hx : ¬5 ∣ x) (hy : ¬5 ∣ y)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p (form x y)) :
    ∃ (w : O) (t : ℤ), ¬5 ∣ t ∧
      (((x:O)+ξ*y=(1+ξ)*w^5 ∧ form x y = t^5) ∨
      ((x:O)+ξ*y=(1-ξ)*w^5 ∧ form x y = 5*t^5)) := by
  obtain ⟨e,t,hf,ht,he⟩ := form_split hx hy hv
  obtain ⟨j,k,w,h⟩ := extract_power hc hf ht he
  refine ⟨w,t,ht,?_⟩
  rcases filter_res hx h with ⟨_,_,_,h0⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl⟩
  · exact (hy h0).elim
  · exact Or.inl ⟨by simpa using h, by simpa using hf⟩
  · exact Or.inr ⟨by simpa using h, by simpa using hf⟩

end
end M25.Cyclo
