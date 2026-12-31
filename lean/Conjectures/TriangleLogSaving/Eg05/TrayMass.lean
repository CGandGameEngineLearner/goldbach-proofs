import Conjectures.TriangleLogSaving.Eg05.Tray

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Site
open EG05.Uniform EG05.Local

variable {C B j g l h : ℕ} {I : Finset ℕ} (s : Site C B)

lemma tray_inj (m : Middle s.S I l h) (hg : h ≤ g) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) ↑(I ×ˢ primeBand s.S g) := by
  rintro ⟨t,p⟩ hp ⟨u,q⟩ hq e
  change t*p = u*q at e
  obtain ⟨ht,hp⟩ := mem_product.mp hp
  obtain ⟨hu,hq⟩ := mem_product.mp hq
  obtain ⟨hp₁,_,hpp⟩ := mem_primeBand.mp hp
  have hlt := (m.bounds _ hu).2.trans_lt ((s.regime.pow hg).trans_lt hp₁)
  have hnd : ¬p ∣ u := fun hd => hlt.not_ge (Nat.le_of_dvd
    ((pow_pos s.sp _).trans_le (m.bounds _ hu).1) hd)
  have h₀ := (hpp.dvd_mul.mp ((dvd_mul_left p t).trans (dvd_of_eq e))).resolve_left hnd
  have he := (Nat.prime_dvd_prime_iff_eq hpp (mem_primeBand.mp hq).2.2).mp h₀
  change p = q at he
  subst q
  rw [Nat.eq_of_mul_eq_mul_right hpp.pos e]

lemma tray_mass (m : Middle s.S I l h) (hg : h ≤ g) (j : ℕ) :
    (s.tray j g I).factor =
      harmonicMass (primeBand s.Z j) * (harmonicMass I * harmonicMass (primeBand s.S g)) := by
  unfold Choice.factor Choice.den tray
  dsimp only
  rw [harmonicMass,harmonicMass,sum_image (s.tray_inj m hg),sum_product]
  simp only [Nat.cast_mul,mul_inv,harmonicMass,mul_sum,sum_mul]
  exact sum_comm

lemma band_mass (hg : 1 ≤ g) (hu : g ≤ 29000) : smallMass ≤ harmonicMass (primeBand s.S g) := by
  obtain ⟨_,hn⟩ := s.regime.power
  exact s.regime.plenty.band_min s.regime.two hn hg hu

lemma tray_limit (m : Middle s.S I l h) (hg : h ≤ g) (hj : 1 ≤ j) (hj' : j ≤ 4)
    (hg' : 1 ≤ g) (hu : g ≤ 29000)
    {A D : ℝ} (hd : 0 ≤ D) (ht : D ≤ A*harmonicMass I) :
    smallMass*(D*smallMass) ≤ A*(s.tray j g I).factor := by
  obtain ⟨n,hn⟩ := s.powerZ
  have h₀ := (s.supply.mono s.yZ).band_min (s.yt.trans s.yZ) hn hj (by omega)
  rw [s.tray_mass m hg,mul_left_comm A _,←mul_assoc A]
  exact mul_le_mul h₀ (mul_le_mul ht (s.band_mass hg' hu) smallMass_pos.le (hd.trans ht))
    (mul_nonneg hd smallMass_pos.le) (mass_pos _)

lemma neg_limit (hj : 1 ≤ j) (hj' : j ≤ 4) (hg : 2500 ≤ g) (hu : g ≤ 29000) :
    smallMass^3/100 ≤ EG05.height s.M*(s.tray j g s.negSide).factor := by
  apply le_trans _ (s.tray_limit s.middleNegative hg hj hj' (by omega) hu
    (div_nonneg smallMass_pos.le (by norm_num)) s.regime.price_negative.1)
  exact le_of_eq (by ring)

lemma pos_limit (hj : 1 ≤ j) (hj' : j ≤ 4) (hg : 2521 ≤ g) (hu : g ≤ 29000) :
    smallMass^3 ≤ (s.tray j g s.posSide).factor := by
  have hh : smallMass ≤ 1*harmonicMass s.posSide := by
    rw [one_mul]
    exact s.band_mass (by decide) (by decide)
  have hl := s.tray_limit s.middlePositive hg hj hj' (by omega) hu smallMass_pos.le hh
  rw [one_mul] at hl
  exact (le_of_eq (by ring)).trans hl

lemma menu_profit : 8*firstConstant ≤ localConstant * (EG05.height s.M^2*s.menu.factor) := by
  have h₁ : smallMass^3/100 ≤ EG05.height s.M*s.menu.p.factor :=
    s.neg_limit (by decide) (by decide) (by decide) (by decide)
  have h₂ : smallMass^3/100 ≤ EG05.height s.M*s.menu.q.factor :=
    s.neg_limit (by decide) (by decide) (by decide) (by decide)
  have h₃ : smallMass^3 ≤ s.menu.r.factor :=
    s.pos_limit (by decide) (by decide) (by decide) (by decide)
  have h₄ : smallMass^3 ≤ s.menu.s.factor :=
    s.pos_limit (by decide) (by decide) (by decide) (by decide)
  have hp := smallMass_pos
  have he := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
    (mul_le_mul h₃ h₄ (by positivity) (le_trans (by positivity) h₃))
    (by positivity) (mul_nonneg (le_trans (by positivity) h₁) (le_trans (by positivity) h₂))
  unfold firstConstant Menu.factor
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left he localConstant_pos.le).trans_eq (by ring))

end EG05.Site
end
