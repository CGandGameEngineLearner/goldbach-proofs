import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Dilation
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Incomplete

namespace GlobalSeries
open AdelicHN IsDedekindDomain Packet.Cuspidal
open scoped Classical ComplexConjugate
noncomputable section
variable {A : Type} [CommRing A] {m : ℕ}

def balanced (m : ℕ) (u : Aˣ) (i : ℤ) (g : Big m A) :=
  pair (central m (u ^ (-i))) (central m (u ^ i)) * g

lemma balanced_zero (u : Aˣ) (g : Big m A) : balanced m u 0 g = g := by
  rw [balanced,neg_zero,zpow_zero,central_one,pair_one,one_mul]

lemma balanced_add (u : Aˣ) (i j : ℤ) (g : Big m A) :
    balanced m u i (balanced m u j g) = balanced m u (i+j) g := by
  rw [balanced,balanced,balanced,← mul_assoc,pair_mul,← central_mul,← central_mul,
    ← zpow_add,← zpow_add,neg_add]

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)]
  {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {u : (Adele R S F)ˣ} {h : Big m (Adele R S F) → ℤ}

lemma balanced_height (hc : coordinates v w h) (hu : uniformScale u) (i : ℤ) (g : Big m (Adele R S F)) :
    h (balanced m u i g) = h g - 2 * delta w * m * i := by
  rw [balanced,hc.act,volume_central v w hu,volume_central v w hu]
  ring

lemma balanced_volume (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ)
    (hu : uniformScale u) (i : ℤ) (g : Big m (Adele R S F)) :
    volumeDeg v w (balanced m u i g) = volumeDeg v w g := by
  rw [balanced,volume_mul,pair_degree,volume_central v w hu,volume_central v w hu]
  ring

def balancedScale (hc : coordinates v w h) (hu : uniformScale u)
    (hd : 0 < delta w) (hm : 1 ≤ m)
    (U : Bool → Submodule ℂ (Big m (Adele R S F) → ℂ)) (χ : Bool → (Adele R S F)ˣ →* ℂˣ)
    (hχ : ∀ e, ‖(χ e u : ℂ)‖ = 1)
    (cov : ∀ e f, f ∈ U e → ∀ z t g, f (pair (central m z) (central m t) * g) =
      (χ e z : ℂ) * (χ (!e) t : ℂ) * f g) :
    Scale h U where
  d := (2 * delta w * m).toNat
  hd := by
    have hp : 0 < delta w * m := mul_pos hd (by exact_mod_cast hm)
    rw [mul_assoc]
    omega
  a e := (χ e u : ℂ) * (χ (!e) u : ℂ)⁻¹
  ha e := mul_ne_zero (χ e u).ne_zero (inv_ne_zero (χ (!e) u).ne_zero)
  unit e := eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul',norm_mul,norm_inv,hχ,hχ]; simp)
  act := balanced m u
  zero := balanced_zero u
  plus := balanced_add u
  height i g := by
    rw [balanced_height hc hu,Int.toNat_of_nonneg (mul_nonneg (mul_nonneg (by decide) hd.le)
      (Int.natCast_nonneg m))]
  phase e f hf i g := by
    rw [balanced,cov _ _ hf,map_zpow,map_zpow,Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,
      zpow_neg,mul_zpow,inv_zpow,mul_inv,inv_inv]
end
end GlobalSeries

namespace Packet.Cuspidal
open GlobalEis Function Filter
open scoped Classical ComplexConjugate
noncomputable section
variable {G I : Type} {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  {lift : I → G → G} {tw : Family G} {J : G → Type} {move : ∀ g, J g → G}

def Reflects (A : Data h w U lift tw move) :=
  ∀ e f, f ∈ U e → ∀ i : ℤ, (fun g => A.M (p h U f (i - h g)) g) ∈ U (!e)

lemma Reflects.reversal {A : Data h w U lift tw move} (r : Reflects A)
    (s : Scale h U) (hs : ∀ e, s.a (!e) = (s.a e)⁻¹) (i : ℤ) (g : G) :
    ∀ x : space h U, A.M (s.t i x) g = A.M x (s.act (-i) g) := by
  apply induction
  · simp
  · intro x y hx hy
    simp only [map_add,Pi.add_apply,hx,hy]
  · intro c x hx
    simp only [map_smul,Pi.smul_apply,hx]
  intro e f hf n
  have k := s.phase _ _ (r e f hf (n+s.d*i+h g)) (-i) g
  rw [s.height,show n + (s.d : ℤ)*i+h g - (h g - s.d*(-i)) = n by ring, add_sub_cancel_right,
    s.periodic hf,map_smul,Pi.smul_apply,smul_eq_mul,hs,
    zpow_neg,inv_zpow,inv_inv,inv_mul_cancel_left₀ (zpow_ne_zero _ (s.ha e))] at k
  exact k.symm

end
end Packet.Cuspidal
