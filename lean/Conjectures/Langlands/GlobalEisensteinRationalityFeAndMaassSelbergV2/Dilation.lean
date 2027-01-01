import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Concrete

namespace GlobalSeries
open AdelicHN IsDedekindDomain Packet.Cuspidal
open scoped Classical ComplexConjugate
noncomputable section
variable {A : Type} [CommRing A] {m : ℕ}

lemma central_one (m : ℕ) : central m (1 : Aˣ) = 1 := Units.ext Matrix.diagonal_one

lemma central_mul (m : ℕ) (a b : Aˣ) : central m (a*b) = central m a * central m b :=
  (torus_mul _ _).symm

def dilation (m : ℕ) (u : Aˣ) (i : ℤ) (g : Big m A) :=
  pair (central m (u ^ (-i))) 1 * g

lemma dilation_zero (u : Aˣ) (g : Big m A) : dilation m u 0 g = g := by
  rw [dilation,neg_zero,zpow_zero,central_one,pair_one,one_mul]

lemma dilation_add (u : Aˣ) (i j : ℤ) (g : Big m A) :
    dilation m u i (dilation m u j g) = dilation m u (i+j) g := by
  rw [dilation,dilation,dilation,← mul_assoc,pair_mul,one_mul,← central_mul,← zpow_add,neg_add]

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)]
  {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {u : (Adele R S F)ˣ} {h : Big m (Adele R S F) → ℤ}

lemma volume_central (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ)
    (hu : uniformScale u) (m : ℕ) (i : ℤ) :
    volumeDeg v w (central m (u ^ i)) = -(delta w * m * i) := by
  change volumeDeg v w (scaleDiag u (fun _ : Fin m => i)) = _
  rw [volume_scale _ _ hu,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

lemma dilation_height (hc : coordinates v w h) (hu : uniformScale u) (i : ℤ) (g : Big m (Adele R S F)) :
    h (dilation m u i g) = h g - delta w * m * i := by
  rw [dilation,hc.act,volume_central v w hu,volume_unit _ _ (Subgroup.one_mem _)]
  ring

def dilations (hc : coordinates v w h) (hu : uniformScale u)
    (hd : 0 < delta w) (hm : 1 ≤ m)
    (U : Bool → Submodule ℂ (Big m (Adele R S F) → ℂ)) (χ : Bool → (Adele R S F)ˣ →* ℂˣ)
    (hχ : ∀ e, ‖(χ e u : ℂ)‖ = 1)
    (cov : ∀ e f, f ∈ U e → ∀ z g, f (pair (central m z) 1 * g) = (χ e z : ℂ) * f g) :
    Scale h U where
  d := (delta w * m).toNat
  hd := by
    have hp : 0 < delta w * m := mul_pos hd (by exact_mod_cast hm)
    omega
  a e := χ e u
  ha e := (χ e u).ne_zero
  unit e := eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul',hχ]; simp)
  act := dilation m u
  zero := dilation_zero u
  plus := dilation_add u
  height i g := by
    rw [dilation_height hc hu,Int.toNat_of_nonneg (mul_nonneg hd.le (Int.natCast_nonneg m))]
  phase e f hf i g := by
    rw [dilation,cov _ _ hf,map_zpow,Units.val_zpow_eq_zpow_val,zpow_neg]
end
end GlobalSeries