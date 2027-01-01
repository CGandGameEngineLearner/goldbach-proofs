import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Dilation
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Incomplete
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Orbits

namespace GlobalSeries
open AdelicHN IsDedekindDomain
open scoped Classical
noncomputable section
variable {A : Type} [CommRing A] {m n r : ℕ}

lemma central_commute (z : Aˣ) (g : H n A) : central n z * g = g * central n z := by
  apply Units.ext
  change Matrix.diagonal (fun _ => z.val) * g.val = g.val * Matrix.diagonal (fun _ => z.val)
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]

lemma central_pair (m : ℕ) (z : Aˣ) : central (m+m) z = pair (central m z) (central m z) := by
  apply Units.ext
  rw [central_eq]
  simp only [ite_self]
  rfl

lemma radical_det {x : H n A} (hx : x ∈ radical A n r) : x.val.det = 1 := by
  obtain ⟨X,hX,rfl⟩ := (le_of_eq radical_eq : radical A n r ≤ transGroup A n r) hx
  change (1+X).det = 1
  have ht : (1+X).IsUpperTriangular := by
    intro i j e
    change j.val < i.val at e
    rw [Matrix.add_apply,Matrix.one_apply_ne (by omega),hX _ _ (by omega),add_zero]
  rw [Matrix.det_of_isUpperTriangular ht]
  exact Finset.prod_eq_one fun i _ => by rw [Matrix.add_apply,Matrix.one_apply_eq,hX _ _ (by omega),add_zero]

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)]
  {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {h : Big m (Adele R S F) → ℤ}

lemma coordinates.rad (hc : coordinates v w h) {u : Big m (Adele R S F)}
    (hu : u ∈ radical (Adele R S F) (m+m) m) (g : Big m (Adele R S F)) :
    h (u*g) = h g := by
  obtain ⟨a,b,x,hx,k,hk,e,eh⟩ := hc g
  have hz := radical_normal _ (Subgroup.inv_mem _ (levi_le (pair_mem a b))) _ hu
  rw [inv_inv] at hz
  rw [eh,e,show u*(pair a b*x*k) = pair a b*((((pair a b)⁻¹*u)*pair a b)*x)*k by group]
  exact hc.value a b (Subgroup.mul_mem _ hz hx) hk

lemma coordinates.para [Nontrivial (Adele R S F)] (hc : coordinates v w h)
    (hp : ProductFormula v w F) {u : Big m (Adele R S F)}
    (hu : u ∈ Para m _ ⊓ rationals (AdelicHN.diag (F := F) R S) (m+m)) (g : Big m (Adele R S F)) :
    h (u*g) = h g := by
  obtain ⟨a,b,x,⟨c,rfl⟩,⟨d,rfl⟩,hx,rfl⟩ := rational_para hu
  rw [mul_assoc,hc.act,hc.rad hx,volume_rat _ _ hp,volume_rat _ _ hp,sub_zero,add_zero]

lemma coordinates.scalar (hc : coordinates v w h) (z : (Adele R S F)ˣ) (g : Big m (Adele R S F)) :
    h (central (m+m) z*g) = h g := by
  rw [central_pair,hc.act,sub_self,add_zero]

omit [Finite (HeightOneSpectrum S)] in
lemma volume_unipotent (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ)
    {u : H n (Adele R S F)} (hu : u ∈ radical (Adele R S F) n r) :
    volumeDeg v w u = 0 := by
  simp [volumeDeg,ldFin,ldInf,logDet,radical_det hu]

lemma coordinates.small (hc : coordinates v w h) {s : Bool} (hr : r < m)
    {u : Big m (Adele R S F)} (hu : u ∈ smallRad (Adele R S F) m r s)
    (g : Big m (Adele R S F)) : h (u*g) = h g := by
  rw [smallRad_map m r s hr] at hu
  obtain ⟨x,hx,rfl⟩ := hu
  have hz : volumeDeg v w (1 : H m (Adele R S F)) = 0 := volume_unit _ _ (Subgroup.one_mem _)
  cases s
  · change h (pair x 1 * g) = h g
    rw [hc.act,volume_unipotent _ _ hx,hz,sub_zero,add_zero]
  · change h (pair 1 x * g) = h g
    rw [hc.act,volume_unipotent _ _ hx,hz,sub_zero,add_zero]

end
end GlobalSeries

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN
open scoped Classical
noncomputable section
variable {G : Type} {h : G → ℤ} {U : Bool → Submodule ℂ (G → ℂ)}

lemma covariant {a b : G} {z : ℂ} (hh : h a = h b)
    (hf : ∀ e f, f ∈ U e → f a = z * f b) :
    ∀ x : space h U, x.val a = z * x.val b := by
  apply induction
  · simp
  · intro x y hx hy
    simp only [Submodule.coe_add,Pi.add_apply,hx,hy,mul_add]
  · intro c x hx
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,hx,mul_left_comm c]
  intro e f he n
  rw [p_val he,strip,strip,hh,hf _ _ he,mul_ite,mul_zero]

lemma invariant {a b : G} (hh : h a = h b)
    (hf : ∀ e f, f ∈ U e → f a = f b) : ∀ x : space h U, x.val a = x.val b := by
  simpa only [one_mul] using covariant (U := U) (z := 1) hh (by simpa only [one_mul] using hf)

end
end Packet.Cuspidal