import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Concrete

namespace Packet.Cuspidal
open GlobalEis Function Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {G I : Type} {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  {lift : I → G → G} {tw : Family G} {J : G → Type} {move : ∀ g, J g → G}

structure Data (h : G → ℤ) (w : G → ℂ) (U : Bool → Submodule ℂ (G → ℂ))
    (lift : I → G → G) (tw : Family G) (move : ∀ g, J g → G) : Prop where
  fac : ∀ f g, tw f 0 g = w g * f g
  hw : ∀ g, w g ≠ 0
  sm : ∀ e f, f ∈ U e → summableSlices h lift tw f
  low : ∀ e f, f ∈ U e → lower h lift tw f
  fin : ∀ g, Finite (J g)

namespace Data
variable (A : Data h w U lift tw move)
include A

lemma slice_eq {e : Bool} {f : G → ℂ} (hf : f ∈ U e) (n : ℤ) (g : G) :
    HasSum (fun i => w (lift i g) * (p h U f n).val (lift i g)) (coeffAt h lift tw f g n) := by
  let S := (fun i => h (lift i g)) ⁻¹' ({n} : Set ℤ)
  let F := fun i => tw f 0 (lift i g)
  have hs : Summable (S.indicator F) := summable_subtype_iff_indicator.mp (A.sm e f hf g n)
  change HasSum _ (∑' i : S, F i.val)
  rw [tsum_subtype S F]
  apply hs.hasSum.congr_fun
  intro i
  simp only [Set.indicator,S,F,Set.mem_preimage,Set.mem_singleton_iff,A.fac,p_val hf,strip,mul_ite,mul_zero]

lemma sum (g : G) : ∀ x : space h U, Summable (fun i => w (lift i g) * x.val (lift i g)) := by
  apply induction
  · simp
  · intro x y hx hy
    simpa only [Submodule.coe_add,Pi.add_apply,mul_add] using hx.add hy
  · intro c x hx
    simpa only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_left_comm c] using hx.mul_left c
  · exact fun _ _ hf n => (A.slice_eq hf n g).summable

def E : space h U →ₗ[ℂ] (G → ℂ) where
  toFun x g := ∑' i, w (lift i g) * x.val (lift i g)
  map_add' := by
    intro x y
    funext g
    simp only [Pi.add_apply,Submodule.coe_add,mul_add]
    exact (A.sum g x).tsum_add (A.sum g y)
  map_smul' := by
    intro c x
    funext g
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      mul_left_comm _ c,tsum_mul_left]

def M : space h U →ₗ[ℂ] (G → ℂ) where
  toFun x g := (w g)⁻¹ * mean (fun j => A.E x (move g j)) - x.val g
  map_add' := by
    intro x y
    funext g
    have := A.fin g
    let := Fintype.ofFinite (J g)
    simp only [map_add,Submodule.coe_add,Pi.add_apply,mean,tsum_fintype,Finset.sum_add_distrib,mul_add]
    ring
  map_smul' := by
    intro c x
    funext g
    simp only [map_smul,RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul,mean,tsum_mul_left]
    ring

lemma E_packet {e : Bool} {f : G → ℂ} (hf : f ∈ U e) (n : ℤ) (g : G) :
    A.E (p h U f n) g = coeffAt h lift tw f g n := (A.slice_eq hf n g).tsum_eq

lemma decomposition (x : space h U) (g : G) :
    mean (fun j => A.E x (move g j)) = w g * (x.val g + A.M x g) := by
  change _ = w g * (x.val g + ((w g)⁻¹ * _ - x.val g))
  rw [add_sub_cancel, mul_inv_cancel_left₀ (A.hw g)]

lemma tail_E (s : Scale h U) (g : G) : ∀ x : space h U, ∀ᶠ i in atBot, A.E (s.t i x) g = 0 := by
  apply induction
  · simp
  · intro x y hx hy
    filter_upwards [hx,hy] with i hi hj
    rw [map_add,map_add,Pi.add_apply,hi,hj,add_zero]
  · intro c x hx
    filter_upwards [hx] with i hi
    rw [map_smul,map_smul,Pi.smul_apply,hi,smul_zero]
  intro e f hf n
  obtain ⟨b,hb⟩ := A.low e f hf g
  filter_upwards [eventually_le_atBot (min 0 (b-n-1))] with i hi
  have hi' : (s.d : ℤ)*i ≤ i := by
    simpa using (mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ s.d by exact_mod_cast s.hd)
      (by omega : i ≤ 0))
  have z := A.E_packet hf (n+s.d*i) g
  rw [s.periodic hf,map_smul,Pi.smul_apply,smul_eq_mul,hb _ (by omega)] at z
  exact (mul_eq_zero.mp z).resolve_left (zpow_ne_zero _ (s.ha e))

end Data
end
end Packet.Cuspidal