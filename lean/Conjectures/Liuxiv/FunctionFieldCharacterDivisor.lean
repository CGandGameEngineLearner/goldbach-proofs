import Conjectures.Liuxiv.FunctionFieldRationalDivisors
import Conjectures.Liuxiv.FunctionFieldAdeleDuality
import Conjectures.Liuxiv.FunctionFieldAdeleFourier

/-!
# The divisor of an additive adelic character

Liu, 2612.0205v1, p. 62. A nontrivial locally constant character trivial
on the principal adeles kills a largest divisor box. Its local conductors
are precisely the inverse fractional ideals specified by that divisor.
No differential, parity of orders or self-duality of a local field is
assumed. The global bound uses rational dilates and finite Fourier duality.
-/

noncomputable section
namespace Liuxiv.FunctionFieldCharacterDivisor

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction FunctionFieldIdeleDegree
open FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality FunctionFieldRationalDivisors
open FunctionFieldIdeleDivisor FunctionFieldAdeleDuality FunctionFieldAdeleFourier
open PrincipalAdeleDiscreteness Filter Topology

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def kills : Prop := ∀ x ∈ box h D, χ x = 1

def conductor : Prop := ∀ E, kills h χ E ↔ E ≤ D

theorem kills_mono (hDE : D ≤ E) (he : kills h χ E) : kills h χ D :=
  fun x hx => he x (box_mono h D E hDE hx)

theorem kills_exists (hc : IsLocallyConstant χ) : ∃ B, kills h χ B := by
  obtain ⟨B,_,hB⟩ := (box_nhds_iff h _).mp
    ((hc.isOpen_fiber 1).mem_nhds (show χ 0 = 1 from χ.map_zero_eq_one))
  exact ⟨B,fun _ hx => hB hx⟩

theorem kills_sup (hd : kills h χ D) (he : kills h χ E) : kills h χ (D ⊔ E) := by
  classical
  intro x hx
  let a : FunctionFieldAdeleRing k F :=
    ⟨fun v => if E v ≤ D v then x v else 0, by
      filter_upwards [x.property] with v hv
      split_ifs
      · exact hv
      · exact v.localIntegers.zero_mem⟩
  have ha : a ∈ box h D := by
    intro v
    change (lift h D).val v * (if E v ≤ D v then x v else 0) ∈ v.localIntegers
    split_ifs with hle
    · exact local_mono h (D ⊔ E) D v (by simp [hle]) (hx v)
    · rw [mul_zero]
      exact v.localIntegers.zero_mem
  have hb : x - a ∈ box h E := by
    intro v
    change (lift h E).val v * (x v - (if E v ≤ D v then x v else 0)) ∈ v.localIntegers
    split_ifs with hle
    · rw [sub_self,mul_zero]
      exact v.localIntegers.zero_mem
    · rw [sub_zero]
      exact local_mono h (D ⊔ E) E v (by simp [(not_le.mp hle).le]) (hx v)
  have eq := he _ hb
  rwa [AddChar.map_sub_eq_div,hd a ha,div_one] at eq

variable (hn : χ ≠ 0) (hp : principalTrivial h χ)

theorem freq_iff (a : F) :
    frequency h χ hp a ∈ frequencies h D ↔
      ∀ x ∈ box h D, χ (diagonalEmbedding h a * x) = 1 := by
  rw [mem_frequencies]
  constructor
  · exact fun hφ x hx => hφ _ ⟨x,hx,rfl⟩
  · rintro hf _ ⟨x,hx,rfl⟩
    exact hf x hx

theorem section_freq (hd : kills h χ D) (a : space h (D - E)) :
    frequency h χ hp a.val ∈ frequencies h E := by
  rw [freq_iff]
  intro x hx
  apply orbit_box h D (D-E) χ hd a
  rwa [sub_sub_cancel]

include hn hp in
theorem card_le (hd : kills h χ D) :
    Nat.card (space h (D-E)) ≤ Nat.card (frequencies h E) := by
  have : Finite (frequencies h E) := (frequencies_finite h E).to_subtype
  let f : space h (D-E) → frequencies h E :=
    fun a => ⟨frequency h χ hp a.val,section_freq h χ D E hp hd a⟩
  exact Nat.card_le_card_of_injective f (fun _ _ hab =>
    Subtype.ext (frequency_injective h χ hn hp (congrArg Subtype.val hab)))

include hn hp in
theorem dimension_le (hd : kills h χ D) :
    (ell h (D-E) : ℤ) ≤ riemannConstant h - defect h E := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  have := space_finiteDimensional h (D-E)
  have H := card_le h χ D E hn hp hd
  rw [frequencies_card, Module.natCard_eq_pow_finrank (K := k)] at H
  have hk : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hh : ell h (D-E) ≤ (riemannConstant h - defect h E).toNat :=
    (Nat.pow_le_pow_iff_right hk).mp H
  have := defect_le h E
  omega

include hn hp in
theorem degree_bound (hd : kills h χ D) :
    weighted D ≤ 2 * riemannConstant h - 2 := by
  have he := dimension_le h χ D D hn hp hd
  rw [sub_self,ell_zero] at he
  have hi := dimension_le h χ D 0 hn hp hd
  rw [sub_zero,defect_zero] at hi
  unfold defect at he
  omega

theorem conductor_unique (hd : conductor h χ D) (he : conductor h χ E) : D = E :=
  le_antisymm ((he D).mp ((hd D).mpr le_rfl)) ((hd E).mp ((he E).mpr le_rfl))

include hn hp in
theorem exists_conductor (hc : IsLocallyConstant χ) :
    ∃! K, conductor h χ K := by
  obtain ⟨B,hb⟩ := kills_exists h χ hc
  obtain ⟨_,⟨D,hd,rfl⟩,hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E, kills h χ E ∧ weighted E = z)
    ⟨2 * riemannConstant h - 2,by
      rintro _ ⟨E,he,rfl⟩
      exact degree_bound h χ E hn hp he⟩
    ⟨_, B,hb,rfl⟩
  have hD : conductor h χ D := by
    intro E
    refine ⟨fun he => ?_,fun hle => kills_mono h χ E D hle hd⟩
    have hh := hmax _ ⟨D ⊔ E,kills_sup h χ D E hd he,rfl⟩
    by_contra hle
    have hlt : D < D ⊔ E := lt_of_le_of_ne le_sup_left fun ht => hle (ht ▸ le_sup_right)
    have hu := weighted_pos _ h (sub_pos.mpr hlt)
    rw [map_sub] at hu
    exact (not_lt.mpr hh) (sub_pos.mp hu)
  exact ⟨D,hD,fun E he => conductor_unique h χ E D he hD⟩

theorem exists_pair :
    ∃ (ψ : AddChar (FunctionFieldAdeleRing k F) ℂ) (K : GlobalFunctionFieldPlace k F →₀ ℤ),
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ ∧ conductor h ψ K := by
  obtain ⟨ψ,hψ,hp,hc⟩ := exists_character h
  obtain ⟨K,hK,_⟩ := exists_conductor h ψ hψ hp hc
  exact ⟨ψ,K,hψ,hp,hc,hK⟩

variable (v : GlobalFunctionFieldPlace k F)

def localKernel (v : GlobalFunctionFieldPlace k F) (c : v.localField) : Prop :=
  ∀ t ∈ v.localIntegers, χ (atPlace v (c*t)) = 1

theorem local_of_kills (hd : kills h χ D) (c : v.localField)
    (hc : (lift h D).val v * c ∈ v.localIntegers) : localKernel χ v c := by
  intro t ht
  apply hd
  intro w
  by_cases he : w = v
  · subst w
    rw [atPlace_same,← mul_assoc]
    exact v.localIntegers.mul_mem hc ht
  · rw [atPlace_of_ne v _ he,mul_zero]
    exact w.localIntegers.zero_mem

omit [Algebra (RatFunc k) F] in
theorem kernel_zero : localKernel χ v 0 := by
  intro t _
  have he : atPlace v (0 * t) = 0 := by
    apply RestrictedProduct.ext
    intro w
    by_cases hw : w = v
    · subst w
      rw [atPlace_same,zero_mul]
      rfl
    · exact atPlace_of_ne v _ hw
  rw [he,AddChar.map_zero_eq_one]

theorem kills_update (hd : kills h χ D) (m : ℤ)
    (he : ∀ t : v.localField,
      (lift h (D.update v m)).val v * t ∈ v.localIntegers → χ (atPlace v t) = 1) :
    kills h χ (D.update v m) := by
  classical
  intro x hx
  let y := atPlace v (x v)
  have hy : x - y ∈ box h D := by
    intro w
    change (lift h D).val w * (x w - atPlace v (x v) w) ∈ w.localIntegers
    by_cases hw : w = v
    · subst w
      rw [atPlace_same,sub_self,mul_zero]
      exact v.localIntegers.zero_mem
    · rw [atPlace_of_ne v _ hw,sub_zero]
      exact local_mono h (D.update v m) D w (by simp [Finsupp.update_apply,hw]) (hx w)
  have ha := hd _ hy
  have hb : χ y = 1 := he (x v) (hx v)
  rwa [AddChar.map_sub_eq_div,hb,div_one] at ha

theorem inverse_order (u : v.localFieldˣ) : ordAt h v u⁻¹ = -ordAt h v u := by
  have hh := ordAt_mul h v u u⁻¹
  rw [mul_inv_cancel,ordAt_one] at hh
  omega

theorem divide_integral (u : v.localFieldˣ) (t : v.localField)
    (he : E v = -ordAt h v u)
    (ht : (lift h E).val v * t ∈ v.localIntegers) :
    u.inv * t ∈ v.localIntegers := by
  by_cases hz : t = 0
  · rw [hz,mul_zero]
    exact v.localIntegers.zero_mem
  let y := Units.mk0 t hz
  apply (ordAt_nonneg_iff h v (u⁻¹ * y)).mp
  rw [ordAt_mul,inverse_order,← he]
  exact (local_bound_iff h E v y).mp ht

theorem kernel_unit (hd : conductor h χ D) (u : v.localFieldˣ) :
    localKernel χ v u.val ↔ 0 ≤ D v + ordAt h v u := by
  classical
  constructor
  · intro hu
    let E := D.update v (-ordAt h v u)
    have hE : E v = -ordAt h v u := by simp [E,Finsupp.update_apply]
    have he : kills h χ E := by
      refine kills_update h χ D v ((hd D).mpr le_rfl) _ ?_
      intro t ht
      have ht' := hu _ (divide_integral h E v u t hE ht)
      rwa [← mul_assoc,Units.val_inv,one_mul] at ht'
    have hle : E v ≤ D v := (hd E).mp he v
    omega
  · exact fun hu => local_of_kills h χ D v ((hd D).mpr le_rfl) _ ((local_bound_iff h D v u).mpr hu)

theorem local_conductor (hd : conductor h χ D) (c : v.localField) :
    localKernel χ v c ↔ (lift h D).val v * c ∈ v.localIntegers := by
  by_cases hz : c = 0
  · rw [hz,mul_zero]
    exact iff_of_true (kernel_zero χ v) v.localIntegers.zero_mem
  let u := Units.mk0 c hz
  exact (kernel_unit h χ D v hd u).trans (local_bound_iff h D v u).symm

theorem uniformizer_formula (hd : conductor h χ D) (n : ℤ) :
    localKernel χ v (uniformizerAt h v ^ n).val ↔ -D v ≤ n := by
  rw [kernel_unit h χ D v hd,ordAt_zpow,ordAt_uniformizerAt,mul_one]
  omega

theorem local_nontrivial (hd : conductor h χ D) :
    ∃ z : v.localField, χ (atPlace v z) ≠ 1 := by
  by_contra! hz
  have hu := (uniformizer_formula h χ D v hd (-D v - 1)).mp (fun _ _ => hz _)
  omega

theorem integral_iff (hd : conductor h χ D) :
    (∀ t ∈ v.localIntegers, χ (atPlace v t) = 1) ↔ 0 ≤ D v := by
  have hu := kernel_unit h χ D v hd 1
  simpa only [localKernel,Units.val_one,one_mul,ordAt_one,add_zero] using hu

theorem primitive_iff (hd : conductor h χ D) :
    (∀ c : v.localField, localKernel χ v c ↔ c ∈ v.localIntegers) ↔ D v = 0 := by
  constructor
  · intro he
    have hp := (uniformizer_formula h χ D v hd 0).mp
      ((he _).mpr (by rw [zpow_zero,Units.val_one]; exact v.localIntegers.one_mem))
    have hm := (he _).mp ((uniformizer_formula h χ D v hd (-D v)).mpr le_rfl)
    rw [← ordAt_nonneg_iff h v,ordAt_zpow,ordAt_uniformizerAt,mul_one] at hm
    omega
  · intro he c
    have hu : (lift h D).val v = 1 := by
      change (ideleGroupEquiv k F (lift h D) v).val = 1
      rw [lift_apply,he,zpow_zero,Units.val_one]
    rw [local_conductor h χ D v hd,hu,one_mul]

theorem almost_all_primitive (hd : conductor h χ D) :
    ∀ᶠ w in cofinite, ∀ c : w.localField, localKernel χ w c ↔ c ∈ w.localIntegers := by
  apply eventually_cofinite.mpr
  apply (D.support.finite_toSet).subset
  intro w hw
  exact Finsupp.mem_support_iff.mpr fun he => hw ((primitive_iff h χ D w hd).mpr he)

theorem recover_box (hd : conductor h χ D) (x : FunctionFieldAdeleRing k F) :
    x ∈ box h D ↔ ∀ w, localKernel χ w (x w) :=
  forall_congr' fun w => (local_conductor h χ D w hd (x w)).symm

theorem even_conductor (hd : conductor h χ D) (he : D = E + E) (c : v.localField) :
    localKernel χ v c ↔ ((ideleGroupEquiv k F (lift h E) v ^ 2).val) * c ∈ v.localIntegers := by
  rw [local_conductor h χ D v hd,he,lift_add,sq]
  rfl

theorem character_with_divisor :
    ∃ (ψ : AddChar (FunctionFieldAdeleRing k F) ℂ) (K : GlobalFunctionFieldPlace k F →₀ ℤ),
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ ∧ conductor h ψ K ∧
      weighted K ≤ 2 * riemannConstant h - 2 ∧
      ∀ (w : GlobalFunctionFieldPlace k F) (c : w.localField),
        localKernel ψ w c ↔ (lift h K).val w * c ∈ w.localIntegers := by
  obtain ⟨ψ,K,hψ,hp,hc,hK⟩ := exists_pair h
  exact ⟨ψ,K,hψ,hp,hc,hK,degree_bound h ψ K hψ hp ((hK K).mpr le_rfl),
    fun w => local_conductor h ψ K w hK⟩

include hn hp in
theorem recover_divisor (hc : IsLocallyConstant χ) :
    conductor h χ D ↔ ∀ (w : GlobalFunctionFieldPlace k F) (n : ℤ),
      localKernel χ w (uniformizerAt h w ^ n).val ↔ -D w ≤ n := by
  refine ⟨fun hd w => uniformizer_formula h χ D w hd,fun hd => ?_⟩
  obtain ⟨K,hK,_⟩ := exists_conductor h χ hn hp hc
  have he : D = K := by
    ext w
    have hh := fun n => (hd w n).symm.trans (uniformizer_formula h χ K w hK n)
    have hl := (hh (-D w)).mp le_rfl
    have hr := (hh (-K w)).mpr le_rfl
    omega
  rwa [he]

end Liuxiv.FunctionFieldCharacterDivisor
