import Conjectures.Goldbach.PoleLong.PrimeStrip
import Conjectures.Goldbach.PoleLong.RadialBlocks

/-! Actual nonzero samples in every reduced class, on a common part of a
block, and enough such samples for unrestricted interpolation. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Filter
open scoped Classical

def liftClass (a : Fin 30) : Fin 60 :=
  if a.val%4 = 1 then ⟨a.val,by omega⟩ else ⟨a.val+30,by omega⟩

theorem lift_spec : ∀ a : Fin 30, a.val.Coprime 30 →
    (liftClass a).val.Coprime 60 ∧ (liftClass a).val%30=a.val ∧ (liftClass a).val%4=1 :=
  by decide

def samples (Y : ℕ) (a : Fin 30) := strip Y (liftClass a)

theorem sample_info {Y p : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (hp : p ∈ samples Y a) :
    Y/3 < p ∧ p ≤ 5*Y/12 ∧ p.Prime ∧ p%30=a.val ∧ p%4=1 := by
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  obtain ⟨_,h₁,h₂⟩ := lift_spec a ha
  exact ⟨hl,hu,hpr,by omega,by omega⟩

theorem in_core {X Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (h : 2*Y ≤ 3*X) :
    samples Y a ⊆ Radial.core X Y a := by
  intro p hp
  obtain ⟨hl,hu,pr,he,_⟩ := sample_info ha hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr⟩,he⟩

theorem in_left {n p : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (hp : p ∈ samples n a) :
    p ∈ cls (central n) a ∧ 2*p < n := by
  obtain ⟨hl,hu,pr,he,_⟩ := sample_info ha hp
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr⟩,he⟩,by omega⟩

theorem sample_nonzero {n p : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (hp : p ∈ samples n a) :
    coeffTau p ≡ 2 [ZMOD 4] ∧ value p ≠ 0 := by
  obtain ⟨_,_,pr,_,hr⟩ := sample_info ha hp
  have h₁ := pr.pos
  exact ⟨prime_mod_four pr hr,div_ne_zero (by exact_mod_cast prime_nonzero pr hr) (by positivity)⟩

theorem abs_inj {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Set.InjOn (fun p => |value p|) (samples n a) := by
  intro p hp q hq he
  change |value p| = |value q| at he
  obtain ⟨_,_,pr,_,hr⟩ := sample_info ha hp
  obtain ⟨_,_,qr,_,hs⟩ := sample_info ha hq
  exact prime_square_injective pr qr (prime_nonzero pr hr) (prime_nonzero qr hs)
    (by rw [← sq_abs,he,sq_abs])

theorem sample_inj {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Set.InjOn value (samples n a) :=
  fun _ hp _ hq he => abs_inj ha hp hq (congrArg abs he)

theorem sample_lower : ∀ᶠ Y : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    (Y:ℝ)^(1/2:ℝ) ≤ (samples Y a).card ∧
    (Y:ℝ) ≤ 512 * (samples Y a).card * Real.log Y := by
  filter_upwards [strip_lower] with Y hy
  exact fun a ha => hy (liftClass a) (lift_spec a ha).1

theorem common_samples : ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2*Y ≤ 3*X →
    ∀ a : Fin 30, a.val.Coprime 30 →
      ∃ S ⊆ Radial.core X Y a, (∀ p ∈ S, coeffTau p ≡ 2 [ZMOD 4] ∧ value p ≠ 0) ∧
        Set.InjOn (fun p => |value p|) S ∧
        (Y:ℝ) ≤ 512*S.card*Real.log Y := by
  filter_upwards [sample_lower] with Y h
  exact fun _ hx a ha => ⟨samples Y a,in_core ha hx,fun _ hp => sample_nonzero ha hp,
    abs_inj ha,(h a ha).2⟩

theorem twice_degree : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    2*deg n ≤ (samples n a).card := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [sample_lower,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hs ht hl
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/4 * ‖(n:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  intro a ha
  apply Nat.cast_le (α:=ℝ) |>.mp
  unfold deg
  push_cast
  linarith [(hs a ha).1, Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
    Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

theorem sample_degree : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    deg n < (samples n a).card := by
  filter_upwards [twice_degree,sample_lower,eventually_ge_atTop 1] with n hd hs hn
  intro a ha
  have ht : 0 < (samples n a).card := by
    exact Nat.cast_pos (α:=ℝ) |>.mp ((show (0:ℝ) < (n:ℝ)^(1/2:ℝ) by positivity).trans_le (hs a ha).1)
  have := hd a ha
  omega

end HeckeShadow.Jacobi
