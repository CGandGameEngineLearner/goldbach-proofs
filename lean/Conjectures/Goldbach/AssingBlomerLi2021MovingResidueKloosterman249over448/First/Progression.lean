import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Elementary
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Reciprocity
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Separation
-- SPDX-License-Identifier: Apache-2.0

/-! ### ShiftCRT -/

/-! A choice of CRT lifts for Poisson summation on d ≡ v mod k. -/

noncomputable section
namespace MovingPlane.Progression
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

variable {k q v d r : ℕ} [NeZero q] [NeZero k]

def mix (y : ZMod k) (x : (ZMod q)ˣ) : ℕ := k*(x:ZMod q).val + q*y.val

lemma mix_left {y : ZMod k} (hy : (q:ZMod k)*y=v) (x : (ZMod q)ˣ) :
    ((mix y x:ℕ):ZMod k) = v := by simp [mix,hy]

lemma mix_right (y : ZMod k) (x : (ZMod q)ˣ) :
    ((mix y x:ℕ):ZMod q) = (k:ZMod q)*(x:ZMod q) := by simp [mix]

lemma mix_congr (hk : k.Coprime q) {y : ZMod k} (hy : (q:ZMod k)*y=v) (x : (ZMod q)ˣ) :
    (d:ℤ) ≡ (mix y x:ℤ) [ZMOD (↑(k*q:ℕ):ℤ)] ↔
      d % k=v % k ∧ (d:ZMod q) = (k:ZMod q)*(x:ZMod q) := by
  rw [Int.natCast_modEq_iff,←Nat.modEq_and_modEq_iff_modEq_mul hk,
    ←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff,mix_left hy,mix_right,
    ZMod.natCast_eq_natCast_iff]
  rfl

def spin (y : ZMod k) (j : ℤ) := ZMod.stdAddChar ((j:ZMod k)*y)
lemma spin_norm (y : ZMod k) (j : ℤ) : ‖spin y j‖ = 1 := char_norm _
@[simp] lemma spin_zero (y : ZMod k) : spin y 0 = 1 := by simp [spin]

lemma mix_phase (y : ZMod k) (x : (ZMod q)ˣ) (j : ℤ) :
    crossCuspExp (↑((↑(mix y x):ℤ)*j)/(↑(k*q:ℕ):ℝ)) =
      spin y j * ZMod.stdAddChar ((j:ZMod q)*(x:ZMod q)) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have he : ↑((↑(mix y x):ℤ)*j)/(↑(k*q:ℕ):ℝ) =
      (↑(j*y.val:ℤ):ℝ)/k + (↑(j*(x:ZMod q).val:ℤ):ℝ)/q := by
    unfold mix
    push_cast
    field_simp
    ring
  change osc _ = _
  rw [he,osc_add,osc_mod,osc_mod,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,spin]

omit [NeZero k] in
lemma inv_id (hk : (k*r).Coprime q) (x : (ZMod q)ˣ)
    (hx : (d:ZMod q)=(k:ZMod q)*(x:ZMod q)) (u : ℤ) :
    MovingKloosterman.osc u q r d =
      ZMod.stdAddChar (((u:ZMod q)*(↑(k*r:ℕ):ZMod q)⁻¹)*(↑x⁻¹:ZMod q)) := by
  have he : (↑(r*d:ℕ):ZMod q) = (ZMod.unitOfCoprime (k*r) hk : ZMod q) * (x:ZMod q) := by
    rw [ZMod.coe_unitOfCoprime,Nat.cast_mul,Nat.cast_mul,hx]
    ring
  have hr : (r*d).Coprime q := (ZMod.isUnit_iff_coprime ..).mp
    (he.symm ▸ (ZMod.unitOfCoprime (k*r) hk * x).isUnit)
  have hu : ZMod.unitOfCoprime (r*d) hr = ZMod.unitOfCoprime (k*r) hk * x :=
    Units.ext (by rw [ZMod.coe_unitOfCoprime]; exact he)
  change WattEnergy.osc u q r d = _
  rw [WattSum.osc_char hr,hu,mul_inv_rev,Units.val_mul]
  simp only [←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]
  congr 1
  ring

end MovingPlane.Progression
end

/-! ### ShiftGroup -/

/-! Partition the progression into the invertible classes used by the trace. -/

noncomputable section
namespace MovingPlane.Progression
open MovingKloosterman Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

variable {k q v d r : ℕ} [NeZero q] [NeZero k] {D : ℝ}

omit [NeZero k] [NeZero q] in
def unitIndex (hk : k.Coprime q) (d : ℕ) : (ZMod q)ˣ :=
  if h : d.Coprime q then (ZMod.unitOfCoprime k hk)⁻¹ * ZMod.unitOfCoprime d h else 1

omit [NeZero k] [NeZero q] in
lemma unitIndex_iff (hk : k.Coprime q) (d : ℕ) (x : (ZMod q)ˣ) :
    d.Coprime q ∧ unitIndex hk d=x ↔ (d:ZMod q)=(k:ZMod q)*(x:ZMod q) := by
  constructor
  · rintro ⟨hd,rfl⟩
    rw [unitIndex,dite_eq_left hd,←ZMod.coe_unitOfCoprime k hk,←Units.val_mul,
      mul_inv_cancel_left,ZMod.coe_unitOfCoprime]
  intro h
  have ht : IsUnit (k:ZMod q) := (ZMod.isUnit_iff_coprime ..).mpr hk
  have hd := (ZMod.isUnit_iff_coprime d q).mp (h.symm ▸ (ht.mul x.isUnit))
  refine ⟨hd,?_⟩
  rw [unitIndex,dite_eq_left hd,inv_mul_eq_iff_eq_mul]
  exact Units.ext (by rw [Units.val_mul,ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,h])

def lattice (D : ℝ) (y : ZMod k) (x : (ZMod q)ˣ) :=
  (Icc 1 ⌈3*D⌉₊).filter (fun d : ℕ => (d:ℤ) ≡ (mix y x:ℤ) [ZMOD (↑(k*q:ℕ):ℤ)])

def support (D : ℝ) (k v q : ℕ) :=
  (Icc 1 ⌈3*D⌉₊).filter (fun d : ℕ => d % k=v % k ∧ d.Coprime q)

lemma support_eq (hk : k.Coprime q) {y : ZMod k} (hy : (q:ZMod k)*y=v)
    (D : ℝ) (x : (ZMod q)ˣ) :
    (support D k v q).filter (fun d => unitIndex hk d = x) = lattice D y x := by
  ext d
  simp only [support,lattice,mem_filter,mix_congr hk hy,←unitIndex_iff hk,and_assoc]

omit [NeZero q] [NeZero k] in
lemma line_extend (hr : (k*r).Coprime q) (hD : 0 < D)
    (v : ℕ) (u : ℤ) (g : ℝ → ℂ) (hf : ∀ x, 2*D < x → g x = 0) :
    lineSum q k v r u D g =
    ∑ d ∈ support D k v q, g d * MovingKloosterman.osc u q r d := by
  have he : (lineSum q k v r u D g) =
      ∑ d ∈ (residue k v D).filter (fun d => d.Coprime q),
        g d * MovingKloosterman.osc u q r d := by
    rw [lineSum,sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp only [Nat.coprime_mul_iff_left,and_iff_right (Nat.coprime_mul_iff_left.mp hr)]
  rw [he]
  have hc : ⌊2*D⌋₊ ≤ ⌈3*D⌉₊ := (Nat.floor_mono (by linarith : 2*D ≤ 3*D)).trans (Nat.floor_le_ceil _)
  apply sum_subset
  · intro d hd
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    obtain ⟨hi,hv⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hc hi,hv,hd'⟩
  intro d hd hh
  obtain ⟨hi,hv,hd'⟩ := mem_filter.mp hd
  have hl : 2*D < d := lt_of_not_ge fun he => hh (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,Nat.le_floor he⟩,hv⟩,hd'⟩)
  rw [hf _ hl,zero_mul]

theorem line_group (hr : (k*r).Coprime q) {y : ZMod k} (hy : (q:ZMod k)*y=v)
    (hD : 0 < D) (u : ℤ) (g : ℝ → ℂ) (hf : ∀ x, 2*D < x → g x = 0) :
    lineSum q k v r u D g =
    ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (((u:ZMod q)*(↑(k*r:ℕ):ZMod q)⁻¹)*(↑x⁻¹:ZMod q)) *
      ∑ d ∈ lattice D y x, g d := by
  have hk := (Nat.coprime_mul_iff_left.mp hr).1
  rw [line_extend hr hD v u g hf,←sum_fiberwise_of_maps_to (g:=unitIndex hk)
    (t:=(univ:Finset (ZMod q)ˣ)) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [support_eq hk hy,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [inv_id hr x ((mix_congr hk hy x).mp (mem_filter.mp hd).2).2,mul_comm]

end MovingPlane.Progression
end

/-! ### ShiftPoisson -/

/-! Poisson summation on a specified progression, with coprimality at both moduli. -/

noncomputable section
namespace MovingPlane.Progression
open Finset Goldbach.Dyadic2k.HighModulus MaynardPascadi.Smooth
open scoped Classical FourierTransform SchwartzMap

variable {k q v r : ℕ} [NeZero k] {D : ℝ}

def term (D : ℝ) (q r : ℕ) (y : ZMod k) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :=
  spin y j * WattSum.harmonic (D/k) q (k*r) u f j

lemma term_sum (hD : 0 < D) (q r : ℕ) (y : ZMod k) (u : ℤ) (f : 𝓢(ℝ,ℂ)) :
    Summable (term D q r y u f) := by
  have hi : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine Summable.of_norm_bounded (WattSum.harmonic_sum (div_pos hD hi) q (k*r) u f).norm
    fun j => ?_
  rw [term,norm_mul,spin_norm,one_mul]

lemma term_eq [NeZero q] (h : (k*r).Coprime q) (y : ZMod k) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :
    term D q r y u f j =
      spin y j * (((D/k/q:ℝ):ℂ) * (𝓕 (f:ℝ → ℂ) ((j:ℝ)*(D/k)/q) * kl (k*r) q j u)) := by
  rw [term,WattSum.harmonic_of_coprime h,kl_eq,←ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime,
    mul_comm (↑(k*r:ℕ):ZMod q)⁻¹]

lemma term_zero (h : ¬ (k*r).Coprime q) (y : ZMod k) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :
    term D q r y u f j = 0 := by simp only [term,WattSum.harmonic,h,false_and,dite_false,mul_zero]

variable [NeZero q]

def piece (D : ℝ) (y : ZMod k) (b : ZMod q) (f : 𝓢(ℝ,ℂ)) (x : (ZMod q)ˣ) (j : ℤ) :=
  ZMod.stdAddChar (b*(↑x⁻¹:ZMod q)) * (((D/k/q:ℝ):ℂ) *
    (𝓕 (f:ℝ → ℂ) ((j:ℝ)*(D/k)/q) * (spin y j * ZMod.stdAddChar ((j:ZMod q)*(x:ZMod q)))))

lemma piece_sum (hD : 0 < D) (y : ZMod k) (b : ZMod q) (f : 𝓢(ℝ,ℂ)) (x : (ZMod q)ˣ) :
    Summable (piece D y b f x) := by
  have hi : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hp : 0 < (q:ℝ)/(D/k) := div_pos (Nat.cast_pos.mpr (NeZero.pos _)) (div_pos hD hi)
  refine Summable.of_norm_bounded (summable_schwartz_fourier_scaled f hp).norm fun j => ?_
  rw [piece,norm_mul,char_norm,one_mul,norm_mul,norm_mul,norm_mul,spin_norm,char_norm,
    one_mul,mul_one,inv_div,div_div_eq_mul_div,norm_mul]

lemma piece_total (hD : 0 < D) (y : ZMod k) (b : ZMod q) (f : 𝓢(ℝ,ℂ))
    (hf : ∀ t, t ∉ Set.Icc (1/2:ℝ) (5/2) → f t = 0) (x : (ZMod q)ˣ) :
    ZMod.stdAddChar (b*(↑x⁻¹:ZMod q)) * (∑ d ∈ lattice D y x, f (d/D)) =
    ∑' j : ℤ, piece D y b f x j := by
  rw [lattice,poisson_Icc_modEq f hf hD (Nat.mul_pos (NeZero.pos k) (NeZero.pos q))
    (le_refl ⌈3*D⌉₊) (mix y x:ℤ),←tsum_mul_left,←tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [piece,mix_phase,Nat.cast_mul,←div_div,←div_div,mul_div_assoc]

lemma piece_unit (h : (k*r).Coprime q) (y : ZMod k) (u : ℤ) (f : 𝓢(ℝ,ℂ)) (j : ℤ) :
    (∑ x : (ZMod q)ˣ, piece D y ((u:ZMod q)*(↑(k*r:ℕ):ZMod q)⁻¹) f x j) =
    term D q r y u f j := by
  rw [term_eq h,kl_eq,kloostermanSum,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [piece,AddChar.map_add_eq_mul]
  ring

theorem poisson (hD : 0 < D) {y : ZMod k} (hy : k.Coprime q → (q:ZMod k)*y=v)
    (r : ℕ) (u : ℤ) (f : 𝓢(ℝ,ℂ))
    (hf : ∀ t, t ∉ Set.Icc (1/2:ℝ) (5/2) → f t = 0) (hg : ∀ t, 2 < t → f t=0) :
    MovingKloosterman.lineSum q k v r u D (fun t => f (t/D)) =
      ∑' j : ℤ, term D q r y u f j := by
  by_cases hr : (k*r).Coprime q
  · let b := (u:ZMod q)*(↑(k*r:ℕ):ZMod q)⁻¹
    rw [line_group hr (hy (Nat.coprime_mul_iff_left.mp hr).1) hD _ _
      (fun t ht => hg _ ((lt_div_iff₀ hD).mpr ht))]
    calc
      _ = ∑ x : (ZMod q)ˣ, ∑' j : ℤ, piece D y b f x j :=
          sum_congr rfl fun x _ => piece_total hD y b f hf x
      _ = ∑' j : ℤ, ∑ x : (ZMod q)ˣ, piece D y b f x j :=
          (Summable.tsum_finsetSum (fun x _ => piece_sum hD y b f x)).symm
      _ = _ := tsum_congr fun j => piece_unit hr y u f j
  · have ht : ∀ d, ¬(k*r*d).Coprime q := fun d h => hr (Nat.coprime_mul_iff_left.mp h).1
    simp only [MovingKloosterman.lineSum,ht,ite_false,sum_const_zero,term_zero hr,tsum_zero]

end MovingPlane.Progression
end
