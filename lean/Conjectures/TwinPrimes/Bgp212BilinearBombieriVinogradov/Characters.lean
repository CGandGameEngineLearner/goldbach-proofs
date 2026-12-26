import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingOrthogonalityBase
import Conjectures.TwinPrimes.Bgp212BilinearBombieriVinogradov.Parameters

/-! For a complex, finitely supported convolution, a character twist
factors over the two positive index ranges. In particular, no value of
either input at zero enters the product. -/
namespace TB
open Finset
open scoped Classical
noncomputable section

variable {α β : ℕ → ℂ} {A B : ℕ}

def twist (α : ℕ → ℂ) (A : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ m ∈ Icc 1 A, α m * χ (m : ZMod q)

theorem conv_support (hα : Supp α A) (hβ : Supp β B) :
    Function.support (conv α β) ⊆ ↑(Icc 1 (A*B)) := by
  intro n hn
  change conv α β n ≠ 0 at hn
  by_contra he
  apply hn
  unfold conv
  apply sum_eq_zero
  intro d hd
  have hn0 := (Nat.mem_divisors.mp hd).2
  have hdv := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  by_cases h : A < d
  · rw [hα d h,zero_mul]
  have h' : B < n / d := by
    by_contra! hl
    exact he (mem_Icc.mpr ⟨by omega,hdv ▸ Nat.mul_le_mul (le_of_not_gt h) hl⟩)
  rw [hβ _ h',mul_zero]

theorem sum_conv_on (hα : Supp α A) (hβ : Supp β B) (D : Set ℕ)
    [DecidablePred (· ∈ D)] :
    (∑ᶠ n ∈ D, conv α β n) =
    ∑ n ∈ Icc 1 (A*B), if n ∈ D then conv α β n else 0 := by
  have hf : (D ∩ Function.support (conv α β)).Finite :=
    (Icc 1 (A*B)).finite_toSet.subset (fun _ hx => conv_support hα hβ hx.2)
  rw [finsum_mem_eq_sum _ hf, ← sum_filter]
  apply sum_subset
  · intro n hn
    have h := hf.mem_toFinset.mp hn
    exact mem_filter.mpr ⟨conv_support hα hβ h.2,h.1⟩
  · intro n hn h
    by_contra he
    exact h (hf.mem_toFinset.mpr ⟨(mem_filter.mp hn).2,he⟩)

theorem twist_conv (hα : Supp α A) (hβ : Supp β B) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    twist (conv α β) (A*B) χ = twist α A χ * twist β B χ := by
  let S := (Icc 1 (A*B)).sigma (fun n => n.divisors)
  let F := fun z : (n : ℕ) × ℕ => α z.2 * β (z.1/z.2) * χ (z.1 : ZMod q)
  let G := fun p : ℕ × ℕ => (α p.1 * χ (p.1 : ZMod q)) * (β p.2 * χ (p.2 : ZMod q))
  have h₁ : twist (conv α β) (A*B) χ = ∑ z ∈ S, F z := by
    rw [sum_sigma]
    unfold twist conv
    exact sum_congr rfl fun _ _ => sum_mul _ _ _
  have h₂ : twist α A χ * twist β B χ = ∑ p ∈ (Icc 1 A) ×ˢ (Icc 1 B), G p := by
    rw [sum_product]
    unfold twist
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  have he (m n : ℕ) (hm : 1 ≤ m) : F ⟨m*n,m⟩ = G (m,n) := by
    dsimp only [F,G]
    rw [Nat.mul_div_cancel_left n hm,Nat.cast_mul,map_mul]
    ring
  rw [h₁,h₂]
  symm
  apply sum_bij_ne_zero (fun p _ _ => ⟨p.1*p.2,p.1⟩)
  · rintro ⟨m,n⟩ hp _
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    obtain ⟨hm1,hmA⟩ := mem_Icc.mp hm
    obtain ⟨hn1,hnB⟩ := mem_Icc.mp hn
    have hmn := Nat.mul_pos hm1 hn1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmn,Nat.mul_le_mul hmA hnB⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hmn.ne'⟩⟩
  · rintro ⟨m,n⟩ hp _ ⟨x,y⟩ _ _ e
    have hm : 1 ≤ m := (mem_Icc.mp (mem_product.mp hp).1).1
    have em : m = x := congrArg (fun z : (j : ℕ) × ℕ => z.2) e
    have en : m*n = x*y := congrArg Sigma.fst e
    subst x
    rw [Nat.eq_of_mul_eq_mul_left hm en]
  · rintro ⟨n,d⟩ hz hn
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    have hd : 0 < d := Nat.pos_of_mem_divisors h₂
    have hnd : d*(n/d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h₂)
    have hq' : 0 < n/d := by
      have h : 1 ≤ n := (mem_Icc.mp h₁).1
      by_contra! h'
      rw [Nat.eq_zero_of_le_zero h',Nat.mul_zero] at hnd
      omega
    have hdA : d ≤ A := by
      by_contra! h
      apply hn
      simp [F,hα d h]
    have hdB : n/d ≤ B := by
      by_contra! h
      apply hn
      simp [F,hβ _ h]
    refine ⟨(d,n/d),mem_product.mpr ⟨mem_Icc.mpr ⟨hd,hdA⟩,mem_Icc.mpr ⟨hq',hdB⟩⟩,?_,?_⟩
    · rw [←he d (n/d) hd,hnd]
      exact hn
    · dsimp only
      rw [hnd]
  · rintro ⟨m,n⟩ hp _
    exact (he m n (mem_Icc.mp (mem_product.mp hp).1).1).symm

end
end TB

/-!
Complex-weight orthogonality for both factors. The argument for removing
the principal character follows nuittk, verified module
Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingOrthogonalityBase
(commit c2d78c70c0), with the finite convolution identity proved separately.
-/
namespace TB
open Finset
open scoped Classical
noncomputable section

variable {α β : ℕ → ℂ} {A B q a : ℕ}

theorem all_twists (hα : Supp α A) (hβ : Supp β B) [NeZero q] (ha : Nat.Coprime a q) :
    ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * twist (conv α β) (A*B) χ =
    (q.totient : ℂ) * (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q]}, conv α β n) := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  rw [sum_conv_on hα hβ]
  unfold twist
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod q)
  have hre : (∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q)⁻¹ * (conv α β n * χ (n : ZMod q))) =
      conv α β n * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have he : (a : ZMod q) = (n : ZMod q) ↔ n ≡ a [MOD q] :=
    eq_comm.trans (ZMod.natCast_eq_natCast_iff n a q)
  rw [hre,horth]
  by_cases h : n ≡ a [MOD q]
  · rw [ite_eq_left (he.mpr h),ite_eq_left (show n ∈ {n : ℕ | n ≡ a [MOD q]} from h),mul_comm]
  · rw [ite_eq_right (mt he.mp h),
      ite_eq_right (show n ∉ {n : ℕ | n ≡ a [MOD q]} from h),mul_zero,mul_zero]

theorem principal_twist (hα : Supp α A) (hβ : Supp β B) [NeZero q] (ha : Nat.Coprime a q) :
    (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
       twist (conv α β) (A*B) (1 : DirichletCharacter ℂ q) =
    ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n q}, conv α β n := by
  have hu : IsUnit (a : ZMod q)⁻¹ := by
    obtain ⟨u,h⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
    rw [←h,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  rw [MulChar.one_apply hu,one_mul,sum_conv_on hα hβ]
  apply sum_congr rfl
  intro n _
  by_cases h : Nat.Coprime n q
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h),mul_one,
      ite_eq_left (show n ∈ {n : ℕ | Nat.Coprime n q} from h)]
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp h),mul_zero,
      ite_eq_right (show n ∉ {n : ℕ | Nat.Coprime n q} from h)]

theorem orth_expand (hα : Supp α A) (hβ : Supp β B) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    (q.totient : ℂ) * err (conv α β) q a =
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      χ (a : ZMod q)⁻¹ * (twist α A χ * twist β B χ) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have he : (univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) =
      univ.erase (1 : DirichletCharacter ℂ q) := by ext; simp
  simp_rw [← twist_conv hα hβ]
  rw [he, sum_erase_eq_sub (mem_univ _)]
  have : NeZero q := ⟨by omega⟩
  rw [all_twists hα hβ ha, principal_twist hα hβ ha]
  unfold err
  rw [mul_sub,← mul_assoc,mul_one_div,div_self hφ,one_mul]

theorem err_le_twists (hα : Supp α A) (hβ : Supp β B) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ‖err (conv α β) q a‖ ≤ (1 / (q.totient : ℝ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
       ‖twist α A χ‖ * ‖twist β B χ‖ := by
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [one_div,le_inv_mul_iff₀ hφ,← Complex.norm_natCast,← norm_mul,orth_expand hα hβ hq ha]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro χ _
  rw [norm_mul,norm_mul]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

theorem loss_le_twists (hα : Supp α A) (hβ : Supp β B) (hq : 1 ≤ q) :
    loss α β q ≤ (1 / (q.totient : ℝ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖twist α A χ‖ * ‖twist β B χ‖ := by
  let L := (1 / (q.totient : ℝ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖twist α A χ‖ * ‖twist β B χ‖
  have hL : 0 ≤ L := by unfold L; positivity
  unfold loss
  change _ ≤ ((⟨L,hL⟩ : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro a ha
  apply NNReal.coe_le_coe.mp
  exact err_le_twists hα hβ hq (a := a) (mem_filter.mp ha).2

end
end TB

/-!
Conductor regrouping for two arbitrary complex sequences. We use
nuittk's verified ChenMovingOrthogonalityBase, commit c2d78c70c0.
The character mask and the injection into pairs of moduli below adapt
its char_apply_eq_primitive_mask and convAPError_sum_le_primitive.
-/
namespace TB
open Finset
open scoped Classical
noncomputable section

theorem twist_eq_mask (α : ℕ → ℂ) (A : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twist α A χ = mask α A (q / χ.conductor) χ.primitiveCharacter := by
  refine sum_congr rfl fun n _ => ?_
  have hm : χ.conductor * (q / χ.conductor) = q :=
    Nat.mul_div_cancel' χ.conductor_dvd_level
  by_cases h : Nat.Coprime n q
  · have ht : Nat.Coprime n (q / χ.conductor) :=
      (Nat.coprime_mul_iff_right.mp (hm.symm ▸ h : Nat.Coprime n
        (χ.conductor * (q / χ.conductor)))).2
    rw [ite_eq_left ht]
    congr 1
    simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime h.isCoprime).symm
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp h),mul_zero]
    split
    · rename_i ht
      have hr : ¬Nat.Coprime n χ.conductor := by
        intro hc
        exact h (hm ▸ Nat.coprime_mul_iff_right.mpr ⟨hc,ht⟩)
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n χ.conductor).mp hr),mul_zero]
    · rfl

namespace Induction
abbrev Level := (q : ℕ) × DirichletCharacter ℂ q
abbrev Pair := (p : ℕ × ℕ) × DirichletCharacter ℂ p.2

def levels (Q : ℕ) : Finset Level := (Icc 1 Q).sigma fun q =>
  (univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)

def pairs (Q : ℕ) : Finset Pair :=
  ((Icc 1 Q) ×ˢ (Icc 1 Q)).sigma fun p => primitive p.2

def splitLevel (x : Level) : Pair :=
  ⟨(x.1 / x.2.conductor,x.2.conductor),x.2.primitiveCharacter⟩

def restore (q : ℕ) (x : Pair) : DirichletCharacter ℂ q :=
  if h : x.1.2 ∣ q then DirichletCharacter.changeLevel h x.2 else 1

theorem restore_split {q : ℕ} (χ : DirichletCharacter ℂ q) :
    restore q (splitLevel ⟨q,χ⟩) = χ := by
  dsimp only [restore,splitLevel]
  rw [dite_eq_left χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]

theorem split_injective : Function.Injective splitLevel := by
  rintro ⟨q,χ⟩ ⟨r,ψ⟩ h
  have he : (q / χ.conductor,χ.conductor) = (r / ψ.conductor,ψ.conductor) :=
    congrArg Sigma.fst h
  obtain ⟨hc,hr⟩ := Prod.mk.inj he
  have hq : q = r := by
    rw [←Nat.div_mul_cancel χ.conductor_dvd_level,←Nat.div_mul_cancel ψ.conductor_dvd_level,hc,hr]
  subst r
  have hχ : χ = ψ := by
    rw [←restore_split χ,←restore_split ψ,h]
  rw [hχ]

theorem split_mem {Q : ℕ} {x : Level} (hx : x ∈ levels Q) : splitLevel x ∈ pairs Q := by
  obtain ⟨hq,hχ⟩ := mem_sigma.mp hx
  obtain ⟨hp,hu⟩ := mem_Icc.mp hq
  have hd := x.2.conductor_dvd_level
  have hr := Nat.pos_of_dvd_of_pos hd hp
  have h₁ := Nat.le_of_dvd hp hd
  have h₂ := Nat.div_pos h₁ hr
  have hn : x.2.primitiveCharacter ≠ 1 := (mt
    (ChenSourceConvBV.primitiveCharacter_eq_one_iff hp x.2).mp (mem_filter.mp hχ).2)
  exact mem_sigma.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨h₂,(Nat.div_le_self _ _).trans hu⟩,mem_Icc.mpr ⟨hr,h₁.trans hu⟩⟩,
    mem_filter.mpr ⟨mem_univ _,x.2.primitiveCharacter_isPrimitive,hn⟩⟩

theorem reciprocal_phi {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    1 / ((c*r).totient : ℝ) ≤ (1 / (c.totient : ℝ)) * (1 / (r.totient : ℝ)) := by
  have hphi : 0 < (c.totient : ℝ) * (r.totient : ℝ) :=
    mul_pos (by exact_mod_cast Nat.totient_pos.mpr hc) (by exact_mod_cast Nat.totient_pos.mpr hr)
  rw [div_mul_div_comm,one_mul]
  exact one_div_le_one_div_of_le hphi (by exact_mod_cast ExceptionalModuli.totient_mul_ge c r)

end Induction
end
end TB

/-! Summing the reduced-residue error over all positive moduli.
The image of the conductor map lies in a rectangle. Extending the
sum to that rectangle is valid because every summand is nonnegative. -/
namespace TB
open Finset
open scoped Classical
noncomputable section
variable {α β : ℕ → ℂ} {A B : ℕ}

namespace Induction

def levWeight (α β : ℕ → ℂ) (A B : ℕ) (x : Level) : ℝ :=
  (1 / (x.1.totient : ℝ)) * (‖twist α A x.2‖ * ‖twist β B x.2‖)

def pairWeight (α β : ℕ → ℂ) (A B : ℕ) (x : Pair) : ℝ :=
  (1 / (x.1.1.totient : ℝ)) * (1 / (x.1.2.totient : ℝ)) *
  (‖mask α A x.1.1 x.2‖ * ‖mask β B x.1.1 x.2‖)

theorem sum_loss_le_levels (hα : Supp α A) (hβ : Supp β B) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, loss α β q ≤ ∑ x ∈ levels Q, levWeight α β A B x := by
  rw [levels,sum_sigma]
  apply sum_le_sum
  intro q hq
  dsimp only [levWeight]
  rw [← mul_sum]
  exact loss_le_twists hα hβ (mem_Icc.mp hq).1

theorem weight_le {Q : ℕ} {x : Level} (hx : x ∈ levels Q) :
    levWeight α β A B x ≤ pairWeight α β A B (splitLevel x) := by
  have hp : 1 ≤ x.1 := (mem_Icc.mp (mem_sigma.mp hx).1).1
  have hd := x.2.conductor_dvd_level
  have hr := Nat.pos_of_dvd_of_pos hd hp
  have hc := Nat.div_pos (Nat.le_of_dvd hp hd) hr
  have hh := reciprocal_phi hc hr
  rw [Nat.div_mul_cancel hd] at hh
  dsimp only [levWeight,pairWeight,splitLevel]
  rw [twist_eq_mask,twist_eq_mask]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem sum_levels_le_pairs (α β : ℕ → ℂ) (A B Q : ℕ) :
    ∑ x ∈ levels Q, levWeight α β A B x ≤ ∑ y ∈ pairs Q, pairWeight α β A B y := by
  calc
    _ ≤ ∑ x ∈ levels Q, pairWeight α β A B (splitLevel x) :=
      sum_le_sum fun _ hx => weight_le hx
    _ = ∑ y ∈ (levels Q).image splitLevel, pairWeight α β A B y :=
      (sum_image split_injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr fun _ hx => split_mem hx) (by
        intro y _ _
        unfold pairWeight
        positivity)

theorem sum_pairs_eq_major (α β : ℕ → ℂ) (A B Q : ℕ) :
    ∑ y ∈ pairs Q, pairWeight α β A B y = major α β A B Q := by
  rw [pairs,sum_sigma,sum_product,major]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show 0 < r from (mem_Icc.mp hr).1).ne'
  dsimp only [pairWeight,mass]
  rw [← mul_sum]
  field_simp

end Induction

theorem sum_loss_le_major (hα : Supp α A) (hβ : Supp β B) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, loss α β q ≤ major α β A B Q := by
  rw [← Induction.sum_pairs_eq_major]
  exact (Induction.sum_loss_le_levels hα hβ Q).trans (Induction.sum_levels_le_pairs _ _ _ _ _)

end
end TB
