import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup041

-- TypicalShift
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

open OGP.Shift (indices shifted)
open OGP.Gain (Column convSum scaled scaled_bd conv_scaled shift_in_range onRange)
open OGP.Gain.Long (Fits signed_cancel)
open DeltaTransfer (Cancellation)

variable {X H i t Bn : ℕ} {D : ℝ} {g β f : ℕ → ℂ} {V : ℕ → ℝ} {Z : Column} {s : Finset ℕ} {l : ℤ}

def passage (H X : ℕ) (l : ℤ) : Prop :=
  l ≠ 0 ∧ 4*(1+X+l.natAbs) < H ∧ l.natAbs ∣ H ∧ (l.natAbs:ℝ) ≤ Real.log H

theorem Base.typical (h : Base J W c) (hd : 200 ≤ d) (hv : Robust V) (D : ℝ) :
    ∃ k k' : ℕ, ∀ᶠ H in atTop, ∃ e : ℕ → ℂ, (∀ n, ‖e n‖ ≤ saving H) ∧
      ∀ X l, passage H X l → ∀ β, Supply D H β →
      ∃ i : ℕ, (i = k ∨ i = k') ∧ ∀ f, Dom V f →
        ‖∑ n ∈ (indices l X).filter (ASingle.Typical eta H i),
          f n * shifted (convSum (assembled W c d H e) β) l n‖ ≤ H / Real.log H := by
  obtain ⟨A,ha,hz⟩ := h.long hd
  obtain ⟨B,hB,hg⟩ := hv.apply (d+4+D)
  obtain ⟨k,k',ht⟩ := signed_cancel ha (by norm_num [eta] : 0 < eta)
    (by norm_num [eta]) hB
  refine ⟨k,k',?_⟩
  filter_upwards [hz,ht,hg] with H hz ht hg
  obtain ⟨Z,e,hz,he,he'⟩ := hz
  refine ⟨e,he,?_⟩
  rintro X l ⟨hn,hx,hd,hb⟩ β hs
  obtain ⟨i,hi,hc⟩ := ht X l hn hx hd hb Z hz _
    (scaled_bd (pw_pos _ _) hs.bound) hs.scale_supp
  have hr : ∀ m, Z.value m ≠ 0 → Rough (root H) m := by
    intro m hm
    rw [he' m] at hm
    exact (assembled_sup (left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hm :
      assembled W c d H e m * (↑(scale d H):ℂ)⁻¹ ≠ 0))).2
  exact ⟨i,hi,fun _ hf => hs.shift hx he' hr hg (filter_subset _ _) hc hf⟩

def move (l : ℤ) (n : ℕ) := ((n:ℤ)+l).toNat

lemma undo {l : ℤ} {n : ℕ} (hn : 0 < (n:ℤ)+l) : move (-l) (move l n) = n := by
  unfold move;omega

lemma swapped {n : ℕ} (hn : n ∈ indices l X) :
    move l n ∈ indices (-l) (move l X) := by
  simp only [indices,mem_filter,mem_Icc,move] at *
  omega

def chosen (H i X : ℕ) (l : ℤ) :=
  (indices l X).filter (fun n => ASingle.Typical eta H i (move l n))

lemma swap_sum (H i X : ℕ) (l : ℤ) (g f : ℕ → ℂ) :
    ∑ n ∈ chosen H i X l, g n * f (move l n) =
      ∑ n ∈ (indices (-l) (move l X)).filter (ASingle.Typical eta H i),
      f n * shifted g (-l) n := by
  refine sum_nbij' (move l) (move (-l)) ?_ ?_ ?_ ?_ ?_
  · exact fun n hn => mem_filter.mpr ⟨swapped (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  · intro n hn
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    have he : move l (move (-l) n) = n := by
      have := (mem_filter.mp hn).2
      unfold move;omega
    refine mem_filter.mpr ⟨?_,by rw [he];exact ht⟩
    simp only [indices,mem_filter,mem_Icc,move] at *
    omega
  · exact fun n hn => undo (mem_filter.mp (mem_filter.mp hn).1).2
  · intro n hn
    have := (mem_filter.mp (mem_filter.mp hn).1).2
    unfold move;omega
  intro n hn
  change _ = f (move l n)*g (move (-l) (move l n))
  rw [undo (mem_filter.mp (mem_filter.mp hn).1).2,mul_comm]
end Scale

end DM
end

-- BilinearCore
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

open OGP.Shift (indices shifted)
open OGP.Gain (Column convSum scaled scaled_bd conv_scaled shift_in_range onRange)
open OGP.Gain.Long (Fits signed_cancel)
open DeltaTransfer (Cancellation)

variable {X H i t Bn : ℕ} {D : ℝ} {g β f : ℕ → ℂ} {V : ℕ → ℝ} {Z : Column} {s : Finset ℕ} {l : ℤ}

def ShiftBox (H X : ℕ) (l : ℤ) : Prop :=
  l ≠ 0 ∧ 8*(1+X+l.natAbs) < H ∧ l.natAbs ∣ H ∧ (l.natAbs:ℝ) ≤ Real.log H

lemma ShiftBox.forward (h : ShiftBox H X l) : passage H (move l X) (-l) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  unfold passage move
  rw [Int.natAbs_neg]
  exact ⟨neg_ne_zero.mpr h1,by omega,h3,h4⟩

lemma ShiftBox.first (h : ShiftBox H X l) {n : ℕ} (hn : n ∈ indices l X) :
    0 < n ∧ n ≤ X ∧ n ≤ H := by
  have hs := h.2.1
  have hl := mem_Icc.mp (mem_filter.mp hn).1
  omega

lemma ShiftBox.second (h : ShiftBox H X l) {n : ℕ} (hn : n ∈ indices l X) :
    0 < move l n ∧ move l n ≤ H := by
  have ha := h.2.1
  have ht := mem_filter.mp hn
  have hl := mem_Icc.mp ht.1
  unfold move;omega

theorem Base.bilinear (h : Base J W c) (hd : 200 ≤ d) (hv : Robust V) (D : ℝ) :
    ∃ k k' : ℕ, ∀ᶠ H in atTop, ∃ e : ℕ → ℂ, (∀ n, ‖e n‖ ≤ saving H) ∧
      ∀ X l, ShiftBox H X l → ∀ β, Supply D H β →
      ∃ i : ℕ, (i = k ∨ i = k') ∧ ∀ f, Dom V f →
        ‖∑ n ∈ chosen H i X l,
          convSum (assembled W c d H e) β n * f (move l n)‖ ≤ H / Real.log H := by
  obtain ⟨k,k',ht⟩ := h.typical hd hv D
  refine ⟨k,k',?_⟩
  filter_upwards [ht] with H hh
  obtain ⟨e,he,hh⟩ := hh
  refine ⟨e,he,fun X l hx β hs => ?_⟩
  obtain ⟨i,hi,hc⟩ := hh _ _ hx.forward β hs
  refine ⟨i,hi,fun f hf => ?_⟩
  rw [swap_sum]
  exact hc f hf
end Scale

end DM
end

-- Places
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Places
open NumberField Function Height Sift

variable {n m p : ℕ} {P : Finset ℕ} {l : ℤ} {ε : ℝ}

lemma finite_one (v : FinitePlace ℚ) (n : ℕ) : v n ≤ 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  exact hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)

lemma at_inf (v : InfinitePlace ℚ) (n : ℕ) : v n = n := by
  rw [Rat.infinitePlace_apply]
  simp

lemma inf_mult (v : InfinitePlace ℚ) : v.mult = 1 := by simp

lemma smooth_finite (hP : primes P) :
    ∃ S : Finset (FinitePlace ℚ), ∀ n : ℕ, (∏ v ∈ S, v (n:ℚ)) ≤ 1/(part P n:ℝ) := by
  let T := fun p : ℕ => mulSupport (fun v : FinitePlace ℚ => v (p:ℚ))
  have ht : (⋃ p ∈ (P : Set ℕ), T p).Finite := P.finite_toSet.biUnion
    (fun p hp => FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr (hP p hp).ne_zero))
  let S := ht.toFinset
  refine ⟨S,fun n => ?_⟩
  have hsub : mulSupport (fun v : FinitePlace ℚ => v (part P n:ℚ)) ⊆ (S : Set _) := by
    intro v hv
    by_contra hu
    apply hv
    dsimp only [part,powers]
    rw [Nat.cast_prod,map_prod]
    refine prod_eq_one fun p hp => ?_
    have he : v (p:ℚ) = 1 := by
      by_contra h
      exact hu (ht.mem_toFinset.mpr (Set.mem_biUnion hp (show v ∈ T p from h)))
    rw [Nat.cast_pow,map_pow,he,one_pow]
  have he := prod_abs_eq_one (Nat.cast_ne_zero.mpr (part_pos hP n).ne' :
    (part P n:ℚ) ≠ 0)
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace,inf_mult,pow_one,at_inf,
    finprod_eq_prod_of_mulSupport_subset _ hsub] at he
  have hr : (∏ v ∈ S, v (part P n:ℚ)) = 1/(part P n:ℝ) :=
    (eq_div_iff (Nat.cast_pos.mpr (part_pos hP n) : (0:ℝ) < _).ne').mpr
      ((mul_comm _ _).trans he)
  rw [← hr]
  refine prod_le_prod₀ (fun _ _ => apply_nonneg _ _) fun v _ => ?_
  have hx : (n:ℚ) = (part P n:ℚ)*(↑(n/part P n):ℚ) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (part_dvd hP n)]
  rw [hx,map_mul]
  exact mul_le_of_le_one_right (apply_nonneg _ _) (finite_one _ _)
end Places

end DM
end

-- PlacePair
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Places
open NumberField Function Height Sift

variable {n m p : ℕ} {P : Finset ℕ} {l : ℤ} {ε : ℝ}

abbrev Pair := Fin 2 → ℚ

def point (n : ℕ) : Pair := ![(n:ℚ),1]

lemma point_ne (n : ℕ) : point n ≠ 0 := by
  intro h
  have := congrFun h 1
  norm_num [point] at this

lemma point_height (hn : 0 < n) : mulHeight (point n) = (n:ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [point,← mulHeight₁_eq_mulHeight,Rat.mulHeight₁_natCast]

lemma inf_size (v : InfinitePlace ℚ) (hn : 0 < n) :
    (⨆ i, v (point n i)) = n := by
  refine le_antisymm (ciSup_le ?_) (Finite.le_ciSup_of_le 0 (at_inf _ _).ge)
  intro i
  fin_cases i
  · exact (at_inf v n).le
  · change v (1:ℚ) ≤ (n:ℝ)
    rw [map_one]
    exact_mod_cast hn

lemma finite_size (v : FinitePlace ℚ) (n : ℕ) :
    (⨆ i, v (point n i)) = 1 := by
  refine le_antisymm (ciSup_le ?_) (Finite.le_ciSup_of_le 1 (map_one v).ge)
  intro i
  fin_cases i
  · exact finite_one v n
  · exact (map_one v).le

def pencil (l : ℤ) (v : AbsoluteValue ℚ ℝ) : Fin 2 → Module.Dual ℚ Pair :=
  if 1 < v 2 then fun i => LinearMap.proj i
  else ![LinearMap.proj 0,LinearMap.proj 0 + (l:ℚ) • LinearMap.proj 1]

lemma pencil_inf (v : InfinitePlace ℚ) (l : ℤ) :
    pencil l v.1 = (fun i => LinearMap.proj i) := by
  have h : 1 < v.1 2 := by
    have := at_inf v 2
    norm_num [InfinitePlace.coe_apply] at this
    linarith
  rw [pencil,ite_eq_left h]

lemma pencil_fin (v : FinitePlace ℚ) (l : ℤ) :
    pencil l v.1 = ![LinearMap.proj 0, LinearMap.proj 0 + (l:ℚ) • LinearMap.proj 1] := by
  have h : v.1 2 ≤ 1 := by simpa [FinitePlace.coe_apply] using finite_one v 2
  rw [pencil,ite_eq_right h.not_gt]

lemma pencil_li (hl : l ≠ 0) (v : AbsoluteValue ℚ ℝ) : LinearIndependent ℚ (pencil l v) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg
  have h1 := congrArg (fun f : Module.Dual ℚ Pair => f ![0,1]) hg
  have h0 := congrArg (fun f : Module.Dual ℚ Pair => f ![1,0]) hg
  by_cases hv : 1 < v 2
  · simp [pencil,hv,Fin.sum_univ_two] at h1 h0
    intro i
    fin_cases i <;> assumption
  · simp [pencil,hv,Fin.sum_univ_two,hl] at h1
    simp [pencil,hv,Fin.sum_univ_two,h1] at h0
    intro i
    fin_cases i <;> assumption

lemma unique_point {U : Submodule ℚ Pair} (hu : U ≠ ⊤) (hn : point n ∈ U)
    (hm : point m ∈ U) : n = m := by
  by_contra he
  have hne : (n:ℚ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  have h0 : (![1,0] : Pair) ∈ U := by
    convert U.smul_mem ((n:ℚ)-m)⁻¹ (U.sub_mem hn hm) using 1
    ext i
    fin_cases i
    · exact (inv_mul_cancel₀ hne).symm
    · simp [point]
  have h1 : (![0,1] : Pair) ∈ U := by
    convert U.sub_mem hn (U.smul_mem (n:ℚ) h0) using 1
    ext i;fin_cases i <;> simp [point]
  apply hu
  apply top_unique
  intro x _
  convert U.add_mem (U.smul_mem (x 0) h0) (U.smul_mem (x 1) h1) using 1
  ext i;fin_cases i <;> simp

lemma escape {T : Finset (Submodule ℚ Pair)} (ht : ∀ U ∈ T, U ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, ∀ U ∈ T, point n ∉ U := by
  refine (eventually_all_finset T).mpr ?_
  intro U hu
  by_cases h : ∃ m, point m ∈ U
  · obtain ⟨m,hm⟩ := h
    filter_upwards [eventually_gt_atTop m] with n hn hn'
    exact hn.ne (unique_point (ht _ hu) hm hn')
  exact Eventually.of_forall fun n hn => h ⟨n,hn⟩
end Places

end DM
end

-- PlaceProduct
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Places
open NumberField Function Height Sift

variable {n m p : ℕ} {P : Finset ℕ} {l : ℤ} {ε : ℝ}

def localRatio (l : ℤ) (n : ℕ) (v : AbsoluteValue ℚ ℝ) :=
  ∏ i, v (pencil l v i (point n)) / ⨆ j, v (point n j)

lemma finite_ratio (l : ℤ) (n : ℕ) (v : FinitePlace ℚ) :
    localRatio l n v.1 = v n * v ((n:ℚ)+l) := by
  unfold localRatio
  rw [pencil_fin,show (⨆ i, v.1 (point n i)) = 1 from finite_size v n,Fin.prod_univ_two]
  simp [point,FinitePlace.coe_apply]

lemma inf_ratio (l : ℤ) (hn : 0 < n) (v : InfinitePlace ℚ) :
    localRatio l n v.1 = 1 / (n:ℝ) := by
  unfold localRatio
  rw [pencil_inf,show (⨆ i, v.1 (point n i)) = n from inf_size v hn,Fin.prod_univ_two]
  simp only [LinearMap.proj_apply,point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,map_one,← InfinitePlace.coe_apply,at_inf]
  field_simp

def distance (S : Finset (FinitePlace ℚ)) (l : ℤ) (n : ℕ) :=
  (∏ v : InfinitePlace ℚ, localRatio l n v.1 ^ v.mult) * ∏ v ∈ S, localRatio l n v.1

lemma distance_bound (hP : primes P) (l : ℤ) :
    ∃ S, ∀ n : ℕ, 0 < n → 0 < (n:ℤ)+l →
      distance S l n ≤ (1/(n:ℝ)) * (1 / ((part P n:ℝ) * part P (Scale.move l n))) := by
  obtain ⟨S,hs⟩ := smooth_finite hP
  refine ⟨S,fun n hn ht => ?_⟩
  have he : (n:ℚ)+l = Scale.move l n := by
    unfold Scale.move
    rw [← Int.cast_natCast ((n:ℤ)+l).toNat,Int.toNat_of_nonneg ht.le,Int.cast_add,Int.cast_natCast]
  unfold distance
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace,inf_mult,pow_one,inf_ratio l hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [finite_ratio,he,prod_mul_distrib]
  rw [one_div,mul_inv]
  exact mul_le_mul (by simpa only [one_div] using hs n)
    (by simpa only [one_div] using hs (Scale.move l n))
    (prod_nonneg fun _ _ => apply_nonneg _ _) (by positivity)

def Apart (l : ℤ) (ε : ℝ) := ∀ S, ∀ᶠ n : ℕ in atTop,
  mulHeight (point n) ^ (-(2:ℝ) - ε) < distance S l n

lemma Apart.eventual (h : Apart l ε) (hP : primes P) :
    ∀ᶠ n : ℕ in atTop, (part P n:ℝ) * part P (Scale.move l n) ≤ (n:ℝ) ^ (1+ε) := by
  obtain ⟨S,hs⟩ := distance_bound hP l
  filter_upwards [h S,eventually_gt_atTop l.natAbs] with n he hn
  have hn' : 0 < n := by omega
  have hq : 0 < (n:ℝ) := by positivity
  have hb := he.trans_le (hs _ hn' (by omega))
  rw [point_height hn',show -(2:ℝ)-ε = -1 + -(1+ε) by ring,Real.rpow_add hq,
    Real.rpow_neg_one,Real.rpow_neg hq.le,one_div,one_div] at hb
  have hp := part_pos hP n
  have hq' := part_pos hP (Scale.move l n)
  exact ((inv_lt_inv₀ (Real.rpow_pos_of_pos hq (1+ε))
    (mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq'))).mp
      (lt_of_mul_lt_mul_left hb (by positivity))).le
end Places

end DM
end

-- Classes
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open private ASingle.Atypical.count_class from Conjectures.Goldbach.Anon03Single.AsAtypicalCRT

def AP (H m r : ℕ) := (Ioc 0 H).filter fun n => n ≡ r [MOD m]

lemma ap_card (hm : 0 < m) (H r : ℕ) :
    |((AP H m r).card:ℝ) - (H:ℝ)/m| ≤ 1 := by
  have he : Ioc 0 H = Ico 1 (1+H) := by ext;simp;omega
  rw [AP,he]
  exact ASingle.Atypical.count_class hm 1 H r

lemma class_for (hp : 0 < p) (l : ℤ) :
    ∃ u : ℕ, ∀ n : ℕ, ((p:ℤ) ∣ (n:ℤ)+l) ↔ n ≡ u [MOD p] := by
  refine ⟨(-l % (p:ℤ)).toNat,fun n => ?_⟩
  rw [← Int.natCast_modEq_iff,Int.toNat_of_nonneg
    (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne'))]
  have h : -l % p ≡ -l [ZMOD (p:ℤ)] := Int.mod_modEq _ _
  rw [show ((n:ℤ)+l) = n - -l by ring,← Int.modEq_iff_dvd]
  exact ⟨fun hu => hu.symm.trans h.symm,fun hu => (hu.trans h).symm⟩

lemma class_shift {r : ℕ} (hr : (b:ℤ) ∣ (r:ℤ)+l) (hn : (b:ℤ) ∣ (n:ℤ)+l) :
    n ≡ r [MOD b] := by
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd]
  exact (show (r:ℤ)-n = ((r:ℤ)+l)-(n+l) by ring) ▸ dvd_sub hr hn

lemma class_both (ha : a ∣ n) (hb : (b:ℤ) ∣ (n:ℤ)+l) (hx : a ∣ m)
    (hy : (b:ℤ) ∣ (m:ℤ)+l) : n ≡ m [MOD a.lcm b] :=
  Nat.mod_lcm (ha.modEq_zero_nat.trans hx.modEq_zero_nat.symm) (class_shift hy hb)

lemma gcd_shift (ha : a ∣ n) (hb : (b:ℤ) ∣ (n:ℤ)+l) : a.gcd b ∣ l.natAbs := by
  have h1 : ((a.gcd b:ℕ):ℤ) ∣ n := by exact_mod_cast (Nat.gcd_dvd_left a b).trans ha
  have h2 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) hb
  have he : ((a.gcd b:ℕ):ℤ) ∣ l := by simpa using dvd_sub h2 h1
  simpa using Int.natAbs_dvd_natAbs.mpr he

lemma lcm_lower (hl : l ≠ 0) (ha : a ∣ n) (hb : (b:ℤ) ∣ (n:ℤ)+l) :
    (a:ℝ)*b ≤ l.natAbs*(a.lcm b:ℝ) := by
  have hc := Nat.le_of_dvd (Int.natAbs_pos.mpr hl) (gcd_shift ha hb)
  exact_mod_cast (Nat.gcd_mul_lcm a b).symm.le.trans (Nat.mul_le_mul_right _ hc)
end Twin

end DM
end

-- RareFactor
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Places

def jointPart (P : Finset ℕ) (l : ℤ) (n : ℕ) :=
  (part P n:ℝ) * part P (move l n)

lemma joint_ge (hp : primes P) (l : ℤ) (n : ℕ) : 1 ≤ jointPart P l n :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast part_pos hp n)
    (by exact_mod_cast part_pos hp (move l n))

lemma joint_event (h : Apart l κ) (hp : primes P) (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    ∀ᶠ H : ℕ in atTop, ∀ n ∈ Ioc 0 H, (jointPart P l n) ^ (1-κ) ≤ H := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventual hp)
  have small (n : ℕ) : ∀ᶠ H : ℕ in atTop, (jointPart P l n) ^ (1-κ) ≤ H :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [(eventually_all_finset (range N)).mpr (fun n _ => small n)] with H hH n hn
  by_cases hx : N ≤ n
  · have hm : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).1
    refine (Real.rpow_le_rpow (zero_le_one.trans (joint_ge hp _ _)) (hN n hx)
      (sub_nonneg.mpr hκ')).trans ?_
    rw [← Real.rpow_mul (zero_le_one.trans hm)]
    exact (Real.rpow_le_self_of_one_le hm (by nlinarith)).trans (Nat.cast_le.mpr (mem_Ioc.mp hn).2)
  exact hH n (mem_range.mpr (by omega))

lemma shifted_dvd (ha : 0 < (n:ℤ)+l) (hd : b ∣ move l n) :
    (b:ℤ) ∣ (n:ℤ)+l := by
  have he := Int.natCast_dvd_natCast.mpr hd
  rwa [move,Int.toNat_of_nonneg ha.le] at he

lemma one_class {s : Finset ℕ} (hs : s ⊆ Ioc 0 H)
    (ha : ∀ n ∈ s, a ∣ n) (hb : ∀ n ∈ s, (b:ℤ) ∣ (n:ℤ)+l)
    (he : s.Nonempty) : ∃ r ∈ s, s ⊆ AP H (a.lcm b) r := by
  obtain ⟨r,hr⟩ := he
  exact ⟨r,hr,fun n hn => mem_filter.mpr ⟨hs hn,
    class_both (ha _ hn) (hb _ hn) (ha _ hr) (hb _ hr)⟩⟩

lemma count_joint {s : Finset ℕ} (hs : s ⊆ Ioc 0 H)
    (ha : ∀ n ∈ s, a ∣ n) (hb : ∀ n ∈ s, (b:ℤ) ∣ (n:ℤ)+l)
    (hl : l ≠ 0) (h1 : 0 < a) (h2 : 0 < b) :
    (s.card:ℝ) ≤ (H:ℝ)*l.natAbs/((a:ℝ)*b) + 1 := by
  rcases s.eq_empty_or_nonempty with rfl|he
  · simp only [card_empty,Nat.cast_zero];positivity
  obtain ⟨r,hr,hh⟩ := one_class hs ha hb he
  have hc := Nat.lcm_pos h1 h2
  have ht := (abs_le.mp (ap_card hc H r)).2
  have hq := lcm_lower hl (ha r hr) (hb r hr)
  refine (Nat.cast_le.mpr (card_le_card hh)).trans (le_trans (sub_le_iff_le_add.mp ht) ?_)
  rw [add_comm]
  refine add_le_add_left ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_) _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (by positivity)
end Twin

end DM
end

-- GroupParts
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

def cell (P : Finset ℕ) (l : ℤ) (S : Finset ℕ) (a b : ℕ) :=
  S.filter fun n => part P n = a ∧ part P (move l n) = b

lemma grouped {S T : Finset ℕ} (f g : ℕ → ℕ) (hf : ∀ n ∈ S, f n ∈ T)
    (hg : ∀ n ∈ S, g n ∈ T) (w : ℕ → ℕ → ℝ) :
    ∑ n ∈ S, w (f n) (g n) =
      ∑ a ∈ T, ∑ b ∈ T, ((S.filter fun n => f n = a ∧ g n = b).card:ℝ)*w a b := by
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_fiberwise_of_maps_to (fun n hn => hg n (mem_filter.mp hn).1 :
    ∀ n ∈ S.filter (fun n => f n = a), g n ∈ T)]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun n hn => ?_
  rw [(mem_filter.mp hn).2.1,(mem_filter.mp hn).2.2]

lemma smooth_bound (hp : primes P) (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H, (∑ n ∈ sm H P, 1/(n:ℝ)^κ) ≤ C := by
  let z := fun p : ℕ => 1/(p:ℝ)^κ
  have hz (p) (h : p ∈ P) : z p < 1 := by
    have h1 := Real.one_lt_rpow (by exact_mod_cast (hp p h).one_lt : 1 < (p:ℝ)) hk
    exact (div_lt_one (zero_lt_one.trans h1)).mpr h1
  refine ⟨∏ p ∈ P, (1-z p)⁻¹,prod_pos fun p h => inv_pos.mpr (sub_pos.mpr (hz p h)),fun H => ?_⟩
  refine (sm_tilt Sift.unit hp H κ).trans ?_
  rw [← box_tilt Sift.unit hp]
  rw [box_prod hp H _ (Sift.unit.tilt κ).one (Sift.unit.tilt κ).mul]
  refine prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => tilt_nn Sift.unit _ _) fun p h => ?_
  have h0 : 0 ≤ z p := by unfold z;positivity
  rw [← tsum_geometric_of_lt_one h0 (hz _ h)]
  refine le_trans (le_of_eq ?_) ((summable_geometric_of_lt_one h0 (hz _ h)).sum_le_tsum
    (range (H+1)) (fun i _ => pow_nonneg h0 i))
  exact sum_congr rfl fun j _ => by dsimp only [z];rw [tilt_pow,div_pow,one_pow]

lemma cell_count (hp : primes P) (hl : l ≠ 0) (hs : S ⊆ Ioc 0 H)
    (ht : ∀ n ∈ S, 0 < (n:ℤ)+l) (ha : 0 < a) (hb : 0 < b) :
    ((cell P l S a b).card:ℝ) ≤ (H:ℝ)*l.natAbs/((a:ℝ)*b)+1 := by
  refine count_joint ((filter_subset _ _).trans hs) ?_ ?_ hl ha hb
  · intro n hn
    rw [← (mem_filter.mp hn).2.1]
    exact part_dvd hp n
  · intro n hn
    rw [← (mem_filter.mp hn).2.2]
    exact shifted_dvd (ht n (mem_filter.mp hn).1) (part_dvd hp _)
end Twin

end DM
end
