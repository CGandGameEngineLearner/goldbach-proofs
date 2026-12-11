import Erdos1087Equivalence

/-!
The Pach–Sharir seven-thirds estimate for all ordered isosceles triples
and the resulting ten-thirds upper bound for the frozen Erdős–Purdy count.
The incidence theorem and the power-saving reduction are in the main file.
-/

section Erdos1087BoundSection1


/-! Summing the rich-line estimate with bounded bisector multiplicity. -/

namespace WeightedRichLines
open Finset
open scoped Classical

theorem threshold_sum {α : Type*} (B : Finset α) (w r : α → ℕ) (n K : ℕ)
    (hweight : ∑ b ∈ B, w b ≤ n^2) (hw : ∀ b ∈ B, w b ≤ n)
    (hr : ∀ b ∈ B, r b ≤ n) :
    ∑ b ∈ B, w b * r b ≤ n^2 * K + n * ∑ k ∈ Ioc K n, (B.filter (fun b => k ≤ r b)).card := by
  classical
  let tails (b : α) := ((Ioc K n).filter (fun k => k ≤ r b)).card
  have hbnd b (hb : b ∈ B) : r b ≤ K + tails b := by
    have hsub : (Ioc K n).filter (fun k => k ≤ r b) = Ioc K (r b) := by
      ext k
      have := hr b hb
      simp only [mem_filter, mem_Ioc]
      omega
    simp [tails, hsub, Nat.card_Ioc]
    omega
  have heq : ∑ b ∈ B, tails b = ∑ k ∈ Ioc K n, (B.filter (fun b => k ≤ r b)).card := by
    simp only [tails, card_filter]
    rw [sum_comm]
  calc ∑ b ∈ B, w b * r b ≤ ∑ b ∈ B, (w b * K + n * tails b) := by
         apply sum_le_sum
         intro b hb
         have hh := Nat.mul_le_mul_left (w b) (hbnd b hb)
         rw [Nat.mul_add] at hh
         exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hw b hb)) _)
       _ = (∑ b ∈ B, w b) * K + n * ∑ b ∈ B, tails b := by
         rw [sum_add_distrib, sum_mul, mul_sum]
       _ ≤ _ := by rw [heq]; gcongr

theorem reciprocal_cube_tail {K n : ℕ} (hK : 0 < K) :
    ∑ i ∈ Ioc K n, ((i : ℝ)^3)⁻¹ ≤ ((K : ℝ)^2)⁻¹ := by
  by_cases hKn : K ≤ n
  · have hsq := sum_Ioc_inv_sq_le_sub (α := ℝ) (Nat.ne_of_gt hK) hKn
    have hh : (0 : ℝ) < K := by exact_mod_cast hK
    calc _ ≤ ∑ i ∈ Ioc K n, (K : ℝ)⁻¹ * ((i : ℝ)^2)⁻¹ := by
           apply sum_le_sum
           intro i hi
           have hKi : (K : ℝ) ≤ i := by exact_mod_cast (mem_Ioc.1 hi).1.le
           rw [show (i : ℝ)^3 = i*(i:ℝ)^2 by ring, mul_inv]
           gcongr
         _ = (K : ℝ)⁻¹ * ∑ i ∈ Ioc K n, ((i : ℝ)^2)⁻¹ := (mul_sum ..).symm
         _ ≤ (K : ℝ)⁻¹ * (K : ℝ)⁻¹ := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           exact hsq.trans (sub_le_self _ (by positivity))
         _ = _ := by rw [sq, mul_inv]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hKn), sum_empty]
    positivity

theorem reciprocal_tail {K n : ℕ} (hK : 0 < K) :
    (∑ i ∈ Ioc K n, (i : ℝ)⁻¹) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact (sum_le_sum_of_subset_of_nonneg
    (s := Ioc K n) (t := Icc 1 n)
    (fun i hi => by simpa only [mem_Icc] using
      (show 1 ≤ i ∧ i ≤ n from ⟨by have := (mem_Ioc.1 hi).1; omega, (mem_Ioc.1 hi).2⟩))
    (fun _ _ _ => by positivity)).trans h

/-- The threshold can be chosen separately from the configuration. -/
theorem weighted_bound {α : Type*} (B : Finset α) (w r : α → ℕ) (n K : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (hK : 0 < K)
    (hweight : ∑ b ∈ B, w b ≤ n^2) (hw : ∀ b ∈ B, w b ≤ n)
    (hr : ∀ b ∈ B, r b ≤ n)
    (hST : ∀ k : ℕ, 2 ≤ k →
      ((B.filter (fun b => k ≤ r b)).card : ℝ) ≤
        C/(k:ℝ)^3*(n:ℝ)^2 + C/k*n) :
    ((∑ b ∈ B, w b * r b : ℕ) : ℝ) ≤
      (n:ℝ)^2*K + (n:ℝ)*(C*n^2*((K:ℝ)^2)⁻¹ + C*n*(1+Real.log n)) := by
  have ht := threshold_sum B w r n K hweight hw hr
  have hreal : ((∑ b ∈ B, w b * r b : ℕ) : ℝ) ≤ (n:ℝ)^2*K +
      (n:ℝ)*∑ k ∈ Ioc K n, ((B.filter (fun b => k ≤ r b)).card : ℝ) := by exact_mod_cast ht
  apply hreal.trans
  gcongr
  calc _ ≤ ∑ k ∈ Ioc K n, (C*(n:ℝ)^2*((k:ℝ)^3)⁻¹ + C*n*(k:ℝ)⁻¹) := by
         apply sum_le_sum
         intro k hk
         have h := hST k (by have := (mem_Ioc.1 hk).1; omega)
         convert h using 1
         ring
       _ = C*(n:ℝ)^2*(∑ k ∈ Ioc K n, ((k:ℝ)^3)⁻¹) + C*n*∑ k ∈ Ioc K n, (k:ℝ)⁻¹ := by
         rw [sum_add_distrib, mul_sum, mul_sum]
       _ ≤ _ := by
         gcongr
         · exact reciprocal_cube_tail hK
         · exact reciprocal_tail hK

theorem log_le_three_cuberoot {n : ℕ} (hn : 0 < n) :
    Real.log n ≤ 3 * (n : ℝ)^(1/3 : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hn0 (1/3 : ℝ))
  rw [Real.log_rpow hn0] at h
  linarith

/-- Choosing the ceiling of the cube root gives the standard weighted
Szemerédi–Trotter exponent. -/
theorem weighted_bound_cuberoot {α : Type*} (B : Finset α) (w r : α → ℕ) (n : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (hn : 0 < n)
    (hweight : ∑ b ∈ B, w b ≤ n^2) (hw : ∀ b ∈ B, w b ≤ n)
    (hr : ∀ b ∈ B, r b ≤ n)
    (hST : ∀ k : ℕ, 2 ≤ k →
      ((B.filter (fun b => k ≤ r b)).card : ℝ) ≤
        C/(k:ℝ)^3*(n:ℝ)^2 + C/k*n) :
    ((∑ b ∈ B, w b*r b : ℕ) : ℝ) ≤ (2+5*C)*(n:ℝ)^(7/3:ℝ) := by
  let y := (n:ℝ)^(1/3:ℝ)
  let K := ⌈y⌉₊
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hy1 : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hy0 : 0 < y := by linarith
  have hK : 0 < K := Nat.ceil_pos.2 hy0
  have hyK : y ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) ≤ 2*y := by
    have h := Nat.ceil_lt_add_one hy0.le
    change (⌈y⌉₊ : ℝ) ≤ _
    linarith
  have hcube : y^3 = (n:ℝ) := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hsmall : (n:ℝ)^2*((K:ℝ)^2)⁻¹ ≤ (n:ℝ)*y := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    calc (n:ℝ)^2 = (n:ℝ)*y*y^2 := by nlinarith [congrArg ((n:ℝ)*·) hcube]
         _ ≤ _ := by gcongr
  have hlog : 1 + Real.log n ≤ 4*y := by
    have hh := log_le_three_cuberoot hn
    change Real.log n ≤ 3*y at hh
    linarith
  have he : (n:ℝ)^(7/3:ℝ) = (n:ℝ)^2*y := by
    rw [show (7/3:ℝ) = 2 + 1/3 by norm_num, Real.rpow_add hn0]
    norm_num [y]
  rw [he]
  calc _ ≤ (n:ℝ)^2*K + (n:ℝ)*(C*(n:ℝ)^2*((K:ℝ)^2)⁻¹ + C*n*(1+Real.log n)) :=
           weighted_bound B w r n K C hC hK hweight hw hr hST
       _ = (n:ℝ)^2*K + (n:ℝ)*(C*((n:ℝ)^2*((K:ℝ)^2)⁻¹) + C*n*(1+Real.log n)) := by ring
       _ ≤ (n:ℝ)^2*(2*y) + (n:ℝ)*(C*((n:ℝ)*y) + C*n*(4*y)) := by gcongr
       _ = _ := by ring

end WeightedRichLines

end Erdos1087BoundSection1

section Erdos1087BoundSection2


/-! Coordinate forms of perpendicular bisectors and their incidence multiplicities. -/

namespace Erdos1087Scope.Bisectors

open Finset
open scoped Classical
open OMA1087

private theorem point_ext {a b : Plane} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
  ext i
  fin_cases i <;> assumption

private theorem dist_sq (x a : Plane) :
    dist x a ^ 2 = (x 0-a 0)^2 + (x 1-a 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq,sq_abs]

/-- Slope and intercept of the bisector of a nonhorizontal segment. -/
noncomputable def coeff (p q : Plane) : ℝ × ℝ :=
  let m := -(q 0-p 0)/(q 1-p 1)
  (m, (p 1 + q 1 - (p 0 + q 0) * m) / 2)

private theorem normal (p q : Plane) (h : p 1 ≠ q 1) :
    q 0-p 0+(coeff p q).1*(q 1-p 1) = 0 := by
  simp [coeff, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]

private theorem midpoint (p q : Plane) :
    q 1+p 1 = 2*(coeff p q).2+(p 0+q 0)*(coeff p q).1 := by
  dsimp [coeff]
  ring

theorem on_line {x p q : Plane} (h : p 1 ≠ q 1) (hd : dist x p = dist x q) :
    x 1 = (coeff p q).2 + x 0 * (coeff p q).1 := by
  have he := congrArg (fun r : ℝ => r^2) hd
  rw [dist_sq,dist_sq] at he
  have hz : (q 1-p 1)*(2*(x 1-(coeff p q).2-x 0*(coeff p q).1)) = 0 := by
    linear_combination he - (2*x 0-p 0-q 0)*normal p q h + (q 1-p 1)*midpoint p q
  have := (mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 h.symm)
  linarith

/-- Each point has at most one reflected partner for a prescribed bisector. -/
theorem reflected_partner {p q s : Plane} (hq : p 1 ≠ q 1) (hs : p 1 ≠ s 1)
    (h : coeff p q = coeff p s) : q = s := by
  let l := coeff p q
  have hq₁ := normal p q hq
  have hs₁ := normal p s hs
  have hq₂ := midpoint p q
  have hs₂ := midpoint p s
  rw [← h] at hs₁ hs₂
  have e : q 0 - s 0 + l.1*(q 1-s 1) = 0 := by
    dsimp [l]
    linarith
  have f : q 1 - s 1 - l.1*(q 0-s 0) = 0 := by
    dsimp [l]
    linarith
  have g : (1 + l.1^2) * (q 1-s 1) = 0 := by linear_combination f + l.1*e
  have h1 := sub_eq_zero.1 ((mul_eq_zero.1 g).resolve_left (by positivity))
  rw [h1,sub_self,mul_zero,add_zero] at e
  exact point_ext (sub_eq_zero.1 e) h1

private theorem on_vertical {x p q : Plane} (hpq : p ≠ q) (h : p 1 = q 1)
    (hd : dist x p = dist x q) : p 0 + q 0 = 2*x 0 := by
  have he := congrArg (fun r : ℝ => r^2) hd
  rw [dist_sq,dist_sq,h] at he
  have ht : (q 0 - p 0)*(2*x 0 - p 0 - q 0) = 0 := by linear_combination he
  have h0 : q 0 ≠ p 0 := fun hh => hpq (point_ext hh.symm h)
  linarith [(mul_eq_zero.1 ht).resolve_left (sub_ne_zero.2 h0)]

noncomputable def pairs (P : Finset Plane) :=
  (P ×ˢ P).filter (fun yz => yz.1 1 ≠ yz.2 1)

noncomputable def lines (P : Finset Plane) :=
  (pairs P).image (fun yz => coeff yz.1 yz.2)

noncomputable def weight (P : Finset Plane) (l : ℝ × ℝ) : ℕ :=
  ((pairs P).filter (fun yz => coeff yz.1 yz.2 = l)).card

noncomputable def richness (P : Finset Plane) (l : ℝ × ℝ) : ℕ :=
  (P.filter (fun x => x 1 = l.2 + x 0*l.1)).card

theorem sum_weights (P : Finset Plane) : ∑ l ∈ lines P, weight P l ≤ P.card^2 := by
  classical
  have hmap : ∀ u ∈ pairs P, coeff u.1 u.2 ∈ lines P := fun _ hu => mem_image_of_mem _ hu
  calc _ = (pairs P).card := (card_eq_sum_card_fiberwise hmap).symm
       _ ≤ (P ×ˢ P).card := card_filter_le _ _
       _ = _ := by simp [sq]

theorem weight_le (P : Finset Plane) (l : ℝ × ℝ) : weight P l ≤ P.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro u hu
    exact (mem_product.1 (mem_filter.1 (mem_filter.1 hu).1).1).1
  · rintro ⟨p,q⟩ hq ⟨p',s⟩ hs hh
    change p = p' at hh
    subst p'
    obtain ⟨hpq,hql⟩ := mem_filter.1 hq
    obtain ⟨hps,hsl⟩ := mem_filter.1 hs
    exact Prod.ext rfl (reflected_partner (mem_filter.1 hpq).2 (mem_filter.1 hps).2
      (hql.trans hsl.symm))

theorem duality (P : Finset Plane) :
    ∃ L : Finset (ℝ × ℝ), L.card = P.card ∧ ∀ l : ℝ × ℝ,
      richness P l = (L.filter (fun a => l.2 = a.1+l.1*a.2)).card := by
  classical
  let f (x : Plane) : ℝ × ℝ := (x 1, -(x 0))
  have hf : Function.Injective f := by
    intro x y h
    exact point_ext (neg_inj.1 (congrArg Prod.snd h)) (congrArg Prod.fst h)
  refine ⟨P.image f, card_image_of_injective _ hf, ?_⟩
  intro l
  rw [filter_image, card_image_of_injective _ hf]
  apply congrArg card
  ext x
  simp only [mem_filter, f]
  constructor <;> rintro ⟨hx,h⟩ <;> exact ⟨hx, by linarith⟩

theorem isosceles_le_weighted (P : Finset Plane) :
    (isoS P).card ≤ P.card^2 + ∑ l ∈ lines P, weight P l * richness P l := by
  classical
  let V := (isoS P).filter (fun t => t.1.1 1 = t.1.2 1)
  let N := (isoS P).filter (fun t => t.1.1 1 ≠ t.1.2 1)
  have hpart : V.card + N.card = (isoS P).card := card_filter_add_card_filter_not ..
  have hV : V.card ≤ (P ×ˢ P).card := by
    apply card_le_card_of_injOn (fun t : (Plane × Plane) × Plane => (t.1.1,t.2))
    · rintro ⟨⟨p,q⟩,x⟩ h
      change ((p,q),x) ∈ (isoS P).filter _ at h
      simp only [mem_filter, isoS, mem_product] at h
      exact mem_product.2 ⟨h.1.1.1.1.1,h.1.1.2⟩
    · rintro ⟨⟨p,q⟩,x⟩ hq ⟨⟨p',s⟩,x'⟩ hs h
      change (p,x) = (p',x') at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      change ((p,q),x) ∈ (isoS P).filter _ at hq
      change ((p,s),x) ∈ (isoS P).filter _ at hs
      simp only [mem_filter, isoS, mem_product] at hq hs
      have hq0 := on_vertical hq.1.1.1.2 hq.2 hq.1.2
      have hs0 := on_vertical hs.1.1.1.2 hs.2 hs.1.2
      exact Prod.ext (Prod.ext rfl (point_ext (by linarith) (hq.2.symm.trans hs.2))) rfl
  let f (u : Plane × Plane) := coeff u.1 u.2
  have hm : N ⊆ ((pairs P) ×ˢ P).filter
      (fun t => t.2 1 = (f t.1).2 + t.2 0 * (f t.1).1) := by
    rintro ⟨⟨p,q⟩,x⟩ h
    change ((p,q),x) ∈ (isoS P).filter _ at h
    simp only [mem_filter, isoS, mem_product] at h
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 h.1.1.1.1,h.2⟩,h.1.1.2⟩,
      on_line h.2 h.1.2⟩
  have hmap : ∀ u ∈ pairs P, f u ∈ lines P := fun _ hu => mem_image_of_mem _ hu
  have hN : N.card ≤ ∑ l ∈ lines P, weight P l * richness P l := by
    refine (card_le_card hm).trans_eq ?_
    rw [card_filter_prod (pairs P) P (fun u x => x 1 = (f u).2 + x 0*(f u).1)]
    change ∑ u ∈ pairs P, richness P (f u) = _
    rw [← sum_fiberwise_of_maps_to hmap (fun u => richness P (f u))]
    apply sum_congr rfl
    intro l _
    calc ∑ u ∈ (pairs P).filter (fun u => f u = l), richness P (f u)
          = ∑ _ ∈ (pairs P).filter (fun u => f u = l), richness P l :=
            sum_congr rfl (fun u hu => congrArg _ (mem_filter.1 hu).2)
         _ = _ := by simp [weight,f]
  rw [← hpart]
  exact Nat.add_le_add (by simpa [sq] using hV) hN

end Erdos1087Scope.Bisectors

end Erdos1087BoundSection2

section Erdos1087BoundSection3


/-! The Pach–Sharir exponent for isosceles triangles and its application
to the frozen Erdős–Purdy problem. -/

namespace Erdos1087Scope
open Finset Filter
open scoped Classical

theorem isosceles_seven_thirds :
    ∃ C > (0 : ℝ), ∀ P : Finset Plane, 0 < P.card →
      ((OMA1087.isoS P).card : ℝ) ≤ C*(P.card:ℝ)^(7/3:ℝ) := by
  classical
  obtain ⟨C, hC, hST⟩ := GuthKatzIncidence.szemeredi_trotter_of_borsuk_ulam guthKatz_odd_zero
  refine ⟨3 + 5*C, by linarith, ?_⟩
  intro P hP
  obtain ⟨L, hL, hdual⟩ := Bisectors.duality P
  have hr (k : ℕ) (hk : 2 ≤ k) :
      (((Bisectors.lines P).filter (fun l => k ≤ Bisectors.richness P l)).card : ℝ) ≤
        C / (k:ℝ)^3 * (P.card:ℝ)^2 + C/k*P.card := by
    rw [← hL]
    apply hST L _ k hk
    intro l hl
    rw [← hdual l]
    exact (mem_filter.1 hl).2
  have hb := WeightedRichLines.weighted_bound_cuberoot (Bisectors.lines P)
    (Bisectors.weight P) (Bisectors.richness P) P.card C (by linarith) hP
    (Bisectors.sum_weights P) (fun l _ => Bisectors.weight_le P l)
    (fun _ _ => card_filter_le ..) hr
  have hi : ((OMA1087.isoS P).card : ℝ) ≤ (P.card:ℝ)^2 +
      ((∑ l ∈ Bisectors.lines P, Bisectors.weight P l * Bisectors.richness P l : ℕ) : ℝ) := by
    exact_mod_cast Bisectors.isosceles_le_weighted P
  have hn : 1 ≤ (P.card:ℝ) := by exact_mod_cast hP
  have hq : (P.card:ℝ)^2 ≤ (P.card:ℝ)^(7/3:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  linarith

theorem upper_ten_thirds :
    ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop, (Erdos1087.f n : ℝ) ≤ D*(n:ℝ)^(10/3:ℝ) := by
  obtain ⟨C, hC, hE⟩ := equal_distance_energy
  obtain ⟨B, hB, hIso⟩ := isosceles_seven_thirds
  refine ⟨B + 3*C, by positivity, ?_⟩
  filter_upwards [hE, eventually_ge_atTop 1] with n he hn
  obtain ⟨P, hP, hF⟩ := f_attained n
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hi := hIso P (by omega)
  have hd : (disjointCount P : ℝ) ≤ C*(n:ℝ)^3*Real.log n := by
    calc (disjointCount P : ℝ) ≤ _ := by exact_mod_cast disjointCount_le_energy P
         _ ≤ C*(n:ℝ)^3*Real.log n := he P hP
  have hsum : (Erdos1087.f n : ℝ) ≤ ((OMA1087.isoS P).card : ℝ)*(n:ℝ)+(disjointCount P:ℝ) := by
    exact_mod_cast (by simpa [hP,hF] using degenerateCount_le_iso_disjoint P)
  have hlog := WeightedRichLines.log_le_three_cuberoot (n := n) hn
  rw [hP] at hi
  have ep : (n:ℝ)^(10/3:ℝ) = (n:ℝ)^(7/3:ℝ) * n := by
    rw [show (10/3:ℝ) = 7/3+1 by norm_num, Real.rpow_add_one hpos.ne']
  have ep' : (n:ℝ)^(10/3:ℝ) = (n:ℝ)^3 * (n:ℝ)^(1/3:ℝ) := by
    rw [show (10/3:ℝ) = 3+1/3 by norm_num, Real.rpow_add hpos]
    norm_num
  have his := mul_le_mul_of_nonneg_right hi hpos.le
  have hds := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C*(n:ℝ)^3 by positivity)
  nlinarith only [hsum, his, hd, hds, congrArg (B * ·) ep, congrArg (C * ·) ep']

theorem frozen_iff_exponent_below_one_third :
    Frozen ↔ ∀ ε > (0 : ℝ), ε < 1/3 →
      ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (Erdos1087.f n : ℝ) ≤ C*(n:ℝ)^(3+ε) := by
  refine ⟨fun hf ε hε _ => hf.2 ε hε, ?_⟩
  intro h
  apply frozen_iff_small_exponents.2
  intro ε hε _
  by_cases hsmall : ε < 1/3
  · exact h ε hε hsmall
  obtain ⟨C,hC,hU⟩ := upper_ten_thirds
  refine ⟨C,hC,?_⟩
  filter_upwards [hU,eventually_ge_atTop 1] with n hn hn1
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)

end Erdos1087Scope

end Erdos1087BoundSection3
