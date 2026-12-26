import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCycleLead

namespace SFD.Alt
noncomputable section
open Polynomial
open Matrix Finset
variable {K : Type*} [Field K]

variable {f a b c J l d L s t η : K[X]} {A N B : Mat K[X]} {m : ℕ}

structure Local (f a b c L s t J l d η : K[X]) (A B : Mat K[X]) : Prop where
  irr : Irreducible f
  da : f ∣ a
  db : f ∣ b
  dc : f ∣ c
  na : ¬ f^2 ∣ a
  nb : ¬ f^2 ∣ b
  nc : ¬ f^2 ∣ c
  nL : ¬ f ∣ L
  scale : f^2 ∣ L*a-η*b
  ns : ¬ f ∣ s
  nt : ¬ f ∣ t
  nd : ¬ f ∣ d
  odd : ¬ f ∣ t*(d-2*J)-s*η*(2*l-d)
  A0 : ∀ i : I, f ∣ A 0 i - if i=0 then s else 0
  A1 : ∀ i : I, f ∣ A 1 i - if i=1 then t else 0
  B0 : f^2 ∣ B 0 2 - J*b
  B1 : f^2 ∣ B 1 2 - l*a
  B2 : f^2 ∣ B 2 2 - d

lemma lead_nonzero [CharZero K] (hf : Irreducible f) (ha : ¬ f ∣ a)
    (hb : ¬ f ∣ b) (hc : ¬ f ∣ c) (hL : ¬ f ∣ L) (hs : ¬ f ∣ s) (ht : ¬ f ∣ t)
    (hd : ¬ f ∣ d) (he : f ∣ L*a-η*b) (ho : ¬ f ∣ t*(d-2*J)-s*η*(2*l-d))
    (i j : I) (hij : i ≠ j) :
    ¬ f ∣ t * leading a b c J l d i j 1 - L*(s * leading a b c J l d i j 0) := by
  have h2 : ¬ f ∣ 2 := by
    have hh := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0)))
    rw [show (2:K[X]) = C 2 by rw [map_ofNat]] 
    exact fun h => hf.not_dvd_one (h.trans hh.dvd)
  have h01 : ¬ f ∣ t*(c*b*(d-2*J)) - L*(s*(c*a*(2*l-d))) := by
    intro h
    have haux := dvd_add h (he.mul_right (s*c*(2*l-d)))
    apply hf.prime.not_dvd_mul (hf.prime.not_dvd_mul hc hb) ho
    convert haux using 1; ring
  have h02 := hf.prime.not_dvd_mul hL
    (hf.prime.not_dvd_mul hs (hf.prime.not_dvd_mul (hf.prime.not_dvd_mul h2 hb) hd))
  have h12 := hf.prime.not_dvd_mul ht (hf.prime.not_dvd_mul (hf.prime.not_dvd_mul h2 ha) hd)
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact h01
  · simpa [leading] using h02
  · intro h
    apply h01
    apply dvd_neg.mp
    convert h using 1
    simp [leading];ring
  · simpa [leading] using h12
  · simpa [leading] using h02
  · simpa [leading] using h12

lemma row_lift {r : I} {H : I → K[X]} (h : ∀ i, f^(m+1) ∣ (N*B) i 2 - f^m*H i)
    (hA : ∀ i : I, f ∣ A r i - if i=r then s else 0) :
    f^(m+1) ∣ (A*N*B) r 2 - f^m*(s*H r) := by
  rw [mul_assoc,Matrix.mul_apply]
  have hs : f^m*(s*H r) = ∑ i : I, f^m*((if i=r then s else 0) * H i) := by simp
  rw [hs,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun i _ => ?_)
  have haux := dvd_add ((h i).mul_left (A r i)) ((mul_dvd_mul (dvd_refl (f^m)) (hA i)).mul_right (H i))
  rw [pow_succ] at haux ⊢
  convert haux using 1;ring

lemma Local.law [CharZero K] (h : Local f a b c L s t J l d η A B) (i j : I) (hij : i ≠ j) :
    let N := cycle a b c i j
    (∀ p, f^level i j ∣ (N*B) p 2) ∧
      ¬ f^(level i j+1) ∣ (A*N*B) 1 2 - L*(A*N*B) 0 2 := by
  obtain ⟨x,rfl⟩ := h.da
  obtain ⟨y,rfl⟩ := h.db
  obtain ⟨z,rfl⟩ := h.dc
  have hf := h.irr.ne_zero
  have h0 := h.na;have h1 := h.nb;have h2 := h.nc
  have hh := h.scale
  rw [show L*(f*x)-η*(f*y) = f*(L*x-η*y) by ring] at hh
  rw [pow_two,mul_dvd_mul_iff_left hf] at h0 h1 h2 hh
  have hne := lead_nonzero h.irr h0 h1 h2 h.nL h.ns h.nt h.nd hh h.odd i j hij
  have h' := lead_entry (c:=z) i j hij h.B0 h.B1 h.B2
  intro N
  constructor
  · intro p
    have hd := (pow_dvd_pow f (Nat.le_succ _)).trans (h' p)
    have he := dvd_add hd (dvd_mul_right (f^level i j) (leading x y z J l d i j p))
    rw [sub_add_cancel] at he;exact he
  intro hdiv
  have hd := dvd_sub (row_lift h' h.A1) ((row_lift h' h.A0).mul_left L)
  have he := dvd_sub hdiv hd
  apply hne
  apply (mul_dvd_mul_iff_left (pow_ne_zero (level i j) hf)).mp
  rw [pow_succ] at he
  unfold N at he
  convert he using 1;ring

theorem Local.shapes [CharZero K] (h : Local f a b c L s t J l d η A B) (i j : I)
    (hij : i ≠ j) (hm : 2 ≤ m) :
    let W := window m A (cycle a b c i j) B
    (∀ r, Shape f (level i j) (W r 2)) ∧
    (∀ r, Shape f (level i j) (W r 2 - C L * W 0 2)) ∧
    ¬ f^(level i j+1) ∣ (W 1 2 - C L * W 0 2).coeff 1 := by
  intro W
  obtain ⟨hb,hl⟩ := h.law i j hij
  have hn := cycle_div h.da h.db h.dc i j
  have hs := window_shape hm hn hb A
  refine ⟨hs,?_,window_lead hm hn hb hl⟩
  intro r
  constructor
  · rw [coeff_sub,coeff_C_mul]
    exact dvd_sub (hs r).1 ((hs 0).1.mul_left _)
  intro k hk
  rw [coeff_sub,coeff_C_mul]
  exact dvd_sub ((hs r).2 k hk) (((hs 0).2 k hk).mul_left _)

theorem cycle_eval [CharZero K] (ha : f ∣ a) (hb : f ∣ b) (hc : f ∣ c)
    (i j : I) (m n : ℕ) (A B : Mat K[X]) (r s : I) :
    f^m ∣ (window m A (cycle a b c i j) B r s).eval (n:K[X]) -
      (A*((refl a b c i * refl a b c j)^2)^n*B) r s := by
  have h := windowR_eval (K:=K) (cycle_div ha hb hc i j) m n A B r s
  simpa only [window,cycle,sub_add_cancel] using h

end
end SFD.Alt
