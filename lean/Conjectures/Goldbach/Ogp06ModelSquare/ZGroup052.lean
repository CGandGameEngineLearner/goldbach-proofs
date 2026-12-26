import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup051
import Conjectures.Goldbach.Anon03Single.AsIAP

-- LinearClass
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

def solves (l : ℤ) (p d t : ℕ) : Prop := (d:ℤ) ∣ (p:ℤ)*t-l

def residue (d : ℕ) (E : ℕ → Prop) := ∃ r : ℕ, ∀ t, E t ↔ t ≡ r [MOD d]

lemma solves_class (hd : 0 < d) (hp : p.Coprime d) (l : ℤ) : residue d (solves l p d) := by
  let : NeZero d := ⟨hd.ne'⟩
  let r := ((p:ZMod d)⁻¹ * (l:ZMod d)).val
  have hr : (p:ZMod d) * r = (l:ZMod d) := by
    rw [show (r:ZMod d) = _ from ZMod.natCast_zmod_val _,← mul_assoc,
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p d).mpr hp),one_mul]
  refine ⟨r,fun t => ?_⟩
  rw [solves,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,sub_eq_zero,← hr]
  constructor
  · intro h
    apply Nat.ModEq.cancel_left_of_coprime hp.symm.gcd_eq_one (a:=t) (b:=r)
    rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul]
  · intro h
    rw [(ZMod.natCast_eq_natCast_iff t r d).mpr h]

lemma residue.join (h : residue a E) (g : residue b F) (ht : ∃ t, E t ∧ F t) :
    residue (a.lcm b) (fun t => E t ∧ F t) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := g
  obtain ⟨u,hu,hv⟩ := ht
  have hu' := (hr _).mp hu
  have hv' := (hs _).mp hv
  refine ⟨u,fun t => ?_⟩
  dsimp only
  rw [hr,hs,← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1.trans hu'.symm,h2.trans hv'.symm⟩,
    fun ⟨h1,h2⟩ => ⟨h1.trans hu',h2.trans hv'⟩⟩

lemma residue.crt (h : residue a E) (g : residue b F) (hc : a.Coprime b) :
    residue (a*b) (fun t => E t ∧ F t) := by
  rw [← hc.lcm_eq_mul]
  apply h.join g
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder' (show u ≡ v [MOD a.gcd b] by
    rw [hc.gcd_eq_one];simp [Nat.ModEq,Nat.mod_one])
  exact ⟨t,(hu t).mpr ht,(hv t).mpr ht'⟩

lemma compatible (hh : l.natAbs.Coprime (b.gcd e)) (ht : solves l p b t)
    (hu : solves l q e t) : (b.gcd e:ℕ) ∣ ((p:ℤ)-q).natAbs := by
  have hv := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left b e)) ht
  have hw := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right b e)) hu
  have h1 := dvd_sub (dvd_mul_of_dvd_left hw (p:ℤ)) (dvd_mul_of_dvd_left hv (q:ℤ))
  rw [show ((q:ℤ)*t-l)*p - (p*t-l)*q = (p-q) * (-l) by ring] at h1
  have h2 := Int.natAbs_dvd_natAbs.mpr h1
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_neg] at h2
  exact hh.symm.dvd_of_dvd_mul_right h2
end Center

end DM
end

-- ResidueArea
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open private ASingle.TI.weighted_class from Conjectures.Goldbach.Anon03Single.AsIAP

def area (N : ℕ) (E : ℕ → Prop) :=
  ∑ t ∈ Icc 1 N, if E t then (t:ℝ) else 0

def mass (N : ℕ) := ∑ t ∈ Icc 1 N, (t:ℝ)

lemma mass_nn (N : ℕ) : 0 ≤ mass N := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma mass_le (N : ℕ) : mass N ≤ (N:ℝ)^2 := by
  refine (sum_le_sum (s:=Icc 1 N) (g:=fun _ => (N:ℝ)) (f:=Nat.cast)
    (fun t ht => Nat.cast_le.mpr (mem_Icc.mp ht).2)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,pow_two]

lemma residue.area (he : residue d E) (hd : 0 < d) (N : ℕ) :
    |Center.area N E - mass N/d| ≤ N := by
  obtain ⟨r,hr⟩ := he
  have hh : Center.area N E = ∑ t ∈ Icc 1 N, if t ≡ r [MOD d] then (t:ℝ) else 0 :=
    sum_congr rfl fun t _ => by simp only [hr]
  rw [hh]
  exact ASingle.TI.weighted_class hd r N

variable {G : ℕ → Prop}

def joint (E F : ℕ → Prop) := fun t => E t ∧ F t

def feasible (F G : ℕ → Prop) := ∃ t, F t ∧ G t

lemma area_null (h : ∀ t, ¬ E t) (N : ℕ) : area N E = 0 :=
  sum_eq_zero fun t _ => ite_eq_right (h t)

lemma area_pair (ha : 0 < A) (hb : 0 < b) (he : 0 < e) (hc : A.Coprime (b.lcm e))
    (h : residue A E) (hf : residue b F) (hg : residue e G) (N : ℕ) :
    |area N (joint E (joint F G)) -
      (if feasible F G then mass N / (A*(b.lcm e:ℝ)) else 0)| ≤ N := by
  split
  next ht =>
    rw [← Nat.cast_mul]
    exact (h.crt (hf.join hg ht) hc).area (Nat.mul_pos ha (Nat.lcm_pos hb he)) N
  next ht =>
    rw [area_null (E:=joint E (joint F G)) (fun t he => ht ⟨t,he.2⟩),sub_zero,abs_zero]
    exact Nat.cast_nonneg _

def diff (N b e : ℕ) (E F G : ℕ → Prop) :=
  area N (joint E (joint F G)) - area N (joint E F) / e -
    area N (joint E G) / b + area N E / ((b:ℝ)*e)

lemma small_err {v z : ℝ} (h : |v-z| ≤ (N:ℝ)) (hx : 1 ≤ x) :
    |v/x-z/x| ≤ N := by
  rw [← sub_div,abs_div,abs_of_nonneg (zero_le_one.trans hx)]
  exact (div_le_self (abs_nonneg _) hx).trans h

lemma combine_err {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h1 : |a₁-b₁| ≤ x) (h2 : |a₂-b₂| ≤ x) (h3 : |a₃-b₃| ≤ x) (h4 : |a₄-b₄| ≤ x) :
    |a₁-a₂-a₃+a₄-(b₁-b₂-b₃+b₄)| ≤ 4*x := by
  rw [abs_le] at *
  constructor <;> linarith
end Center

end DM
end

-- Discrepancy
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

variable {G : ℕ → Prop}

def bit (h : Prop) : ℝ := if h then 1 else 0

lemma bit_nn (h : Prop) : 0 ≤ bit h := by unfold bit;split <;> norm_num

lemma bit_le (h : Prop) : bit h ≤ 1 := by unfold bit;split <;> norm_num

def bias (b e : ℕ) (F G : ℕ → Prop) := bit (feasible F G) - 1/(b.gcd e:ℝ)

lemma product_lcm (b e : ℕ) : (b:ℝ)*e = (b.gcd e:ℝ)*(b.lcm e:ℝ) :=
  by exact_mod_cast (Nat.gcd_mul_lcm b e).symm

lemma center_ident (A b e : ℕ) (M : ℝ) (F G : ℕ → Prop) :
    (if feasible F G then M/(A*(b.lcm e:ℝ)) else 0) - M/(A*(b:ℝ))/e -
      M/(A*(e:ℝ))/b + M/A/((b:ℝ)*e) = M/(A*(b.lcm e:ℝ)) * bias b e F G := by
  rw [div_div,div_div,div_div,mul_assoc,mul_assoc (↑A:ℝ) (↑e:ℝ),
    mul_comm (↑e:ℝ) (↑b:ℝ),product_lcm b e,bias,bit]
  split <;> simp only [div_eq_mul_inv,mul_inv] <;> ring

lemma discrepancy (ha : 0 < A) (hb : 0 < b) (he : 0 < e) (hc : A.Coprime (b.lcm e))
    (h : residue A E) (hf : residue b F) (hg : residue e G) (N : ℕ) :
    |diff N b e E F G - mass N / (A*(b.lcm e:ℝ)) * bias b e F G| ≤ 4*N := by
  have h1 := area_pair ha hb he hc h hf hg N
  have h2 := (h.crt hf (hc.of_dvd_right (Nat.dvd_lcm_left _ _))).area (Nat.mul_pos ha hb) N
  have h3 := (h.crt hg (hc.of_dvd_right (Nat.dvd_lcm_right _ _))).area (Nat.mul_pos ha he) N
  rw [Nat.cast_mul] at h2 h3
  rw [← center_ident]
  exact combine_err h1 (small_err h2 (by exact_mod_cast he))
    (small_err h3 (by exact_mod_cast hb))
    (small_err (h.area ha N) (by exact_mod_cast Nat.mul_pos hb he))

def rare (w n B : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ w < r ∧ r ∣ n ∧ r ∣ B

def penalty (w n B : ℕ) := 1/(w:ℝ) + bit (rare w n B)

lemma penalty_nn (w n B : ℕ) : 0 ≤ penalty w n B :=
  (add_nonneg (by positivity) (bit_nn _))

lemma penalty_le (hw : 0 < w) (n B : ℕ) : penalty w n B ≤ 2 := by
  have he : (1:ℝ) ≤ w := by exact_mod_cast hw
  exact (add_le_add (div_le_self zero_le_one he) (bit_le _)).trans_eq (by norm_num)

lemma residue.exists (h : residue d E) : ∃ t, E t := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(hr r).mpr (Nat.ModEq.refl _)⟩

def apart (p q : ℕ) := ((p:ℤ)-q).natAbs

lemma bias_le (hw : 0 < w) (hb : 0 < b) (hr : Rough w b) (hh : l.natAbs.Coprime b)
    (hf : residue b (solves l p b)) (hg : residue e (solves l q e)) :
    |bias b e (solves l p b) (solves l q e)| ≤ penalty w (apart p q) (b.lcm e) := by
  by_cases hc : b.Coprime e
  · have ht : feasible (solves l p b) (solves l q e) := (hf.crt hg hc).exists
    rw [bias,bit,ite_eq_left ht,hc.gcd_eq_one,Nat.cast_one,div_one,sub_self,abs_zero]
    exact penalty_nn _ _ _
  obtain ⟨r,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have ht := hr r (hp.mem_primeFactors hd hb.ne')
  have hm := Nat.dvd_gcd hd he
  have hw' : (w:ℝ) ≤ b.gcd e := by
    exact_mod_cast ht.le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hb) hm)
  have h1 : 1/(b.gcd e:ℝ) ≤ 1/w := one_div_le_one_div_of_le (by positivity) hw'
  have hu : bit (feasible (solves l p b) (solves l q e)) ≤ bit (rare w (apart p q) (b.lcm e)) := by
    unfold bit
    split
    next hy =>
      obtain ⟨t,h1,h2⟩ := hy
      have hd' := compatible (hh.of_dvd_right (Nat.gcd_dvd_left b e)) h1 h2
      exact (ite_eq_left (show rare w (apart p q) (b.lcm e) from
        ⟨r,hp,ht,dvd_trans hm hd',dvd_trans hd (Nat.dvd_lcm_left _ _)⟩)).ge
    exact bit_nn _
  unfold bias penalty
  rw [abs_le]
  constructor
  · linarith [bit_nn (feasible (solves l p b) (solves l q e)),
      bit_nn (rare w (apart p q) (b.lcm e))]
  · linarith [show 0 ≤ 1/(b.gcd e:ℝ) by positivity,show (0:ℝ) ≤ 1/w by positivity]

end Center

end DM
end

-- CenteredPair
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

def kernel (l : ℤ) (p t a b : ℕ) :=
  bit (solves l p a t) * (bit (solves l p b t) - 1/(b:ℝ))

lemma bit_and (h g : Prop) : bit (h ∧ g) = bit h * bit g := by
  by_cases hh : h <;> simp [bit,hh]

lemma area_eq (N : ℕ) (E : ℕ → Prop) :
    area N E = ∑ t ∈ Icc 1 N, (t:ℝ) * bit (E t) := by
  simp only [area,bit,mul_ite,mul_one,mul_zero]

lemma kernel_pair (N a b d e : ℕ) (l : ℤ) (p q : ℕ) :
    ∑ t ∈ Icc 1 N, (t:ℝ) * kernel l p t a b * kernel l q t d e =
      diff N b e (joint (solves l p a) (solves l q d)) (solves l p b) (solves l q e) := by
  simp only [diff,area_eq,sum_div,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [joint,bit_and,kernel,div_eq_mul_inv,mul_inv]
  ring

lemma bound_diff (h : residue A E) (ha : 0 < A) (hb : 0 < b) (he : 0 < e)
    (hc : A.Coprime (b.lcm e)) (hw : 0 < w) (hr : Rough w b) (hh : l.natAbs.Coprime b)
    (hf : residue b (solves l p b)) (hg : residue e (solves l q e)) (N : ℕ) :
    |diff N b e E (solves l p b) (solves l q e)| ≤
      4*N + (N:ℝ)^2 * (1/(A:ℝ)) * (penalty w (apart p q) (b.lcm e)/(b.lcm e:ℝ)) := by
  have hm := mass_nn N
  have hd := discrepancy ha hb he hc h hf hg N
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hd)).trans
    (add_le_add_right ?_ _)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ mass N / (A*(b.lcm e:ℝ)))]
  refine (mul_le_mul (div_le_div_of_nonneg_right (mass_le N) (by positivity))
    (bias_le hw hb hr hh hf hg) (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma kernel_bound (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hc : (a.lcm d).Coprime (b.lcm e)) (hw : 0 < w) (hr : Rough w b) (hh : l.natAbs.Coprime b)
    (hpa : p.Coprime a) (hpb : p.Coprime b) (hqd : q.Coprime d) (hqe : q.Coprime e)
    (N : ℕ) :
    |∑ t ∈ Icc 1 N, (t:ℝ) * kernel l p t a b * kernel l q t d e| ≤
      4*N + (N:ℝ)^2 * (1/(a.lcm d:ℝ)) * (penalty w (apart p q) (b.lcm e)/(b.lcm e:ℝ)) := by
  by_cases ht : feasible (solves l p a) (solves l q d)
  · rw [kernel_pair]
    exact bound_diff ((solves_class ha hpa l).join (solves_class hd hqd l) ht)
      (Nat.lcm_pos ha hd) hb he hc hw hr hh (solves_class hb hpb l) (solves_class he hqe l) N
  have hz : ∀ t, kernel l p t a b = 0 ∨ kernel l q t d e = 0 := by
    intro t
    by_cases hu : solves l p a t
    · right
      have hv : ¬solves l q d t := fun h => ht ⟨t,hu,h⟩
      simp [kernel,bit,hv]
    left
    simp [kernel,bit,hu]
  rw [sum_eq_zero (fun t _ => by rcases hz t with h|h <;> simp [h]),abs_zero]
  have := penalty_nn w (apart p q) (b.lcm e)
  positivity
end Center

end DM
end

-- LCMCount
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open Sound (pop)

def fourth (N : ℕ) := pop (Ioc 0 N) (fun m => tau m ^ 4)

lemma fourth_nn (N : ℕ) : 0 ≤ fourth N := pop_nn (tau_mul 4) _

lemma lcm_sum (hS : S ⊆ Ioc 0 R) (hV : ∀ n, 0 ≤ V n) (hW : ∀ n ∈ S, |W n| ≤ C*tau n) :
    ∑ a ∈ S, ∑ d ∈ S, |W a| * |W d| * V (a.lcm d) ≤
      C^2 * ∑ m ∈ Ioc 0 (R^2), tau m ^ 4 * V m := by
  let F := fun i : ℕ × ℕ => Nat.lcm i.1 i.2
  have h1 (i : ℕ × ℕ) (hi : i ∈ S ×ˢ S) : F i ∈ Ioc 0 (R^2) := by
    obtain ⟨ha,hd⟩ := mem_product.mp hi
    obtain ⟨ha',ha⟩ := mem_Ioc.mp (hS ha)
    obtain ⟨hd',hd⟩ := mem_Ioc.mp (hS hd)
    exact mem_Ioc.mpr ⟨Nat.lcm_pos ha' hd', (Nat.le_of_dvd (Nat.mul_pos ha' hd')
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans
        ((Nat.mul_le_mul ha hd).trans_eq (pow_two R).symm)⟩
  rw [← sum_product',← sum_fiberwise_of_maps_to h1,mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm0 := (mem_Ioc.mp hm).1
  let G := (S ×ˢ S).filter fun i => F i = m
  have hs : G ⊆ m.divisors ×ˢ m.divisors := by
    intro i hi
    have he := (mem_filter.mp hi).2
    rw [← he]
    have hu : F i ≠ 0 := by omega
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _,hu⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _,hu⟩⟩
  have hc : (G.card:ℝ) ≤ tau m ^ 2 := by
    rw [tau,pow_two,← Nat.cast_mul,← card_product]
    exact Nat.cast_le.mpr (card_le_card hs)
  refine (sum_le_sum (g:=fun _ => C^2 * tau m ^ 2 * V m) (fun i hi => ?_)).trans ?_
  · have he : Nat.lcm i.1 i.2 = m := (mem_filter.mp hi).2
    obtain ⟨h2,h3⟩ := mem_product.mp (mem_filter.mp hi).1
    obtain ⟨h4,h5⟩ := mem_product.mp (hs hi)
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (hV _)
    have hx := hW _ h2
    refine (mul_le_mul hx (hW _ h3) (abs_nonneg _) ((abs_nonneg _).trans hx)).trans ?_
    rw [mul_mul_mul_comm,pow_two C,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (tau_mono hm0 (Nat.mem_divisors.mp h4).1)
      (tau_mono hm0 (Nat.mem_divisors.mp h5).1) (tau_nn _) (tau_nn _)) (mul_self_nonneg _)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hV _))).trans_eq (by ring)
end Center

end DM
end

-- RareLcm
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open Sound (pop)

lemma tau_prime (hp : p.Prime) (m : ℕ) : tau (p*m) ≤ 2*tau m := by
  have hu : (p*m).divisors ⊆ m.divisors ∪ (m.divisors.image (p*·)) := by
    intro a ha
    obtain ⟨hd,he⟩ := Nat.mem_divisors.mp ha
    have hm := right_ne_zero_of_mul he
    by_cases h : p ∣ a
    · obtain ⟨b,rfl⟩ := h
      exact mem_union_right _ (mem_image.mpr
        ⟨b,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd,hm⟩,rfl⟩)
    exact mem_union_left _ (Nat.mem_divisors.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd,hm⟩)
  rw [two_mul,tau,tau,← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)))

lemma fourth_mult (hp : p.Prime) (N : ℕ) :
    ∑ m ∈ Ioc 0 N with p ∣ m, tau m ^ 4 / m ≤ 16/(p:ℝ) * fourth N := by
  rw [Mark.sum_multiples hp.pos N (fun m _ => tau m ^ 4 / (m:ℝ)),fourth,pop,mul_sum]
  have ht : Ioc 0 (N/p) ⊆ Ioc 0 N := Ioc_subset_Ioc_right (Nat.div_le_self _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity))
  refine sum_le_sum fun d _ => ?_
  rw [Nat.cast_mul,div_mul_div_comm]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (tau_nn _) (tau_prime hp d) 4).trans_eq (by ring)) (by positivity)

lemma rare_count (hw : 0 < w) (hn : 0 < n) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, tau m ^ 4 * (bit (rare w n m) / m) ≤
      (2*Real.log n) * (16/w*fourth N) := by
  let S := n.primeFactors.filter (fun p => w < p)
  have hc : (S.card:ℝ) ≤ 2*Real.log n := by
    have hs : S ⊆ Mark.hits n.primeFactors n := fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(Nat.mem_primeFactors.mp (mem_filter.mp h).1).2.1⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (Mark.card hn
      (fun p hp => (Nat.mem_primeFactors.mp hp).1))
  have hz := fourth_nn N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  have h (p : ℕ) (hp : p ∈ S) :
      ∑ m ∈ Ioc 0 N, (if p ∣ m then tau m ^ 4 / m else 0) ≤ 16/w*fourth N := by
    rw [← sum_filter]
    obtain ⟨he,hh⟩ := mem_filter.mp hp
    exact (fourth_mult (Nat.mem_primeFactors.mp he).1 N).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.cast_le.mpr hh.le)) hz)
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_comm]
  refine sum_le_sum fun m _ => ?_
  have h1 (p : ℕ) (_ : p ∈ S) : 0 ≤ (if p ∣ m then tau m ^ 4 / m else 0) := by
    split <;> positivity
  rw [bit]
  split
  next he =>
    obtain ⟨p,hp,hh,hd,hm⟩ := he
    rw [mul_one_div]
    exact le_trans (by rw [ite_eq_left hm]) (single_le_sum h1
      (show p ∈ S from mem_filter.mpr ⟨hp.mem_primeFactors hd hn.ne',hh⟩))
  rw [zero_div,mul_zero]
  exact sum_nonneg h1

lemma penalty_sum (hw : 0 < w) (hn : 0 < n) (hh : n ≤ H) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, tau m ^ 4 * (penalty w n m / m) ≤
      ((1+32*Real.log H)/w) * fourth N := by
  simp only [penalty,add_div,mul_add,sum_add_distrib]
  have he : 2*Real.log n ≤ 2*Real.log H := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hh)) (by norm_num)
  have hf := fourth_nn N
  have h1 : ∑ m ∈ Ioc 0 N, tau m ^ 4 * ((1/w:ℝ) / m) = 1/w * fourth N := by
    rw [fourth,pop,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [h1]
  refine (add_le_add_right ((rare_count hw hn N).trans
    (mul_le_mul_of_nonneg_right he (by positivity))) _).trans_eq ?_
  ring

lemma penalty_loose (hw : 0 < w) (n N : ℕ) :
    ∑ m ∈ Ioc 0 N, tau m ^ 4 * (penalty w n m / m) ≤ 2 * fourth N := by
  rw [fourth,pop,mul_sum]
  refine sum_le_sum fun m _ => ?_
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (penalty_le hw n m) (Nat.cast_nonneg m))
    (pow_nonneg (tau_nn m) 4)).trans_eq (by ring)

end Center

end DM
end

-- Arrays
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

structure Coefs (R : ℕ) (C : ℝ) (S : Finset ℕ) (W : ℕ → ℝ) : Prop where
  sub : S ⊆ Ioc 0 R
  nn : 0 ≤ C
  bound : ∀ n ∈ S, |W n| ≤ C*tau n

lemma Coefs.pos (h : Coefs R C S W) (hn : n ∈ S) : 0 < n := (mem_Ioc.mp (h.sub hn)).1

lemma Coefs.large (h : Coefs R C S W) (he : R ≤ H) : S ⊆ Ioc 0 H :=
  h.sub.trans (Ioc_subset_Ioc_right he)

lemma Coefs.stock (h : Coefs R C S W) : ∑ a ∈ S, |W a| ≤ C*R^2 := by
  have hh : (S.card:ℝ) ≤ R := by
    have hc := card_le_card h.sub
    rw [Nat.card_Ioc,Nat.sub_zero] at hc
    exact_mod_cast hc
  have hc := h.nn
  refine (sum_le_sum (g:=fun _ => C*R) (fun n hn => ?_)).trans ?_
  · have he : tau n ≤ R :=
      Nat.cast_le.mpr ((Nat.card_divisors_le_self _).trans (mem_Ioc.mp (h.sub hn)).2)
    exact (h.bound _ hn).trans (mul_le_mul_of_nonneg_left he hc)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

def tensor (W V : ℕ → ℝ) (i : ℕ × ℕ) := W i.1 * V i.2

def rows (S T : Finset ℕ) (W V : ℕ → ℝ) (l : ℤ) (p t : ℕ) :=
  ∑ i ∈ S ×ˢ T, tensor W V i * kernel l p t i.1 i.2

def dual (S : Finset ℕ) (W U : ℕ → ℝ) :=
  ∑ a ∈ S, ∑ d ∈ S, |W a| * |W d| * U (a.lcm d)

lemma dual_nn (S : Finset ℕ) (W : ℕ → ℝ) (h : ∀ n, 0 ≤ U n) : 0 ≤ dual S W U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (h _)

lemma tensor_sum (S T : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    ∑ i ∈ S ×ˢ T, ∑ j ∈ S ×ˢ T, f i.1 j.1 * g i.2 j.2 =
      (∑ a ∈ S, ∑ d ∈ S, f a d) * (∑ b ∈ T, ∑ e ∈ T, g b e) := by
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product,sum_mul]
  exact sum_congr rfl fun d _ => by rw [mul_sum]

lemma tensor_bound (hc : Coefs R C S W) (hd : Coefs R C T V) :
    ∑ i ∈ S ×ˢ T, ∑ j ∈ S ×ˢ T, |tensor W V i| * |tensor W V j| ≤ C^4 * (R:ℝ)^8 := by
  have he : ∑ i ∈ S ×ˢ T, |tensor W V i| =
      (∑ a ∈ S, |W a|) * (∑ b ∈ T, |V b|) := by
    rw [sum_product,sum_mul]
    exact sum_congr rfl fun a _ => by simp only [tensor,abs_mul,mul_sum]
  simp_rw [← mul_sum]
  rw [← sum_mul,he,← pow_two]
  have hx := hc.nn
  exact (pow_le_pow_left₀ (mul_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))
    (sum_nonneg (fun _ _ => abs_nonneg _))) (mul_le_mul hc.stock hd.stock
      (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)) 2).trans_eq (by ring)

lemma row_expand (S T : Finset ℕ) (W V : ℕ → ℝ) (l : ℤ) (p q N : ℕ) :
    ∑ t ∈ Icc 1 N, (t:ℝ) * rows S T W V l p t * rows S T W V l q t =
      ∑ i ∈ S ×ˢ T, ∑ j ∈ S ×ˢ T, tensor W V i * tensor W V j *
        ∑ t ∈ Icc 1 N, (t:ℝ) * kernel l p t i.1 i.2 * kernel l q t j.1 j.2 := by
  unfold rows
  conv_lhs =>
    arg 2;ext t
    lhs;rw [mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact sum_congr rfl fun t _ => by ring

end Center

end DM
end
