import Mathlib
open Finset
namespace PSH
lemma recover {a b c d n : ℕ} (h : 0 < n) (x : a^2=b^2+n) (y : c^2=d^2+n)
    (e : a-b=c-d) : a=c ∧ b=d := by
  have f (u v : ℕ) (z : u^2=v^2+n) : v<u ∧ (u-v)*(u+v)=n := by
    have l : v<u := by by_contra! t; have := Nat.pow_le_pow_left t 2; omega
    have w := Nat.sub_add_cancel l.le
    exact ⟨l,by nlinarith [congrArg (fun i : ℕ => i*(u+v)) w]⟩
  obtain ⟨i,j⟩ := f a b x
  obtain ⟨k,l⟩ := f c d y
  rw [← e] at l
  have := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt i) (j.trans l.symm)
  omega
lemma cover (M : ℕ) :
    (((Icc 1 M ×ˢ Icc 1 M) ×ˢ (Icc 1 M ×ˢ Icc 1 M)).filter
      (fun p => p.1.1^2+p.1.2^2=p.2.1^2+p.2.2^2)).card ≤
    M^2+2*∑ n ∈ Icc 1 (M^2), n.divisors.card^2 := by
  let A := Icc 1 M ×ˢ Icc 1 M
  let T := (Icc 1 (M^2)).sigma fun n => n.divisors ×ˢ n.divisors
  let D := fun n u : ℕ => ((n/u+u)/2,(n/u-u)/2)
  let F := fun p : Σ _ : ℕ, ℕ × ℕ =>
    (((D p.1 p.2.1).1,(D p.1 p.2.2).2),((D p.1 p.2.1).2,(D p.1 p.2.2).1))
  let B := T.image F
  have dec (a b n : ℕ) (h : b<a) (e : a^2=b^2+n) :
      a-b ∈ n.divisors ∧ D n (a-b) = (a,b) := by
    have w := Nat.sub_add_cancel h.le
    have z : n=(a-b)*(a+b) := by nlinarith [congrArg (fun i : ℕ => i*(a+b)) w]
    rw [z]
    have p := Nat.sub_pos_of_lt h
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos p (show 0 < a+b by omega)).ne'⟩,?_⟩
    simp only [D,Nat.mul_div_cancel_left _ p,Prod.mk.injEq]
    omega
  have side (a b c d : ℕ) (ha : a≤M) (h : c<a) (e : a^2+b^2=c^2+d^2) :
      ((a,b),(c,d)) ∈ B := by
    have t := Nat.pow_lt_pow_left h (by decide : 2≠0)
    have u : b<d := by by_contra! l; have := Nat.pow_le_pow_left l 2; omega
    let n := a^2-c^2
    obtain ⟨i,j⟩ := dec a c n h (by unfold n; omega)
    obtain ⟨k,l⟩ := dec d b n u (by unfold n; omega)
    refine mem_image.mpr ⟨⟨n,a-c,d-b⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt t,
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_left ha 2)⟩,mem_product.mpr ⟨i,k⟩⟩,?_⟩
    simp [F,j,l]
  refine (card_le_card (t := (A.image fun x => (x,x)) ∪ (B ∪ B.image Prod.swap)) ?_).trans ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ hp
    simp only [mem_filter,mem_product,mem_Icc] at hp
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,e⟩ := hp
    rcases lt_trichotomy c a with h|h|h
    · exact mem_union_right _ (mem_union_left _ (side a b c d ha.2 h e))
    · subst c
      have z : b=d := by nlinarith
      subst d
      exact mem_union_left _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_Icc.mpr ha,mem_Icc.mpr hb⟩,rfl⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨((c,d),(a,b)),side c d a b hc.2 h e.symm,rfl⟩))
  · have x : A.card=M^2 := by simp [A,Nat.card_Icc,pow_two]
    have y : B.card ≤ ∑ n ∈ Icc 1 (M^2), n.divisors.card^2 := by
      refine card_image_le.trans_eq ?_
      simp [T,card_sigma,pow_two]
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq x)
      ((card_union_le _ _).trans (Nat.add_le_add y (card_image_le.trans y))))
lemma moment (X : ℕ) : (∑ n ∈ Icc 1 X, (n.divisors.card:ℝ)^2) ≤
    (X:ℝ)*(1+Real.log X)^3 := by
  let I := Icc 1 X
  let J := I ×ˢ (I ×ˢ I)
  let m := fun p : ℕ × ℕ × ℕ => p.1*p.2.1*p.2.2
  have row (n : ℕ) (hn : n ∈ I) : (n.divisors.card:ℝ)^2 ≤
      ∑ p ∈ J, if m p ∣ n then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one, sq,← Nat.cast_mul,← card_product]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card (t := (J.filter fun p => m p ∣ n).image
      (fun p => (p.1*p.2.1,p.1*p.2.2))) ?_) card_image_le
    rintro ⟨a,b⟩ h
    simp only [mem_product,Nat.mem_divisors] at h
    obtain ⟨pn,nx⟩ := mem_Icc.mp hn
    have pa := Nat.pos_of_dvd_of_pos h.1.1 pn
    have pb := Nat.pos_of_dvd_of_pos h.2.1 pn
    let g := Nat.gcd a b
    have pg : 0<g := Nat.gcd_pos_of_pos_left b pa
    obtain ⟨u,hu⟩ : g ∣ a := Nat.gcd_dvd_left a b
    obtain ⟨v,hv⟩ : g ∣ b := Nat.gcd_dvd_right a b
    have ax := (Nat.le_of_dvd pn h.1.1).trans nx
    have bx := (Nat.le_of_dvd pn h.2.1).trans nx
    have bound (s t : ℕ) (p : 0<s) (l : s≤X) (e : s=g*t) : g ∈ I ∧ t ∈ I := by
      have pt : 0<t := Nat.pos_of_dvd_of_pos (by rw [e]; exact dvd_mul_left _ _) p
      exact ⟨mem_Icc.mpr ⟨pg,(Nat.le_of_dvd p ⟨t,e⟩).trans l⟩,
        mem_Icc.mpr ⟨pt,(Nat.le_of_dvd p (by rw [e]; exact dvd_mul_left _ _)).trans l⟩⟩
    have eq : g*u*v=Nat.lcm a b := by
      apply Nat.eq_of_mul_eq_mul_left pg
      calc
        _ = (g*u)*(g*v) := by ring
        _ = _ := by rw [←hu,←hv]; exact (Nat.gcd_mul_lcm a b).symm
    have z := bound a u pa ax hu
    exact mem_image.mpr ⟨(g,u,v),mem_filter.mpr ⟨mem_product.mpr ⟨z.1,mem_product.mpr
      ⟨z.2,(bound b v pb bx hv).2⟩⟩,show g*u*v ∣ n by rw [eq]; exact Nat.lcm_dvd h.1.1 h.2.1⟩,
      Prod.ext hu.symm hv.symm⟩
  refine (sum_le_sum row).trans ?_
  rw [sum_comm]
  let L := ∑ i ∈ I, (i:ℝ)⁻¹
  have hl : L ≤ 1+Real.log X := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log X
  have pl : 0 ≤ L := sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl hl 3) (Nat.cast_nonneg X))
  have eq : L^3 = ∑ p ∈ J, (m p : ℝ)⁻¹ := by
    simp only [J,sum_product,m,Nat.cast_mul,mul_inv_rev,←sum_mul,←mul_sum,L]
    ring
  rw [eq,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have pos : 0 < m p := by
    simp only [J,I,mem_product,mem_Icc] at hp
    exact Nat.mul_pos (Nat.mul_pos hp.1.1 hp.2.1.1) hp.2.2.1
  have q : I.filter (fun n => m p ∣ n) = (range X.succ).filter (fun n => n ≠ 0 ∧ m p ∣ n) := by
    ext n
    simp only [I,mem_filter,mem_Icc,mem_range,Nat.lt_succ_iff,Nat.one_le_iff_ne_zero]
    tauto
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,q,Nat.card_multiples',←div_eq_mul_inv]
  exact (le_div_iff₀ (by exact_mod_cast pos : 0<(m p:ℝ))).mpr (by exact_mod_cast Nat.div_mul_le_self X (m p))
end PSH
theorem Conjectures.Goldbach.RoughPowerShiftHolderSavingBridge : (by
  classical
  exact
    (∀ (M : ℕ), 1 ≤ M →
      let E4sq : ℕ :=
        (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M) ×ˢ
            (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).filter
          (fun p => p.1.1 ^ 2 + p.1.2 ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2)).card
      E4sq ≤ M ^ 2 + 2 * ∑ n ∈ Finset.Icc 1 (M ^ 2), (n.divisors.card) ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M) ×ˢ
            (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).filter
          (fun p => p.1.1 ^ 2 + p.1.2 ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2)).card : ℝ) ≤
        C * ((M : ℝ) ^ 2) * (Real.log ((M : ℝ) + 2)) ^ 3) ∧
    (∀ (k r : ℕ) (H S_card c_S ε : ℝ),
      2 ≤ k → 2 ≤ r → 1 ≤ H → 0 < S_card → 0 < c_S →
      0 < ε → ε ≤ 1 / (8 * (k : ℝ)) →
      c_S * H ≤ S_card ^ r →
      H ^ (1 - 1 / (k : ℝ)) *
          (H ^ ((5 : ℝ) / 2)) ^ (1 / (2 * (k : ℝ))) *
          (S_card ^ (2 * (k : ℝ) - (r : ℝ)) * H ^ ε) ^ (1 / (2 * (k : ℝ))) ≤
        c_S ^ (-(1 / (2 * (k : ℝ)))) * H * S_card *
          H ^ (-(3 : ℝ) / (16 * (k : ℝ))))) := by
  refine ⟨fun M _ => PSH.cover M,?_,?_⟩
  · have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let A := 1/Real.log 2+2
    have pa : 0<A := by unfold A; positivity
    refine ⟨3*A^3,by positivity,?_⟩
    intro M hm
    have m : (1:ℝ)≤M := by exact_mod_cast hm
    have pm : (0:ℝ)<M := by linarith
    let L := Real.log ((M:ℝ)+2)
    have l : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have q : Real.log M ≤ L := Real.log_le_log pm (by linarith)
    have u : 1 ≤ A*L := by
      have z := (one_le_div p).mpr l
      unfold A
      rw [add_mul,one_div,←div_eq_inv_mul]
      linarith
    have v : 1+Real.log ((M:ℝ)^2) ≤ A*L := by
      rw [Real.log_pow]; norm_num
      unfold A
      rw [add_mul,one_div,←div_eq_inv_mul]
      linarith [(one_le_div p).mpr l]
    have w := PSH.moment (M^2)
    push_cast at w
    have a := Nat.cast_le (α:=ℝ) |>.mpr (PSH.cover M)
    push_cast at a
    refine a.trans ?_
    have t := pow_le_pow_left₀ (show 0 ≤ 1+Real.log ((M:ℝ)^2) by
      exact add_nonneg zero_le_one (Real.log_nonneg (one_le_pow₀ m))) v 3
    have s := pow_le_pow_left₀ zero_le_one u 3
    nlinarith only [w,mul_le_mul_of_nonneg_left t (sq_nonneg (M:ℝ)),mul_le_mul_of_nonneg_left s (sq_nonneg (M:ℝ))]
  · intro k r H S c ε hk _ hH hS hc _ he h
    have pk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    have kp : (0:ℝ)<k := by linarith
    have ph : 0<H := by linarith
    let b := 1/(2*(k:ℝ))
    have pb : 0<b := by unfold b; positivity
    have bound := Real.rpow_le_rpow_of_nonpos (mul_pos hc ph) h (neg_nonpos.mpr pb.le)
    rw [Real.mul_rpow hc.le ph.le,←Real.rpow_natCast_mul hS.le] at bound
    let a := 1-1/(k:ℝ)+(5:ℝ)/2*b+ε*b
    have small : ε≤1/8 := he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have ex : a + -b ≤ 1 + -(3:ℝ)/(16*k) := by
      unfold a b
      field_simp
      <;> linarith
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul ph.le,
      ←Real.rpow_mul hS.le,←Real.rpow_mul ph.le]
    have id : (2*(k:ℝ)-r)*b = 1+(r:ℝ)*(-b) := by unfold b; field_simp <;> ring
    rw [id,Real.rpow_add hS,Real.rpow_one]
    calc
      _ = H^a*S*S^((r:ℝ)*(-b)) := by
        unfold a
        rw [Real.rpow_add ph (1-1/(k:ℝ)+(5:ℝ)/2*b) (ε*b),Real.rpow_add ph (1-1/(k:ℝ)) ((5:ℝ)/2*b)]
        unfold b
        ring
      _ ≤ H^a*S*(c^(-b)*H^(-b)) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = c^(-b)*S*H^(a + -b) := by rw [Real.rpow_add ph a (-b)]; ring
      _ ≤ c^(-b)*S*H^(1 + -(3:ℝ)/(16*k)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH ex) (by positivity)
      _ = _ := by rw [Real.rpow_add ph,Real.rpow_one]; unfold b; ring
