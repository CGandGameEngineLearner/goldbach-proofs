import Conjectures.TriangleLogSaving.Eg05.Pick

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Local EG05.Uniform

def Large (M C p : ℕ) := p.Prime ∧ M ≤ p^C
def sideFactor (M C t : ℕ) :=
  Large M C t ∨ ∃ i j, Large M C i ∧ Large M C j ∧ t = i*j
structure Light (M C : ℕ) (b : Choice) : Prop where
  u : ∀ a ∈ b.u, Large M C a
  t : ∀ t ∈ b.t, sideFactor M C t
  p : ∀ p ∈ b.p, Large M C p

structure MenuBound (M C : ℕ) (m : Menu) : Prop where
  p : Light M C m.p
  q : Light M C m.q
  r : Light M C m.r
  s : Light M C m.s

def hefty (M C n : ℕ) := insert 1 (n.primeFactors.filter fun p => M ≤ p^C)
def cap (C : ℕ) := (6*(C:ℝ)+1)^4

variable {M W C k n p : ℕ} {D : Finset ℕ} {b : Choice} {m : Menu}

lemma cap_pos (C : ℕ) : 0 < cap C := by unfold cap; positivity

lemma hefty_size (hm : 2 ≤ M) (hn : 0 < n) (hu : n ≤ M^6) (C : ℕ) :
    (hefty M C n).card ≤ 6*C+1 := by
  let S := n.primeFactors.filter fun p => M ≤ p^C
  have hd : (∏ p ∈ S, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have he : M^S.card ≤ M^(6*C) := by
    rw [←prod_const,pow_mul]
    apply le_trans (prod_le_prod' (g:=fun p => p^C) (fun _ hp => (mem_filter.mp hp).2))
    rw [prod_pow]
    exact Nat.pow_le_pow_left ((Nat.le_of_dvd hn hd).trans hu) _
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((Nat.pow_le_pow_iff_right hm).mp he) 1)

lemma Large.mem (h : Large M C p) (hn : 0 < n) (hd : p ∣ n) : p ∈ hefty M C n :=
  mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1,hd,hn.ne'⟩,h.2⟩)

lemma sideFactor.encode {t : ℕ} (h : sideFactor M C t) (hn : 0 < n) (hd : t ∣ n) :
    ∃ i ∈ hefty M C n, ∃ j ∈ hefty M C n, t = i*j := by
  rcases h with h|⟨i,j,hi,hj,rfl⟩
  · exact ⟨t,h.mem hn hd,1,mem_insert_self ..,(mul_one _).symm⟩
  · exact ⟨i,hi.mem hn ((dvd_mul_right ..).trans hd),j,
      hj.mem hn ((dvd_mul_left ..).trans hd),rfl⟩

lemma Light.bound (h : Light M C b) (hm : 2 ≤ M)
    (hn : n ≤ M^6) (k : ℕ) : actual k b.den n ≤ (6*(C:ℝ)+1)^3 := by
  by_cases hz : n = 0
  · simp only [hz,actual,hit,lt_self_iff_false,false_and,ite_false,sum_const_zero]; positivity
  have hp := Nat.pos_of_ne_zero hz
  let S := hefty M C n
  have hi : b.den.filter (fun v => k*v ∣ n) ⊆
      (S ×ˢ S ×ˢ S).image (fun z => z.1*z.2.1*z.2.2) := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨⟨t,p⟩,hs,rfl⟩ := mem_image.mp hv
    obtain ⟨ht,hp'⟩ := mem_product.mp hs
    have hx : t*p ∣ n := (dvd_mul_left _ _).trans he
    obtain ⟨i,hi,j,hj,ee⟩ := (h.t _ ht).encode hp ((dvd_mul_right ..).trans hx)
    exact mem_image.mpr ⟨(i,j,p),mem_product.mpr ⟨hi,mem_product.mpr
      ⟨hj,(h.p _ hp').mem hp ((dvd_mul_left ..).trans hx)⟩⟩,congrArg (fun l => l*p) ee.symm⟩
  have hu := (card_le_card hi).trans card_image_le
  rw [card_product,card_product,show S.card * (S.card*S.card) = S.card^3 by ring] at hu
  rw [actual_hits _ _ hp]
  exact_mod_cast hu.trans (Nat.pow_le_pow_left (hefty_size hm hp hn C) 3)

lemma Light.cap (h : Light M C b) (v : Span M W) (k : ℕ) (z : ℤ) :
    b.val M k z ≤ cap C := by
  have hm : 2 ≤ M := by have := v.wide; have := v.wm; omega
  unfold Choice.val label spread
  split_ifs with hz
  · have he := mem_Icc.mp hz
    have hp : 0 < z.toNat := by omega
    have hu := (show z.toNat ≤ 2*M^3 by omega).trans (sizeX v)
    have hs : b.u.filter (fun u => u ∣ z.toNat) ⊆ hefty M C z.toNat := fun u hu =>
      (h.u u (mem_filter.mp hu).1).mem hp (mem_filter.mp hu).2
    have hc := (card_le_card hs).trans (hefty_size hm hp hu C)
    rw [←sum_filter]
    refine (sum_le_card_nsmul _ _ _ (fun u _ =>
      h.bound hm ((Nat.div_le_self z.toNat u).trans hu) k)).trans ?_
    rw [nsmul_eq_mul,EG05.cap,pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · exact (cap_pos _).le

lemma MenuBound.cap (h : MenuBound M C m) (v : Span M W) (k : ℕ) (x : Seed) :
    m.val M k x ≤ (cap C)^4 := by
  have ha := mul_le_mul (h.p.cap v k (lift x).P) (h.q.cap v k (lift x).Q)
    (Choice.value_nonneg ..) (cap_pos _).le
  have hb := mul_le_mul ha (h.r.cap v k (lift x).Rr)
    (Choice.value_nonneg ..) (mul_nonneg (cap_pos _).le (cap_pos _).le)
  exact (mul_le_mul hb (h.s.cap v k (lift x).Sg) (Choice.value_nonneg ..)
    (mul_nonneg (mul_nonneg (cap_pos _).le (cap_pos _).le) (cap_pos _).le)).trans_eq (by ring)

end EG05
end
