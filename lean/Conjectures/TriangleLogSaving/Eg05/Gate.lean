import Conjectures.TriangleLogSaving.Eg05.Projection

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W i j k n t q : ℕ} {T : Finset ℕ} {A B : ℤ}

def rho (T : Finset ℕ) := ∑ t ∈ T, 1/(t.totient:ℝ)
def UnitAt (t : ℕ) (A : ℤ) := IsUnit (A:ZMod t)
def gateTerm (t : ℕ) (A B : ℤ) (n : ℕ) : ℝ :=
  if UnitAt t A ∧ UnitAt t B then
    if (t:ℤ) ∣ A*n-B then 1 else 0
  else 1/(t.totient:ℝ)
def gate (T : Finset ℕ) (A B : ℤ) (n : ℕ) := ∑ t ∈ T, gateTerm t A B n

structure Sieve (T : Finset ℕ) (P : ℕ) : Prop where
  short : ∀ t ∈ T, t ≤ P^26
  pair : ∀ t ∈ T, ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ P^8 ≤ i ∧ P^8 ≤ j ∧ t = i*j
  small : rho T ≤ 1

lemma rho_nonneg (T : Finset ℕ) : 0 ≤ rho T := by unfold rho; positivity
lemma term_nonneg (t : ℕ) (A B : ℤ) (n : ℕ) : 0 ≤ gateTerm t A B n := by
  unfold gateTerm; split_ifs <;> positivity
lemma gate_nonneg (T : Finset ℕ) (A B : ℤ) (n : ℕ) : 0 ≤ gate T A B n :=
  sum_nonneg fun _ _ => term_nonneg _ _ _ _

lemma hit_iff (t : ℕ) (A B : ℤ) (n : ℕ) :
    ((t:ℤ) ∣ A*n-B) ↔ (A:ZMod t)*n = (B:ZMod t) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero]

lemma gate_lower (ht : t ∈ T) (hn : IsUnit (n:ZMod t)) (hu : UnitAt t A ∨ UnitAt t B)
    (hd : (t:ℤ) ∣ A*n-B) : 1 ≤ gate T A B n := by
  have he := (hit_iff _ _ _ _).mp hd
  have ha : UnitAt t A ∧ UnitAt t B := by
    unfold UnitAt at *
    rw [← he] at hu ⊢
    rw [IsUnit.mul_iff] at hu ⊢
    tauto
  apply le_trans _ (single_le_sum (f:=fun t => gateTerm t A B n)
    (fun _ _ => term_nonneg _ _ _ _) ht)
  rw [gateTerm,ite_eq_left ha,ite_eq_left hd]

lemma unit_class (ht : 0 < t) (ha : UnitAt t A) (hb : UnitAt t B) :
    ∃ b : ℕ, b.Coprime t ∧ ∀ n : ℕ, (t:ℤ) ∣ A*n-B ↔ n % t = b % t := by
  let _ : NeZero t := ⟨ht.ne'⟩
  let u := ha.unit
  let w := u⁻¹ * hb.unit
  let b := (w : ZMod t).val
  have hw : (b:ZMod t) = w := ZMod.natCast_zmod_val _
  refine ⟨b,(ZMod.isUnit_iff_coprime _ _).mp (by rw [hw]; exact w.isUnit),?_⟩
  intro n
  rw [hit_iff,← show (n:ZMod t) = b ↔ n % t = b % t from ZMod.natCast_eq_natCast_iff _ _ _,hw]
  change (u : ZMod t)*n = (hb.unit:ZMod t) ↔ (n:ZMod t) = ↑(u⁻¹*hb.unit)
  conv_rhs => rw [← u.isUnit.mul_right_inj]
  simp [← mul_assoc]

lemma Sieve.pos (h : Sieve T P) (ht : t ∈ T) : 0 < t := by
  obtain ⟨i,j,hi,hj,_,_,rfl⟩ := h.pair _ ht
  exact Nat.mul_pos hi.pos hj.pos

lemma Sieve.coprime (h : Sieve T P) (ht : t ∈ T) (hp : 2 ≤ P) (hq : 0 < q) (hl : q ≤ P) :
    q.Coprime t := by
  have hq' : q < P^8 := by
    apply hl.trans_lt
    exact (pow_one P).symm.trans_lt (Nat.pow_lt_pow_right hp (by decide : 1 < 8))
  obtain ⟨i,j,hi,hj,hu,hv,rfl⟩ := h.pair _ ht
  exact (hi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (hq'.trans_le hu))).symm.mul_right
    (hj.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (hq'.trans_le hv))).symm

lemma Sieve.card (h : Sieve T P) : T.card ≤ P^26 := by
  have ht : T ⊆ Icc 1 (P^26) := fun t ht => mem_Icc.mpr ⟨h.pos ht,h.short _ ht⟩
  simpa using card_le_card ht

lemma high_prime_count (hp : 2 ≤ P) (hn : 0 < n) (hu : n ≤ P^600) :
    (n.primeFactors.filter fun p => P^8 ≤ p).card ≤ 75 := by
  let S := n.primeFactors.filter fun p => P^8 ≤ p
  have hd : (∏ i ∈ S, i) ∣ n :=
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have hh : (P^8)^S.card ≤ P^600 := by
    rw [← prod_const]
    exact (prod_le_prod' (fun _ h => (mem_filter.mp h).2)).trans ((Nat.le_of_dvd hn hd).trans hu)
  rw [← pow_mul] at hh
  have he : 8*S.card ≤ 600 := (Nat.pow_le_pow_iff_right hp).mp hh
  change S.card ≤ 75
  omega

lemma Sieve.gate_le (h : Sieve T P) (hp : 2 ≤ P)
    (hn : A*n-B ≠ 0) (hu : (A*n-B).natAbs ≤ P^600) :
    gate T A B n ≤ 10000 := by
  let m := (A*n-B).natAbs
  let S := m.primeFactors.filter fun p => P^8 ≤ p
  let V := T.filter fun t : ℕ => (t:ℤ) ∣ A*n-B
  have hm : 0 < m := Int.natAbs_pos.mpr hn
  have hs : V ⊆ (S ×ˢ S).image (fun p => p.1*p.2) := by
    intro t ht
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    have hv : t ∣ m := by simpa [m] using Int.natAbs_dvd_natAbs.mpr hd
    obtain ⟨i,j,hi,hj,hu,hv',rfl⟩ := h.pair _ ht
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hi,(dvd_mul_right _ _).trans hv,hm.ne'⟩,hu⟩,
       mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hj,(dvd_mul_left _ _).trans hv,hm.ne'⟩,hv'⟩⟩,rfl⟩
  have hc : V.card ≤ 75*75 := by
    apply (card_le_card hs).trans
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (high_prime_count hp hm hu) (high_prime_count hp hm hu)
  have ht (t : ℕ) : gateTerm t A B n ≤
      (if (t:ℤ) ∣ A*n-B then (1:ℝ) else 0) + 1/t.totient := by
    unfold gateTerm
    split_ifs <;> linarith only [show (0:ℝ) ≤ 1/t.totient by positivity]
  apply (sum_le_sum fun t (_ : t ∈ T) => ht t).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hh : (V.card:ℝ) ≤ 75*75 := by exact_mod_cast hc
  exact (add_le_add hh h.small).trans (by norm_num : (75:ℝ)*75+1 ≤ 10000)

end EG05
end
