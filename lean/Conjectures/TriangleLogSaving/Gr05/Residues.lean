import Conjectures.TriangleLogSaving.Gr05.ResiduePool

open Finset Filter Real SiftGU
open scoped Classical Topology
noncomputable section
namespace Crown
open ResPool

private theorem lots (b k : ℕ) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, b ≤ p ∧ p.Prime := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨P,hc,hp⟩ := ih
    obtain ⟨p,h,pr⟩ := Nat.exists_infinite_primes (b+P.sup id+1)
    have he : p ∉ P := by
      intro hm
      have : p ≤ P.sup id := le_sup (f := id) hm
      omega
    refine ⟨insert p P,by rw [card_insert_of_notMem he,hc],?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨by omega,pr⟩
    · exact hp x hx

private theorem cheap {P : Finset ℕ} (hp : ∀ p ∈ P, 2*P.card+10 ≤ p ∧ p.Prime) :
    cost (∏ p ∈ P, p) ≤ 2 := by
  let t : ℝ := 2*P.card+10
  have ht : 1 < t := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) P.card]
  have ht' : 0 < t := by linarith
  have h1 := inv_lt_one_of_one_lt₀ ht
  have low : 1/2 ≤ ∏ p ∈ P, (1-(p:ℝ)⁻¹) := by
    calc
      _ ≤ 1+(P.card:ℝ)*(-t⁻¹) := by
        have hh : 2*(P.card:ℝ) ≤ t := by unfold t; linarith
        nlinarith [mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr ht'.le),mul_inv_cancel₀ ht'.ne']
      _ ≤ (1 + -t⁻¹)^P.card := one_add_mul_le_pow (by linarith) _
      _ = ∏ _p ∈ P, (1-t⁻¹) := by rw [prod_const,sub_eq_add_neg]
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun p h => ?_
        have hx : t ≤ (p:ℝ) := by unfold t; exact_mod_cast (hp p h).1
        simpa only [one_div] using sub_le_sub_left (one_div_le_one_div_of_le ht' hx) (1:ℝ)
  rw [cost,Nat.primeFactors_prod (fun p h => (hp p h).2),prod_inv_distrib]
  exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by simpa [one_div] using low)

private theorem intersect {p : ℕ} (hp : 10 ≤ p) (S T : Finset (ZMod p))
    (hs : 4*p < 5*S.card) (ht : 4*p < 5*T.card) :
    ∃ r : ZMod p, r ≠ 0 ∧ r ∈ S ∧ r ∈ T ∧ -r ∈ S := by
  let : NeZero p := ⟨by omega⟩
  let U := S.image (fun r => -r)
  have hu : U.card = S.card := card_image_of_injective _ neg_injective
  have h (V : Finset (ZMod p)) : V.card ≤ p :=
    (card_le_univ V).trans_eq (ZMod.card p)
  let R := (S ∩ T) ∩ U
  have hr : 1 < R.card := by
    have h1 := card_union_add_card_inter S T
    have h2 := card_union_add_card_inter (S ∩ T) U
    have := h (S ∪ T)
    have := h ((S ∩ T) ∪ U)
    unfold R
    omega
  obtain ⟨r,hr'⟩ := card_pos.mp (show 0 < (R.erase 0).card by
    rw [card_erase_eq_ite]; split <;> omega)
  obtain ⟨hne,hm⟩ := mem_erase.mp hr'
  obtain ⟨hm,hu'⟩ := mem_inter.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
  exact ⟨_,hne,(mem_inter.mp hm).1,(mem_inter.mp hm).2,by simpa using hx⟩

private theorem together {A : ℝ} (ha : 0 < A) {P : Finset ℕ}
    (hp : ∀ p ∈ P, 2*P.card+10 ≤ p ∧ p.Prime)
    (hk : (4/5:ℝ)^P.card < 1/((2*A)^2))
    {Q : ℕ} (he : Q = ∏ p ∈ P, p) (hq : 0 < Q) (B E : Finset ℕ)
    (hb : B ⊆ range Q) (hb' : (Q:ℝ) ≤ 2*A*B.card)
    (he' : E ⊆ range Q) (he'' : (Q:ℝ) ≤ 2*A*E.card) :
    ∃ p ∈ P, 4*p < 5*(proj B p).card ∧ 4*p < 5*(proj E p).card := by
  by_contra! fail
  have pr (p : ℕ) (h : p ∈ P) := (hp p h).2
  have hlocal (p : ℕ) (h : p ∈ P) :
      ((proj B p).card:ℝ)*(proj E p).card ≤ 4/5*(p:ℝ)^2 := by
    let : NeZero p := ⟨(pr p h).ne_zero⟩
    have hle (U : Finset ℕ) : ((proj U p).card:ℝ) ≤ p := by
      exact_mod_cast (card_le_univ (proj U p)).trans_eq (ZMod.card p)
    by_cases hu : 4*p < 5*(proj B p).card
    · have hf : 5*((proj E p).card:ℝ) ≤ 4*p := by exact_mod_cast fail p h hu
      refine (mul_le_mul_of_nonneg_right (hle B) (Nat.cast_nonneg _)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg p)]
    · have hf : 5*((proj B p).card:ℝ) ≤ 4*p := by exact_mod_cast le_of_not_gt hu
      refine (mul_le_mul_of_nonneg_left (hle E) (Nat.cast_nonneg _)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg p)]
  have ub : (B.card:ℝ)*E.card ≤ (4/5:ℝ)^P.card * (Q:ℝ)^2 := by
    rw [he] at hb he' ⊢
    refine (mul_le_mul (boxBound P B pr hb) (boxBound P E pr he') (by positivity)
      (by positivity)).trans ?_
    rw [← prod_mul_distrib]
    refine (prod_le_prod₀ (fun _ _ => by positivity) hlocal).trans_eq ?_
    rw [prod_mul_distrib,prod_const,prod_pow,Nat.cast_prod]
  have hh := mul_le_mul hb' he'' (by positivity) (by positivity)
  have lt : (4/5:ℝ)^P.card*(2*A)^2 < 1 := (lt_div_iff₀ (by positivity)).mp hk
  have bad : (Q:ℝ)^2 < (Q:ℝ)^2 := by
    calc
      _ ≤ (B.card:ℝ)*E.card*(2*A)^2 := by nlinarith only [hh]
      _ ≤ (4/5:ℝ)^P.card * (Q:ℝ)^2 * (2*A)^2 := by gcongr
      _ = (4/5:ℝ)^P.card*(2*A)^2*(Q:ℝ)^2 := by ring
      _ < _ := mul_lt_of_lt_one_left (by positivity) lt
  exact lt_irrefl _ bad

theorem residues (A : ℝ) (ha : 0 < A) :
   ∃ Q : ℕ, 0 < Q ∧ cost Q ≤ 2 ∧ ∃ δ : ℝ, 0 < δ ∧
   ∀ S T : Finset ℕ, 0 < S.card → 0 < T.card →
   (∀ r : ℕ, (((S.filter fun z => z % Q = r % Q).card:ℝ)*Q ≤ A*S.card) ∧
       (((T.filter fun z => z % Q = r % Q).card:ℝ)*Q ≤ A*T.card)) →
   ∃ p : ℕ, p ≤ Q ∧ p.Prime ∧ Odd p ∧ ∃ r : ZMod p, r ≠ 0 ∧
     δ*S.card ≤ ((S.filter fun (z : ℕ) => (z:ZMod p) = r).card:ℝ) ∧
     δ*T.card ≤ ((T.filter fun (z : ℕ) => (z:ZMod p) = r).card:ℝ) ∧
     ∃ a ∈ S, (a:ZMod p) = -r := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1/((2*A)^2) by positivity)
    (by norm_num : (4/5:ℝ) < 1)
  obtain ⟨P,hc,hp⟩ := lots (2*k+10) k
  subst k
  let Q := ∏ p ∈ P, p
  have hq : 0 < Q := prod_pos fun p h => (hp p h).2.pos
  refine ⟨Q,hq,cheap hp,1/(2*(Q:ℝ)),by positivity,?_⟩
  intro S T hs ht hu
  obtain ⟨B,hb,hb',hs'⟩ := dense (A := A) hq S hs (fun r => (hu r).1)
  obtain ⟨E,he,he',ht'⟩ := dense (A := A) hq T ht (fun r => (hu r).2)
  obtain ⟨p,hpm,h1,h2⟩ := together ha hp hk rfl hq B E hb hb' he he'
  obtain ⟨hl,hpr⟩ := hp p hpm
  have hd : p ∣ Q := dvd_prod_of_mem id hpm
  obtain ⟨r,hr,hrb,hre,hrn⟩ := intersect (by omega : 10 ≤ p) (proj B p) (proj E p) h1 h2
  refine ⟨p,Nat.le_of_dvd hq hd,hpr,hpr.odd_of_ne_two (by omega),r,hr,
    hs' p hd r hrb,ht' p hd r hre,?_⟩
  have pos := lt_of_lt_of_le (by positivity) (hs' p hd (-r) hrn)
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  exact ⟨z,mem_filter.mp hz⟩

end Crown
