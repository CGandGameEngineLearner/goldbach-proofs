import Conjectures.Goldbach.PoleLong.PoleCosine

/-! A large sieve estimate in terms of an actual upper bound for local mass,
followed by a multiplicity bound for sampling on arithmetic progressions. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

def raw (v : ℕ → ℝ) (S : Finset ℕ) (m : ℕ) :=
  ∑ p ∈ S, EvenKernel.wave m (phase v p)

def signal (v : ℕ → ℝ) (S : Finset ℕ) (m : ℕ) := raw v S m / S.card
def bandMass (v : ℕ → ℝ) (S : Finset ℕ) (M d : ℕ) :=
  ∑ k ∈ Ico 1 M, (signal v S (k*d))^2

theorem coeff_corr (v : ℕ → ℝ) (S : Finset ℕ) (L : ℕ) :
    ∑ m ∈ range L, (raw v S m)^2 = ∑ p ∈ S, ∑ q ∈ S, corr v L p q := by
  simp only [raw,pow_two,sum_mul_sum,corr]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

theorem block_bound {S : Finset ℕ} {v : ℕ → ℝ} (hs : Data v S) (hS : 0 < S.card)
    {B r : ℝ} (hb : 0 ≤ B) (hr : ∀ p ∈ S, ((around v S p B).card:ℝ) ≤ r*S.card)
    (L : ℕ) : ∑ m ∈ range L, (signal v S m)^2 ≤ L*r + B := by
  have hh (p : ℕ) (hp : p ∈ S) :
      ∑ q ∈ S, corr v L p q ≤ (L*r+B)*S.card := by
    have ht : (∑ q ∈ S, corr v L p q) ≤
        ∑ q ∈ S, (B + if B*distAbs v p q ≤ 1 then (L:ℝ) else 0) := by
      refine sum_le_sum fun q hq => ?_
      split
      · exact (corr_le v L p q).trans (le_add_of_nonneg_left hb)
      · rename_i h
        rw [add_zero]
        exact corr_far L (hs.bound p hp) (hs.bound q hq) hb (le_of_not_ge h)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
    have hx := mul_le_mul_of_nonneg_right (hr p hp) (Nat.cast_nonneg (α:=ℝ) L)
    unfold around at hx
    linarith only [hx,ht]
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast hS
  calc
    _ ≤ ∑ m ∈ range L, (raw v S m)^2 / (S.card:ℝ)^2 := by
      exact le_of_eq (sum_congr rfl fun m _ => div_pow _ _ _)
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ (by positivity),coeff_corr]
      refine (sum_le_sum hh).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)

def grid (M : ℕ) (U : Finset ℕ) := U ×ˢ Ico 1 M
def hits (M : ℕ) (U : Finset ℕ) (m : ℕ) :=
  (grid M U).filter fun z => z.2*z.1 = m

theorem grid_eq (v : ℕ → ℝ) (S : Finset ℕ) {M H : ℕ} (hh : 0 < H)
    {U : Finset ℕ} (hu : U ⊆ Ioc H (2*H)) :
    ∑ d ∈ U, bandMass v S M d =
      ∑ m ∈ range (M*(2*H)), ((hits M U m).card:ℝ)*(signal v S m)^2 := by
  have h : ∀ z ∈ grid M U, z.2*z.1 ∈ range (M*(2*H)) := by
    rintro ⟨d,k⟩ hz
    obtain ⟨hd,hk⟩ := mem_product.mp hz
    have hd' := (mem_Ioc.mp (hu hd)).2
    have hk' := (mem_Ico.mp hk).2
    exact mem_range.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd')
      (Nat.mul_lt_mul_of_pos_right hk' (by positivity)))
  have he : ∑ d ∈ U, bandMass v S M d = ∑ z ∈ grid M U, (signal v S (z.2*z.1))^2 := by
    rw [grid,sum_product]; rfl
  rw [he,← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun m _ => ?_
  calc
    _ = ∑ _z ∈ hits M U m, (signal v S m)^2 :=
      sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem hits_le (M : ℕ) (U : Finset ℕ) (m : ℕ) : (hits M U m).card ≤ M := by
  refine le_trans ?_ (card_range M).le
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    exact mem_range.mpr (mem_Ico.mp (mem_product.mp (mem_filter.mp hz).1).2).2
  · rintro ⟨d,k⟩ hi ⟨e,l⟩ hj he
    change k = l at he
    subst l
    have hk : 0 < k := (mem_Ico.mp (mem_product.mp (mem_filter.mp hi).1).2).1
    have hd : d = e := Nat.eq_of_mul_eq_mul_left hk
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    rw [hd]

theorem grid_bound {S : Finset ℕ} {v : ℕ → ℝ} (hs : Data v S) (hS : 0 < S.card)
    {B r : ℝ} (hb : 0 ≤ B) (hr : ∀ p ∈ S, ((around v S p B).card:ℝ) ≤ r*S.card)
    {M H R : ℕ} (hh : 0 < H) {U : Finset ℕ} (hu : U ⊆ Ioc H (2*H))
    (hR : ∀ m, (hits M U m).card ≤ R) :
    ∑ d ∈ U, bandMass v S M d ≤ R*(2*M*H*r+B) := by
  rw [grid_eq v S hh hu]
  have hf := block_bound hs hS hb hr (M*(2*H))
  push_cast at hf
  calc
    _ ≤ ∑ m ∈ range (M*(2*H)), (R:ℝ)*(signal v S m)^2 := by
      exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hR m)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.trans_eq (by ring)) (by positivity)

theorem prime_hits {M : ℕ} {U : Finset ℕ}
    (hp : ∀ d ∈ U, Nat.Prime d ∧ M ≤ d) (m : ℕ) : (hits M U m).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨d,k⟩ hi ⟨e,l⟩ hj
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hj,hf⟩ := mem_filter.mp hj
  obtain ⟨hd,hk⟩ := mem_product.mp hi
  obtain ⟨hu,hl⟩ := mem_product.mp hj
  change k*d = m at he
  change l*e = m at hf
  obtain ⟨hp',hle⟩ := hp d hd
  have hdv : d ∣ l*e := (he.trans hf.symm) ▸ (dvd_mul_left d k)
  have hnd : ¬ d ∣ l := fun h => (mem_Ico.mp hl).2.not_ge
    (hle.trans (Nat.le_of_dvd (mem_Ico.mp hl).1 h))
  have hde := (Nat.prime_dvd_prime_iff_eq hp' (hp e hu).1).mp
    ((hp'.dvd_mul.mp hdv).resolve_left hnd)
  subst e
  have hkl := Nat.eq_of_mul_eq_mul_right hp'.pos (he.trans hf.symm)
  rw [hkl]

end HeckeShadow.Pole
