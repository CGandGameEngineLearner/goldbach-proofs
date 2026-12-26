import Conjectures.Goldbach.SurplusAffineHingeSize.Point
import Conjectures.Goldbach.SurplusAffineHingeSize.KernelBound
import Conjectures.Goldbach.SurplusAffineHingeSize.Transfer
import Conjectures.Goldbach.SurplusAffineHingeSize.Reflect
import Conjectures.Goldbach.SurplusAffineHingeSize.Exceptional

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

def Extraction : Prop := ∀ᶠ N : ℕ in atTop,
  ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ Real.sqrt N →
  ∀ n ∈ rows N g, n ∉ bad (N/g) →
    ∃ m ∈ Icc 1 N, ∃ q ∈ box N g m,
      n = m*q ∧ ¬q ∣ m ∧ |location N m q - (1 - lx N g)| ≤ width N

def FloorLarge : Prop := ∀ᶠ N : ℕ in atTop, ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ Real.sqrt N →
    (Real.log N)/4 ≤ Real.log (N/g:ℕ)

def TrivialCut : Prop := ∀ N n : ℕ, 2 ≤ N → 1 ≤ n → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
    |cut (lx N) n.primeFactors b| ≤ (n.divisors.card:ℝ)

namespace Rows

-- Each good integer is charged to one admissible pair. An upper bound
-- suffices, so the extraction need not be canonical.
set_option maxHeartbeats 2500000 in
private lemma charge {s : Finset ℕ} {N g : ℕ} (a w : ℕ → ℝ)
    (hw : ∀ m, 0 ≤ w m)
    (hx : ∀ n ∈ s, ∃ m ∈ Icc 1 N, ∃ q ∈ box N g m, n = m*q ∧ a n ≤ w m) :
    ∑ n ∈ s, a n ≤ ∑ m ∈ Icc 1 N, ((box N g m).card:ℝ) * w m := by
  let u (n m q : ℕ) := if n = m*q then w m else 0
  have hu (n m q : ℕ) : 0 ≤ u n m q := by unfold u; split <;> simp [hw]
  calc
    _ ≤ ∑ n ∈ s, ∑ m ∈ Icc 1 N, ∑ q ∈ box N g m, u n m q := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨m,hm,q,hq,he,hb⟩ := hx n hn
      refine le_trans ?_ (single_le_sum (f := fun m => ∑ q ∈ box N g m, u n m q)
        (fun m _ => sum_nonneg fun q _ => hu n m q) hm)
      refine le_trans ?_ (single_le_sum (f := u n m) (fun q _ => hu n m q) hq)
      simpa [u,he] using hb
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun m hm => ?_
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun q hq => ?_
      unfold u
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact hw _

set_option maxHeartbeats 2500000 in
lemma corr_nn (N : ℕ) (e : Finset ℕ) : 0 ≤ corr N e := by
  unfold corr
  split_ifs
  · norm_num
  · exact sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg N)
  · norm_num

def cost (N g : ℕ) := singular N * (N:ℝ) / (Real.log N)^2 / (g.totient:ℝ)

lemma cost_nn (N g : ℕ) : 0 ≤ cost N g := by
  have hs := zero_lt_one.trans_le (Kernel.singular_ge N)
  unfold cost
  positivity

set_option maxHeartbeats 2500000 in
lemma regular {N g : ℕ} (hn : 3 ≤ N) {δ b A D : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/20) (hw : width N ≤ δ/2)
    (hb : δ/2 ≤ b) (hb' : b + lx N g ≤ 0.501) (hp : 0 < D)
    (hm : ∀ z : ℝ, δ/2 ≤ z → z ≤ 1 →
      ∃ f : Finset ℕ → ℝ, (∀ e, 0 ≤ f e) ∧
        (∑ e ∈ (Nat.primesLE N).powerset, wt e * f e) ≤ A ∧
        ∀ m ∈ Icc 1 N, ∀ y : ℝ, δ/2 ≤ y → y ≤ 1 → |y-z| ≤ width N →
          |cut (lx N) m.primeFactors y| ≤ f m.primeFactors)
    (hk : ∀ m : ℕ, 1 ≤ m →
      ((box N g m).card:ℝ) ≤ D * singular N * (N:ℝ) / (Real.log N)^2 / (g.totient : ℝ) *
        ((1.01:ℝ)^m.primeFactorsList.length / (m.totient:ℝ)))
    (hx : ∀ n ∈ rows N g, n ∉ bad (N/g) →
      ∃ m ∈ Icc 1 N, ∃ q ∈ box N g m,
        n = m*q ∧ ¬q ∣ m ∧ |location N m q - (1 - lx N g)| ≤ width N) :
    ∑ n ∈ (rows N g).filter (fun n => n ∉ bad (N/g)), |cut (lx N) n.primeFactors b| ≤
      (D*(A+A+14)) * cost N g := by
  have hln : 0 ≤ lx N g := div_nonneg (Real.log_natCast_nonneg g) (Real.log_natCast_nonneg N)
  have hw₀ : 0 ≤ width N := Real.rpow_nonneg (Real.log_natCast_nonneg N) _
  have hb₁ : b ≤ 1 := by linarith
  let z := 1-lx N g-b
  obtain ⟨f,hf,hfm,hfa⟩ := hm b hb hb₁
  obtain ⟨j,hj,hjm,hja⟩ := hm z (by unfold z; linarith) (by unfold z; linarith)
  let W (e : Finset ℕ) := f e + j e + corr N e
  have hW (e : Finset ℕ) : 0 ≤ W e := add_nonneg (add_nonneg (hf e) (hj e)) (corr_nn N e)
  have hsum : ∑ e ∈ (Nat.primesLE N).powerset, wt e * W e ≤ A+A+14 := by
    simp only [W,mul_add,sum_add_distrib]
    exact add_le_add (add_le_add hfm hjm) (corr_le hn)
  apply le_trans (charge (N:=N) (g:=g) (fun n => |cut (lx N) n.primeFactors b|)
    (fun m => W m.primeFactors) (fun m => hW _) ?_)
  · calc
      _ ≤ ∑ m ∈ Icc 1 N, (D * cost N g) *
          ((1.01:ℝ)^m.primeFactorsList.length / (m.totient:ℝ) * W m.primeFactors) := by
        refine sum_le_sum fun m h => ?_
        refine (mul_le_mul_of_nonneg_right (hk m (mem_Icc.mp h).1) (hW _)).trans_eq ?_
        unfold cost
        ring
      _ ≤ (D * cost N g) * (A+A+14) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((transfer N (by omega) W hW).trans hsum)
          (mul_nonneg hp.le (cost_nn ..))
      _ = _ := by ring
  · intro n h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨m,hM,q,hQ,rfl,hqm,hy⟩ := hx n h1 h2
    refine ⟨m,hM,q,hQ,rfl,?_⟩
    let y := location N m q - b
    have hy' : |y-z| ≤ width N := by
      rw [show y-z = location N m q - (1-lx N g) by unfold y z; ring]
      exact hy
    obtain ⟨hl,hu⟩ := abs_le.mp hy'
    unfold z at hl hu
    have hl' : δ/2 ≤ y := by linarith
    have hu' : y ≤ 1 := by linarith
    have hq := (mem_filter.mp hQ).2.1
    have hy2 : |y| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (reflect N m q (mem_Icc.mp hM).1 hq hqm (by omega) b hy2).trans
      (add_le_add (add_le_add (hfa m hM b hb hb₁ (by simpa using hw₀)) (hja m hM y hl' hu' hy')) le_rfl)

end Rows
end SASH
