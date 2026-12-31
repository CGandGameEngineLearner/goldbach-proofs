import Conjectures.TriangleLogSaving.Gr06.BCut
import Conjectures.TriangleLogSaving.Gr06.UpLine
import Conjectures.TriangleLogSaving.Gr06.UpMoment

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV
open SiftGU
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

def distinctRows (R : Finset J) (s : J → I → ℤ) :=
  ∀ j ∈ R, ∀ k ∈ R, j ≠ k → ∃ a, s j a ≠ s k a

private def tax (N : ℕ) (j k : J) (t : ℤ) : ℝ :=
  if j = k then 1 else if t = 0 then cash N^130 else cost t.natAbs ^ (130^3)

private lemma tn (N : ℕ) (j k : J) (t : ℤ) : 0 ≤ tax N j k t := by
  unfold tax
  split_ifs
  · exact zero_le_one
  · exact Even.pow_nonneg (by decide) _
  · exact pow_nonneg (zero_le_one.trans (one_le_cost _)) _

private lemma total (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (R : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ),
    R.card ≤ 130 → Aff f s → frame N T R f → distinctRows R s →
    (∑ z ∈ grid I T M, (1 + ∑ j ∈ R, ∑ k ∈ R, tax N j k (f j z - f k z))) ≤
       C*(grid I T M).card := by
  obtain ⟨C,hC,h⟩ := upMoment (I:=I) A M ha hm
  refine ⟨1+130*130*(C+1),by positivity,?_⟩
  filter_upwards [h] with T h
  intro N R f s hr hf he hd
  let G := grid I T M
  have bound (j) (hj : j ∈ R) (k) (hk : k ∈ R) :
      (∑ z ∈ G, tax N j k (f j z-f k z)) ≤ (C+1)*G.card := by
    by_cases hjk : j=k
    · simp only [tax,hjk,↓reduceIte,sum_const,nsmul_eq_mul,mul_one]
      nlinarith only [mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) G.card)]
    obtain ⟨a,ha'⟩ := hd j hj k hk hjk
    have hu := h (fun z => f j z-f k z) a (s j a - s k a) (sub_ne_zero.mpr ha')
      (by intro z y;rw [hf j,hf k];ring) (by
        intro z hz
        have hz' : z ∈ grid I T 1 := inGrid.mpr fun i => ⟨(inGrid.mp hz i).1,one_dvd _⟩
        have u := he z hz' j hj
        have v := he z hz' k hk
        rw [Set.mem_Icc] at u v
        change 8*(N:ℤ) ≤ _ ∧ _ ≤ 15*(N:ℤ) at u v
        rw [abs_le]; omega)
    simp only [tax,ite_eq_right hjk]
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h1 : (R.card:ℝ) ≤ 130 := by exact_mod_cast hr
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm (s := grid I T M)]
  calc
    _ ≤ (G.card:ℝ) + ∑ _j ∈ R, ∑ _k ∈ R, (C+1)*G.card := by
      apply add_le_add le_rfl
      refine sum_le_sum fun j hj => ?_
      rw [sum_comm]
      exact sum_le_sum (fun k hk => bound j hj k hk)
    _ = (1+R.card*(R.card:ℝ)*(C+1))*G.card := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

private lemma oneFiber {N : ℕ} {R : Finset J} {c : ℝ} (a : J → ℤ)
    (g : 1 ≤ cash N) (hc : 1 ≤ c) (hr : R.card ≤ 130)
    (h : (∀ j ∈ R, ∀ k ∈ R, j ≠ k → a j ≠ a k) →
      ((((range N).filter (fun (x : ℕ) => ∀ j ∈ R, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a j)).card:ℝ) *
       cash N^R.card ≤ c*N*(1 + ∑ j ∈ R, ∑ k ∈ R, cost (a j-a k).natAbs ^ (130^3)))) :
    ((((range N).filter (fun (x : ℕ) => ∀ j ∈ R, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a j)).card:ℝ) *
       cash N^R.card ≤ c*N*(1 + ∑ j ∈ R, ∑ k ∈ R, tax N j k (a j-a k))) := by
  by_cases hh : ∀ j ∈ R, ∀ k ∈ R, j ≠ k → a j ≠ a k
  · refine (h hh).trans_eq ?_
    apply congrArg (fun b => c*N*(1+b))
    refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    by_cases e : j=k
    · simp [tax,e,cost]
    · simp [tax,e,sub_ne_zero.mpr (hh j hj k hk e)]
  push Not at hh
  obtain ⟨j,hj,k,hk,hne,he⟩ := hh
  apply mul_le_mul _ _ (pow_nonneg (by linarith : 0 ≤ cash N) _) (by positivity)
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hc)
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))
  · refine (pow_le_pow_right₀ g hr).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    refine le_trans ?_ (single_le_sum (f := fun j => ∑ k ∈ R, tax N j k (a j-a k))
      (fun _ _ => sum_nonneg (fun _ _ => tn _ _ _ _)) hj)
    simpa [tax,hne,he] using (single_le_sum (f := fun k => tax N j k (a j-a k))
      (fun _ _ => tn _ _ _ _) hk)

theorem upDry (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (R : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ),
    R.card ≤ 130 → Aff f s → frame N T R f → distinctRows R s →
    ∀ (a : I), (∀ j ∈ R, s j a = 1) →
      net N T M R ∅ f * cash N^R.card ≤ C*(grid I T M).card := by
  obtain ⟨b,hb,h⟩ := total (I:=I) (J:=J) A M ha hm
  obtain ⟨c,hc,h'⟩ := upLine
  refine ⟨(1+c)*A*(2*M)*b,by positivity,?_⟩
  have ht : Tendsto (fun T : ℕ => A*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T ha) tendsto_id
  filter_upwards [h,ht.eventually h',eventually_ge_atTop M] with T h h' hT
  intro N R f s hr hf he hd a hl
  have hg : 1 ≤ cash N := by
    apply Finset.one_le_prod₀
    intro p hp
    have h1 : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    rw [one_le_div (by linarith)]
    linarith
  have htax (z : I → ℕ) :
      (∑ y ∈ cells T M, EngineV.value N R ∅ f (repl a z y))*cash N^R.card ≤
      (1+c)*N*(1+∑ j ∈ R, ∑ k ∈ R, tax N j k (f j z - f k z)) := by
    let r (j : J) := f j z - (z a:ℤ)
    have hF := oneFiber r hg (show 1 ≤ 1+c by linarith) hr (fun dis => by
      refine (h' J R r hr dis).trans ?_
      gcongr
      · exact add_nonneg zero_le_one (sum_nonneg (fun _ _ => sum_nonneg
          (fun _ _ => pow_nonneg (zero_le_one.trans (one_le_cost _)) _)))
      · linarith)
    simp only [r,sub_sub_sub_cancel_right] at hF
    refine le_trans ?_ hF
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hg) _)
    simp only [EngineV.value,prod_empty,sum_boole]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨hy,hdry⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hy).1)
      (Nat.le_mul_of_pos_left T ha)),?_⟩
    intro j hj p hp
    have hu := hdry j hj p hp
    rwa [hf j,hl _ hj,one_mul,show f j z + ((y:ℤ)-z a) = y+(f j z-z a) by ring] at hu
  have hs := sum_le_sum (s := grid I T M) (fun z _ => htax z)
  rw [← sum_mul,swap_grid a T M (EngineV.value N R ∅ f),← mul_sum] at hs
  obtain ⟨hp,_,hmul⟩ := cells_size T M hm hT
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hp)
  rw [net, ← mul_assoc]
  refine hs.trans ?_
  calc
    _ ≤ (1+c)*N*(b*(grid I T M).card) :=
      mul_le_mul_of_nonneg_left (h _ _ _ hr hf he hd) (by positivity)
    _ ≤ (1+c)*((A:ℝ)*(2*M*(cells T M).card))*(b*(grid I T M).card) := by
      have hu : (T:ℝ) ≤ 2*M*(cells T M).card := by exact_mod_cast hmul
      unfold N
      rw [Nat.cast_mul]
      gcongr
    _ = _ := by ring
end PairV
