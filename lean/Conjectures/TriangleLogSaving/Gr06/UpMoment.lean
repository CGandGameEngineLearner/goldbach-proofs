import Conjectures.TriangleLogSaving.Gr06.BCube
import Conjectures.TriangleLogSaving.Gr05.MomentAux
import Conjectures.TriangleLogSaving.Gr05.Bank

-- Uses our GR05 moment and sieve bounds and kamyururi's SiftGU.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open Crown EngineV SiftGU

private theorem fiber (N k : ℕ) (g : Bank N k) (S : Finset ℕ) (F : ℕ → ℤ)
    (hf : Function.Injective F) (hb : ∀ i ∈ S, |F i| ≤ 30*(N:ℤ)) (m : ℕ) :
    (∑ i ∈ S, if F i = 0 then cash N^130 else cost (F i).natAbs ^ m) ≤
      (2*(1+30*exp (2^m)))*(N:ℝ) := by
  let W (n : ℕ) := if n = 0 then cash N^130 else cost n ^ m
  let t (i : ℕ) := (decide (F i < 0), (F i).natAbs)
  have hi : Function.Injective t := by
    intro i j e
    simp [t] at e
    apply hf
    omega
  have hs : S.image t ⊆ insert (false, 0) ((univ : Finset Bool) ×ˢ Icc 1 (30*N)) := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    have := abs_le.mp (hb i h)
    simp [t]
    omega
  have hw (n : ℕ) : 0 ≤ W n := by
    unfold W
    split
    · exact pow_nonneg g.price.1.le _
    exact pow_nonneg (zero_le_one.trans (one_le_cost n)) _
  have hc : cash N^130 ≤ (N:ℝ) := by
    have hr : 1 ≤ rack N := g.l.trans g.r
    exact (pow_le_pow_left₀ g.price.1.le g.price.2 130).trans
      (((pow_le_pow_right₀ g.l (by decide)).trans g.room).trans
        ((le_self_pow₀ hr (by decide : (10000:ℕ) ≠ 0)).trans_eq g.full))
  have hsum : (∑ n ∈ Icc 1 (30*N), W n) ≤ exp (2^m)*↑(30*N) := by
    refine le_trans ?_ (costMoment (30*N) m)
    exact sum_le_sum fun n hn => by simp [W, Nat.ne_of_gt (mem_Icc.mp hn).1]
  calc
    _ = ∑ x ∈ S.image t, W x.2 := by rw [sum_image hi.injOn]; simp [W,t]
    _ ≤ ∑ x ∈ insert (false, 0) ((univ : Finset Bool) ×ˢ Icc 1 (30*N)), W x.2 :=
      sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hw _
    _ ≤ _ := by
      rw [sum_insert (by simp)]
      have hw0 : W 0 ≤ (N:ℝ) := by simpa [W] using hc
      simp only [sum_product, sum_const, nsmul_eq_mul]
      simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat]
      push_cast at hsum
      linarith [Nat.cast_nonneg (α := ℝ) N]

theorem upMoment {I : Type} [Fintype I] [DecidableEq I] (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (f : (I → ℕ) → ℤ) (a : I) (d : ℤ), d ≠ 0 →
      (∀ z y, f (repl a z y) = f z + d * ((y:ℤ)-z a)) →
      (∀ z ∈ grid I T M, |f z| ≤ 30*(N:ℤ)) →
      (∑ z ∈ grid I T M, if f z = 0 then cash N^130 else cost (f z).natAbs ^ (130^3)) ≤
        C*(grid I T M).card := by
  let m : ℕ := 130^3
  let D := 2*(1+30*exp (2^m))
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D*A*(2*M), by positivity, ?_⟩
  have ht : Tendsto (fun t : ℕ => A*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t ha) tendsto_id
  filter_upwards [ht.eventually bank, eventually_ge_atTop M] with T h hT
  obtain ⟨k,g⟩ := h
  intro N f a d hne hf hb
  obtain ⟨hp,_,hs⟩ := cells_size T M hm hT
  have hs' : (T:ℝ) ≤ 2*M*(cells T M).card := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < ((cells T M).card : ℝ) by exact_mod_cast hp)
  rw [← swap_grid a]
  calc
    _ ≤ ∑ _z ∈ grid I T M, D*(N:ℝ) := by
      refine sum_le_sum fun z hz => fiber N k g _ (fun y => f (repl a z y)) ?_
        (fun y hy => hb _ (repl_grid hz a hy)) m
      intro i j e
      simp only [hf, add_right_inj] at e
      have := mul_left_cancel₀ hne e
      omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      unfold N
      push_cast
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg A)) hd.le)
        (Nat.cast_nonneg _)).trans_eq (by ring)

end PairV
