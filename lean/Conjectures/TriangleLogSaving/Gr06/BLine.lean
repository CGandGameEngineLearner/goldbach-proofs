import Conjectures.TriangleLogSaving.Gr06.BLineSieve

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Line with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV
open Crown

open LineAux

private theorem sizeLine (A M T : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M) (ht : M ≤ T) :
    2*(1/(4*(A:ℝ)*M*penalty))*(A*T:ℕ) ≤ (T/M:ℕ)/penalty := by
  have hp : 0 < penalty := exp_pos _
  have hdiv : T ≤ 2*(T/M)*M := by
    have h₁ := Nat.mod_lt T hm
    have h₂ := Nat.div_add_mod T M
    have h₃ := Nat.mul_le_mul_left M ((Nat.le_div_iff_mul_le hm).mpr
      (show 1*M ≤ T by simpa using ht))
    rw [Nat.mul_one] at h₃
    rw [Nat.mul_assoc,Nat.mul_comm (T/M)]
    omega
  rw [Nat.cast_mul]
  field_simp
  exact_mod_cast (show 2*T ≤ 4*M*(T/M) by nlinarith only [hdiv])

theorem line (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M)
    (hd : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
     let N := A*T
     ∀ (m : ℕ) (F : Finset ℤ), F.card ≤ m → m ≤ 130 →
       (∀ a ∈ F, ∀ p : ℕ, p.Prime → p ∣ M → ¬ (p:ℤ) ∣ a) →
       c*(N:ℝ) ≤ (((range T).filter (fun x => M ∣ x ∧ ∀ a ∈ F, ∀ p ∈ (Y N).primesLE,
         ¬(p:ℤ) ∣ (x:ℤ)+a)).card:ℝ) * cash N ^ m := by
  have hp : 0 < penalty := exp_pos _
  let c := 1/(4*(A:ℝ)*M*penalty)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun T : ℕ => A*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T ha) tendsto_id
  have hl : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ready, (hl.comp ht).eventually_ge_atTop (3/c),
    eventually_ge_atTop M] with T hN hL hT
  intro N m F hf hmax hgood
  obtain ⟨k,g,cut⟩ := hN
  let P := ban N M
  have hs : P ⊆ (Y N).primesLE := filter_subset _ _
  have hb (p : ℕ) (h : p ∈ P) : 300 < p :=
    lt_of_not_ge fun e => (mem_filter.mp h).2 (hd p (Nat.prime_of_mem_primesLE (hs h)) e)
  let B := fun p : ℕ => F.image (fun (a : ℤ) => -(a:ZMod p)*(M:ZMod p)⁻¹)
  have hcount (p : ℕ) (_ : p ∈ P) : (B p).card ≤ m := card_image_le.trans hf
  have hn : T/M ≤ N := (Nat.div_le_self T M).trans (Nat.le_mul_of_pos_left T ha)
  have hw := sift g cut hn hmax P hs hb B hcount
  have he : 3*(N:ℝ)/level N ≤ c*N := by
    change 3/c ≤ level N at hL
    rw [div_le_iff₀ g.lp]
    have hx := (div_le_iff₀ hc).mp hL
    nlinarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) N)]
  have hu : 2*c*(N:ℝ) ≤ (T/M:ℕ)/penalty := sizeLine A M T ha hm hT
  apply le_trans (b := (((range (T/M)).filter (fun z => ∀ p ∈ P, (z:ZMod p) ∉ B p)).card:ℝ) *
      cash N^m)
  · linarith only [hw,he,hu]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg g.price.1.le _)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun z => M*z) ?_ (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hm e)
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hz) hm).trans_le
    (Nat.mul_div_le T M)),dvd_mul_right _ _,?_⟩
  intro a ha' p hpr hdiv
  have pp := Nat.prime_of_mem_primesLE hpr
  by_cases hpm : p ∣ M
  · have hx : (p:ℤ) ∣ (↑(M*z:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_left hpm z
    exact hgood a ha' p pp hpm ((dvd_add_right hx).mp hdiv)
  have : Fact p.Prime := ⟨pp⟩
  have hne : (M:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff M p).mp hpm
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
  push_cast at eq
  apply hz' p (mem_filter.mpr ⟨hpr,hpm⟩)
  refine mem_image.mpr ⟨a,ha',?_⟩
  rw [← div_eq_mul_inv,div_eq_iff hne,mul_comm]
  exact (eq_neg_of_add_eq_zero_left eq).symm

end EngineV
