import Conjectures.TriangleLogSaving.Gi02.Change

open Finset Filter Real DR
open scoped Topology Classical
noncomputable section
namespace PhaseWin

theorem block {D : Finset ℕ} {x : ℕ} {t : ℝ} (hx : 1024 ≤ x)
    (ht : 1 ≤ t) (hl : t^8 = log x)
    (hD : ∀ n ∈ D, n ∈ Ico x (2*x) ∧ Even n) :
    ∃ b : ℕ → ℕ, pause x D b ∧ ((D.image b).card:ℝ) ≤ 4*t^4 ∧
      (wh x:ℝ)*t^4 ≤ 2*x := by
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have ht4 : 1 ≤ t^4 := one_le_pow₀ ht
  have tp : 0 < t^4 := by linarith
  have hw : wh x = ⌈(x:ℝ)/t^4⌉₊ := by
    unfold wh
    rw [← hl, show t^8 = (t^4)^2 by ring, Real.sqrt_sq tp.le]
  have lo : (x:ℝ) ≤ (wh x:ℝ)*t^4 := by
    rw [hw]
    exact (div_le_iff₀ tp).mp (Nat.le_ceil _)
  have wp : 0 < wh x := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at lo
    exact xp.not_ge lo
  let q := fun n : ℕ => n / wh x
  have pick : ∀ i, ∃ m, i ∈ D.image q → m ∈ D ∧ q m = i := by
    intro i
    by_cases hi : i ∈ D.image q
    · obtain ⟨m, hm⟩ := mem_image.mp hi
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose rep hr using pick
  refine ⟨rep ∘ q, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hm, he⟩ := hr (q n) (mem_image_of_mem q hn)
    refine ⟨(hD _ hm).1, (hD _ hm).2, ?_⟩
    have eq := congrArg (fun i => wh x * i) he
    dsimp only [q] at eq
    have h1 := Nat.mod_add_div n (wh x)
    have h2 := Nat.mod_add_div (rep (q n)) (wh x)
    rw [eq] at h2
    have h3 := Nat.mod_lt n wp
    have h4 := Nat.mod_lt (rep (q n)) wp
    simp only [Function.comp_apply]
    omega
  · have sub : D.image q ⊆ range (2*x / wh x + 1) := by
      intro i hi
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Ico.mp (hD n hn).1).2.le))
    rw [← image_image]
    have hc := card_image_le (s := D.image q) (f := rep)
    have hd := hc.trans ((card_le_card sub).trans_eq (card_range _))
    have hu : ((2*x / wh x : ℕ):ℝ) * wh x ≤ 2*(x:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2*x) (wh x)
    have hh : ((2*x / wh x : ℕ):ℝ) ≤ 2*t^4 := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < wh x by exact_mod_cast wp)
      nlinarith only [hu, lo]
    refine (Nat.cast_le.mpr hd).trans ?_
    push_cast
    linarith
  · have htx : t^4 ≤ (x:ℝ) := by
      calc
        _ ≤ t^8 := pow_le_pow_right₀ ht (by decide)
        _ = log x := hl
        _ ≤ x := by linarith [Real.log_le_sub_one_of_pos xp]
    rw [hw]
    have hc := (lt_div_iff₀ tp).mp (show (⌈(x:ℝ)/t^4⌉₊:ℝ)-1 < x/t^4 by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (x:ℝ)/t^4 by positivity)])
    linarith

end PhaseWin
