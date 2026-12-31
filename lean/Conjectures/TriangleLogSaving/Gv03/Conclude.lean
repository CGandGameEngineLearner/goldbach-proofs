import Conjectures.TriangleLogSaving.Gv03.Geom

open Filter
namespace CellP

private lemma fullRate (n : ℕ) (ht : 2 ≤ tau n) :
    ((seg n).card : ℝ) / (stepM n : ℝ) * rat (Nat.primesLE (boundP n)) = rate n := by
  have h2 : 2 ∈ Nat.primesLE (boundP n) := by
    refine Nat.mem_primesLE.mpr ⟨(Nat.le_floor ?_), Nat.prime_two⟩
    push_cast
    linarith [Real.add_one_le_exp (tau n)]
  unfold rate extent step rat oddP
  rw [← Finset.mul_prod_erase _ _ h2, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv,
    div_eq_mul_inv _ (2 * (stepM n : ℝ)), mul_inv_rev]
  ring

theorem conclude (hl : ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
    |(((bigB n).filter (fun x => seen n x = j+1)).card:ℝ) -
       (bigB n).card * (Real.exp (-rate n) * expo (rate n) j)| ≤ ε * (bigB n).card) : (open scoped Classical in
∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
let cnt := fun (S : Finset ℕ) (r : ℕ) => (S.filter fun x => x % (2*m)=r).card
let H := B.filter fun x => cnt U (x % (2*m)) = j+1
let P := (Finset.Icc (2 : ℕ) n).filter fun (p : ℕ) => p.Prime ∧ Real.log p ≤ Real.sqrt L
let μ := (I.card : ℝ) / (m:ℝ) * ∏ p ∈ P, (1-1/(p:ℝ))
|(H.card:ℝ) - (B.card:ℝ) * Real.exp (-μ) * μ^j / (j.factorial:ℝ)| ≤ ε*B.card) := by
  intro j ε he
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 ((hl j ε he).and geom)
  refine ⟨n₀, ?_⟩
  intro n hn hlarge _
  obtain ⟨h, _, ht, hb, _⟩ := h₀ n hn
  have hi : ((Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n) = seg n := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, seg, Finset.mem_Ico, start, finish]
    omega
  have hp : ((Finset.Icc (2 : ℕ) n).filter fun (p : ℕ) => p.Prime ∧ Real.log p ≤ tau n) =
      Nat.primesLE (boundP n) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    have hiff (hpr : p.Prime) : Real.log p ≤ tau n ↔ p ≤ boundP n := by
      have hpos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      rw [Real.log_le_iff_le_exp hpos, boundP, Nat.le_floor_iff (Real.exp_pos _).le]
    constructor
    · exact fun ⟨_, hpr, hlog⟩ => ⟨(hiff hpr).mp hlog, hpr⟩
    · rintro ⟨hpb, hpr⟩
      exact ⟨⟨hpr.two_le, by omega⟩, hpr, (hiff hpr).mpr hpb⟩
  dsimp only
  unfold tau at hp
  rw [hi, hp]
  change |(((bigB n).filter (fun x => seen n x = j+1)).card:ℝ) -
    (bigB n).card * Real.exp (-(((seg n).card : ℝ) / stepM n * rat (Nat.primesLE (boundP n)))) *
    (((seg n).card : ℝ) / stepM n * rat (Nat.primesLE (boundP n)))^j / (j.factorial:ℝ)| ≤
    ε * (bigB n).card
  rw [fullRate n ht]
  simpa only [expo, ← mul_div_assoc, mul_assoc] using h

end CellP
