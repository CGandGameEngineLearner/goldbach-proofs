module

public import EHP.RealSliceInterpolationRemainder
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Polynomial Finset Set

namespace EHP

/-- After i derivatives, at least M+i interpolation nodes are available.
A positive block consumes that number of derivatives before the next
interpolation. Any admissible choice of blocks is allowed. -/
def admissibleInterpolationBlocks (M i : ℕ) : List ℕ → Prop
  | [] => True
  | l::ls => 0<l ∧ l≤M+i ∧ admissibleInterpolationBlocks M (i+l) ls

private theorem interpolation_at_distance (P : ℝ[X]) (l : ℕ) (S : Set ℝ) (a b : ℝ)
    (hS : S=Icc a b) (x d B : ℝ) (hx : x∈S) (_hd : 0≤d) (hB : 0≤B)
    (hn : l≤realRootCountIn P S) (hsep : ∀ y∈S, |x-y|≤d)
    (hder : ∀ y∈S, |(derivative^[l] P).eval y|≤B) :
    |P.eval x|≤d^l/(l.factorial:ℝ)*B := by
  classical
  unfold realRootCountIn at hn
  obtain ⟨t,ht,hcard⟩ := Finset.exists_subset_card_eq hn
  have hm {y : ℝ} (hy : y∈t) : y∈S ∧ P.eval y=0 := by
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp (ht hy)
    exact ⟨hs,isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)⟩
  apply (real_polynomial_interpolation_bound P t a b x B (hS ▸ hx)
    (fun _ hy => hS ▸ (hm hy).1) (fun _ hy => (hm hy).2)
    (fun y hy => by rw [hcard]; exact hder y (hS.symm ▸ hy))).trans
  rw [hcard]
  apply mul_le_mul_of_nonneg_right _ hB
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∏ _∈t, d := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun y hy => hsep y (hm hy).1)
    _ = d^l := by rw [Finset.prod_const,hcard]

/-- Bound valid on the whole interval, with every interpolation block
using distances at most 2s. -/
theorem iterated_interpolation_on_interval (P : ℝ[X]) (s B : ℝ) (hs : 0≤s) (hB : 0≤B)
    (M k : ℕ) (hn : ∀ j, j<k → M+j≤realRootCountIn (derivative^[j] P) (Icc (-s) s))
    (hder : ∀ x∈Icc (-s) s, |(derivative^[k] P).eval x|≤B)
    (i : ℕ) (ls : List ℕ) (hk : i+ls.sum=k) (ha : admissibleInterpolationBlocks M i ls)
    (x : ℝ) (hx : x∈Icc (-s) s) :
    |(derivative^[i] P).eval x|≤(2*s)^ls.sum/((ls.map Nat.factorial).prod:ℝ)*B := by
  induction ls generalizing i x with
  | nil =>
    have he : i=k := by simpa using hk
    simpa [he] using hder x hx
  | cons l ls ih =>
    obtain ⟨hl,hcount,hrest⟩ := ha
    have hik : i<k := by simp only [List.sum_cons] at hk; omega
    have hsum : (i+l)+ls.sum=k := by simpa [Nat.add_assoc] using hk
    let U := (2*s)^ls.sum/((ls.map Nat.factorial).prod:ℝ)*B
    have hU : 0≤U := by dsimp [U]; positivity
    have hrestB (y : ℝ) (hy : y∈Icc (-s) s) :
        |(derivative^[l] (derivative^[i] P)).eval y|≤U := by
      rw [←Function.iterate_add_apply,Nat.add_comm l i]
      exact ih (i+l) hsum hrest y hy
    have hstep := interpolation_at_distance (derivative^[i] P) l (Icc (-s) s) (-s) s rfl
      x (2*s) U hx (by positivity) hU (hcount.trans (hn i hik))
      (fun y hy => abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩) hrestB
    apply hstep.trans_eq
    simp only [U,List.sum_cons,List.map_cons,List.prod_cons,Nat.cast_mul,pow_add,div_eq_mul_inv,mul_inv_rev]
    ring

/-- The first block at the center of the interval uses s instead of 2s. -/
theorem iterated_interpolation_at_zero (P : ℝ[X]) (s B : ℝ) (hs : 0≤s) (hB : 0≤B)
    (M k : ℕ) (hn : ∀ j, j<k → M+j≤realRootCountIn (derivative^[j] P) (Icc (-s) s))
    (hder : ∀ x∈Icc (-s) s, |(derivative^[k] P).eval x|≤B)
    (i l : ℕ) (ls : List ℕ) (hk : i+(l+ls.sum)=k)
    (ha : admissibleInterpolationBlocks M i (l::ls)) :
    |(derivative^[i] P).eval 0| ≤ s^l*(2*s)^ls.sum/
      ((l.factorial:ℝ)*((ls.map Nat.factorial).prod:ℝ))*B := by
  obtain ⟨hl,hcount,hrest⟩ := ha
  have hik : i<k := by omega
  have hsum : i+l+ls.sum=k := by omega
  let U := (2*s)^ls.sum/((ls.map Nat.factorial).prod:ℝ)*B
  have hU : 0≤U := by dsimp [U]; positivity
  have htail (y : ℝ) (hy : y∈Icc (-s) s) : |(derivative^[l] (derivative^[i] P)).eval y|≤U := by
    rw [←Function.iterate_add_apply,Nat.add_comm l i]
    exact iterated_interpolation_on_interval P s B hs hB M k hn hder (i+l) ls hsum hrest y hy
  have hstep := interpolation_at_distance (derivative^[i] P) l (Icc (-s) s) (-s) s rfl
    0 s U ⟨by linarith,hs⟩ hs hU (hcount.trans (hn i hik))
    (fun y hy => by simpa only [zero_sub,abs_neg] using abs_le.mpr hy) htail
  apply hstep.trans_eq
  simp only [U,div_eq_mul_inv,mul_inv_rev]
  ring

end EHP
