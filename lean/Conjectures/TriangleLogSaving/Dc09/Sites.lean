import Conjectures.TriangleLogSaving.Dc09.Frame
import Conjectures.TriangleLogSaving.Dc06.Many
import Conjectures.TriangleLogSaving.Dc06.Setup
import Conjectures.TriangleLogSaving.Dc06.Sigma
import Conjectures.TriangleLogSaving.Dc04

-- Uses our verified DC06 and DC04 estimates, including the DC06 use of EstermannAlmostAllPolylog (registry seed contribution).
-- The exceptional set comparison adapts our verified DC05 Exceptional argument.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology

def rich (K N : ℕ) (u : ℝ) : Prop :=
    let Y := 8^K
    let X := N/2
    let D := (2^(K-1)*X-1).sqrt+1
    let d := sqrt ((2:ℝ)^(K-1)*X)
    Region K Y N D X ((X:ℝ)/d) d (log ((N:ℝ)/Y)/6) u

private theorem nearScale {Y N : ℕ} {u : ℝ} (hy : 1024 ≤ Y) (hn : Y ≤ N)
    (hs : u ≤ 1/100000) (hd : log ((N:ℝ)/Y)/6 ≤ u/100) : 8*N ≤ 9*Y := by
  have hY : (0:ℝ) < Y := by positivity
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := add_one_le_exp (-log ((N:ℝ)/Y))
  rw [exp_neg, exp_log (by positivity), inv_div] at h
  have hh : (8:ℝ)/9 ≤ (Y:ℝ)/N := by linarith
  have hn' : 8*(N:ℝ) ≤ 9*Y := by linarith [(le_div_iff₀ hN).mp hh]
  exact_mod_cast hn'

private theorem richSize {K Y N D : ℕ} {X V d δ : ℝ} (g : Site K Y N D X V d δ)
    (hk : 10^12 ≤ (K:ℝ)) (hg : (N:ℝ) ≤ 10^9*(gold N).card*(log Y)^2) :
    sg N*X/((K:ℝ)*(log Y)^3) ≤ (gold N).card := by
  have hL : 0 < log Y := by linarith [g.large]
  have hX : 0 ≤ X := by linarith [g.half, Nat.cast_nonneg (α := ℝ) N]
  have hK : 0 < (K:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity : 0 < (K:ℝ)*(log Y)^3)]
  rw [g.half] at hg
  linarith only [mul_le_mul_of_nonneg_right (sup_sg g) hX,
    mul_le_mul_of_nonneg_right hg hL.le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ ((gold N).card:ℝ)*(log Y)^3 by positivity),
    show 0 ≤ ((gold N).card:ℝ)*(log Y)^3 by positivity]

theorem sites (u : ℝ) (hu : 0 < u) (hs : u ≤ 1/100000) (A : ℕ) (ha : 1 ≤ A) :
    ∀ᶠ K : ℕ in atTop, let Y : ℕ := 8^K
    let L := log Y
    let δ := fun N : ℕ => log ((N:ℝ)/Y)/6
    let J := (Ico Y (2*Y)).filter fun N : ℕ => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ) ∧
      δ N ≤ u/100 ∧ 10^6 ≤ u^2*δ N*K
    ((J.filter fun N => ¬rich K N u).card : ℝ) ≤ Y/L^A := by
  obtain ⟨y₀,h₀⟩ := Conjectures.TriangleLogSaving.Dc04 (A+12) (by omega)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (8:ℕ))
  filter_upwards [Lanes.setup, ht.eventually (Lanes.many (A+1) (by omega)),
    ht.eventually (eventually_ge_atTop y₀), ht.eventually (eventually_ge_atTop 1024),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((10:ℝ)^12)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((10:ℝ)^6/u)),
    ht.eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2))] with K hset hmany hy hy' hk huK hL
  intro Y L δ J
  change 2 ≤ L at hL
  have hp : 0 < L := by linarith
  have hdc := h₀ Y hy hy'
  extract_lets E box' ok at hdc
  let B := E.filter fun N => ¬Nice Y N
  let C := (Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ ¬((N:ℝ) ≤ 10^9*(gold N).card*L^2)
  have hB : (B.card:ℝ) ≤ (Y:ℝ)/L^(A+1) := by
    refine le_trans ?_ (hdc.trans ?_)
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro N hn
      obtain ⟨hn,hbad⟩ := mem_filter.mp hn
      refine (@Finset.mem_filter ℕ (fun n => ¬ok n) (fun _ => Classical.propDecidable _) E N).mpr
        ⟨hn, fun hok => hbad ?_⟩
      intro U V s t hU hV hZU hZV huu hub hvv hvb hlo hhi
      exact (hok U V s t hU hV hZU hZV huu hub hvv hvb hlo hhi).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by omega : 12 ≤ A+12)))
    · change (Y:ℝ)/L^(A+12) ≤ _
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by omega : A+1 ≤ A+12))
  have hC : (C.card:ℝ) ≤ (Y:ℝ)/L^(A+1) := hmany
  have sub : (J.filter fun N => ¬rich K N u) ⊆ B ∪ C := by
    intro N hn
    obtain ⟨hj,hr⟩ := mem_filter.mp hn
    obtain ⟨hi,he,hlo,hd,hd'⟩ := mem_filter.mp hj
    obtain ⟨hyl,hyu⟩ := mem_Ico.mp hi
    by_cases hn' : Nice Y N
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨hi,he,fun hg => hr ?_⟩))
      have hz := nearScale hy' hyl hs hd
      have g := (hset Y N le_rfl hyu hyl hz he hlo hn').1
      refine ⟨g,rfl,hu,hs,hd,?_,hd',sup_sg g,richSize g hk hg⟩
      exact (div_le_iff₀ hu).mp huK |>.trans_eq (mul_comm _ _)
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩,hn'⟩))
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le B C))
  rw [Nat.cast_add] at hc
  refine hc.trans ((add_le_add hB hC).trans ?_)
  rw [pow_succ, ← div_div, ← add_div, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ (Y:ℝ)/L^A by positivity)]

end Dike
