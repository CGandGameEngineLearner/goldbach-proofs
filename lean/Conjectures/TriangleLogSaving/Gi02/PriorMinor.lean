import Conjectures.TriangleLogSaving.Gi02.PriorMinorCore
import Conjectures.TriangleLogSaving.Gi02.PriorMinorScale

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses our verified DC04 Fourier and minor arc estimates and GH08 definitions.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc
open MinorAux

private theorem prodWave (n : ℕ) (hi j : Bool) (i : ℕ) :
  let s := (tagged n hi j).filter (fun h => Nat.log 2 h.1 = i)
  let X := s.image Prod.fst
  let Y := s.image Prod.snd
  s = (X ×ˢ Y).filter (fun h => okU n h.1 h.2) := by
  let s := (tagged n hi j).filter (fun h => Nat.log 2 h.1 = i)
  let X := s.image Prod.fst
  let Y := s.image Prod.snd
  have mem (x y : ℕ) : (x,y) ∈ s ↔
      (((x ∈ Icc 2 n ∧ y ∈ Icc 2 n) ∧ x.Prime ∧ n < x^3 ∧ x ≤ y ∧
        n ≤ 4*(x*y) ∧ 2*(x*y) < n ∧ n < y.minFac^4) ∧
        (if hi then n^2 < x^5 else x^5 ≤ n^2) ∧ (if j then ¬y.Prime else y.Prime)) ∧
        Nat.log 2 x = i := by simp only [s, tagged, tones, mem_filter, mem_product]
  have he : s = (X ×ˢ Y).filter (fun h => okU n h.1 h.2) := by
    ext ⟨x,y⟩
    conv_rhs => rw [mem_filter, mem_product]
    constructor
    · intro h
      obtain ⟨⟨⟨_,_,_,h₁,h₂,h₃,_⟩,_⟩,_⟩ := (mem x y).mp h
      exact ⟨⟨mem_image_of_mem Prod.fst h,mem_image_of_mem Prod.snd h⟩,h₁,h₂,h₃⟩
    rintro ⟨⟨hx',hy'⟩,h₁,h₂,h₃⟩
    obtain ⟨⟨z,v⟩,hv,rfl⟩ := mem_image.mp hx'
    obtain ⟨⟨w,t⟩,hw,rfl⟩ := mem_image.mp hy'
    obtain ⟨⟨⟨⟨hz,_⟩,hp,hc,_⟩,hl,_⟩,hd⟩ := (mem z v).mp hv
    obtain ⟨⟨⟨⟨_,ht⟩,_,_,_,_,_,hm⟩,_,hj⟩,_⟩ := (mem w t).mp hw
    exact (mem z t).mpr ⟨⟨⟨⟨hz,ht⟩,hp,hc,h₁,h₂,h₃,hm⟩,hl,hj⟩,hd⟩
  exact he

private theorem dyadWave {T n : ℕ} {a : ℝ} (g : big T n) (ha : ¬near n a (T^400))
    (hi j : Bool) (i : ℕ) :
    ‖∑ h ∈ (tagged n hi j).filter (fun h => Nat.log 2 h.1 = i), e (a*(h.1*h.2:ℕ))‖ *
      (T:ℝ)^3 ≤ 5*(n:ℝ) := by
  let s := (tagged n hi j).filter (fun h => Nat.log 2 h.1 = i)
  let X := s.image Prod.fst
  let Y := s.image Prod.snd
  let B := 2^(i+1)
  change ‖∑ h ∈ s, e (a*(h.1*h.2:ℕ))‖ * (T:ℝ)^3 ≤ _
  rcases s.eq_empty_or_nonempty with hs|⟨⟨p,u⟩,hs⟩
  · rw [hs, sum_empty, norm_zero, zero_mul]; positivity
  have mem (x y : ℕ) : (x,y) ∈ s ↔
      (((x ∈ Icc 2 n ∧ y ∈ Icc 2 n) ∧ x.Prime ∧ n < x^3 ∧ x ≤ y ∧
        n ≤ 4*(x*y) ∧ 2*(x*y) < n ∧ n < y.minFac^4) ∧
        (if hi then n^2 < x^5 else x^5 ≤ n^2) ∧ (if j then ¬y.Prime else y.Prime)) ∧
        Nat.log 2 x = i := by simp only [s, tagged, tones, mem_filter, mem_product]
  have aux {x y : ℕ} (h : (x,y) ∈ s) : x ∈ Icc 1 B ∧ y ∈ range (n/B+1) ∧ Okay T n (n/B) B := by
    obtain ⟨⟨⟨_,hx,hc,hu,_,hr,_⟩,_⟩,hi'⟩ := (mem x y).mp h
    obtain ⟨hb,hb'⟩ := dyadic hx.pos hi'
    refine ⟨mem_Icc.mpr ⟨hx.pos,hb.le⟩, mem_range.mpr (Nat.lt_succ_of_le ?_),
      MinorAux.scale g hx.pos hc hu hr hb hb'⟩
    rw [Nat.le_div_iff_mul_le (hx.pos.trans hb)]
    exact (Nat.mul_le_mul_left y hb').trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using hr.le)
  have hx : X ⊆ Icc 1 B := by
    intro x h
    obtain ⟨⟨q,v⟩,hv,rfl⟩ := mem_image.mp h
    exact (aux hv).1
  have hy : Y ⊆ range (n/B+1) := by
    intro y h
    obtain ⟨⟨q,v⟩,hv,rfl⟩ := mem_image.mp h
    exact (aux hv).2.1
  have he : s = (X ×ˢ Y).filter (fun h => okU n h.1 h.2) := prodWave n hi j i
  have hh := core (aux hs).2.2 ha X Y hx hy
  rw [he, sum_filter, sum_product, sum_comm]
  simpa only [MinorAux.inner,Nat.cast_mul,mul_assoc] using hh

theorem minorWave {T n : ℕ} {a : ℝ} (g : big T n) (ha : ¬near n a (T^400)) (hi j : Bool) :
    ‖wave n hi j a‖*(log n)^2 ≤ 1000*(n:ℝ) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by have := g.1; omega)
  have hn : 0 < n := by
    have := g.2.2.2
    exact_mod_cast (show (0:ℝ) < n by exact lt_of_lt_of_le (by positivity) this)
  have hd : Set.MapsTo (fun h : ℕ × ℕ => Nat.log 2 h.1) (tagged n hi j) (range (2*T+1)) := by
    intro h hh
    have hm := mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hh).1).1).1
    exact depth g (by omega) hm.2
  have hb : ‖wave n hi j a‖ * (T:ℝ)^3 ≤ (2*T+1:ℝ)*(5*n) := by
    unfold wave
    rw [← sum_fiberwise_of_maps_to hd]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ (T:ℝ)^3)).trans
    rw [sum_mul]
    exact (sum_le_sum (fun i _ => dyadWave g ha hi j i)).trans (by simp)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl g.2.1 2) (norm_nonneg _)).trans
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < T by linarith)
  rw [mul_assoc, ← pow_succ]
  exact hb.trans (by nlinarith)
end FArc
