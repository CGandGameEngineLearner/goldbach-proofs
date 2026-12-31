import Conjectures.TriangleLogSaving.Gu06.Pad
import Conjectures.TriangleLogSaving.Gu06.Pool
import Conjectures.TriangleLogSaving.Gu06.Coll
import Conjectures.TriangleLogSaving.Gu06.Nums
import Conjectures.TriangleLogSaving.Gu06.Geo
import Conjectures.TriangleLogSaving.Gu06.EvenT
import Conjectures.TriangleLogSaving.Gu06.Lower

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RoughH

-- Work at t = (log n)^(1/24). The main term uses three roots and t^12 long shifts.
-- The repeated residue classes are paid for by clouds with four or five roots.
private theorem build (n : ℕ) (hn : 1024 ≤ n) (he : Even n)
    (C t : ℝ) (hC : 1 ≤ C) (ht : 100000000*C ≤ t) (hl : t^24 = Real.log n)
    (hn' : 2*t^24 ≤ n) (hs : Supply n t C) (hc : Cap n t) :
    ∃ X S T : Finset ℕ, config n (modH n) (t^20) X S T ∧
    (n:ℝ) ≤ 128*C*t^48*(X ∩ T).card := by
  have ht1 : 1 ≤ t := by linarith
  let m := modH n
  obtain ⟨hm,H,J,hH,hJ,hj0,h1,h2,h3⟩ := geo n hn t (by linarith) hl
  have hJ' : Times n m J := ⟨hJ,hj0⟩
  let P := pool n t H
  have hP : ∀ p ∈ P, p.2 ∈ H ∧ filled n p.2 p.1 t := by
    intro p hp
    obtain ⟨d,hd,h⟩ := mem_biUnion.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨_,hd',_⟩ := hH d hd
    obtain ⟨h,hx,hx'⟩ := mem_filter.mp hx
    exact ⟨hd, show d > 0 by omega,hx,hx',(mem_filter.mp h).2⟩
  obtain ⟨da,db,hpc,hda,hdb⟩ := costPair ht1 hH hJ' hc P hP
  let U := windowH n (t^20) {0}
  let V := windowH n (t^20) {-(n:ℤ)}
  obtain ⟨du,hux,hu,hdu⟩ := oneCase hn ht1 hC hs hc hJ' 0 (Or.inl rfl)
  obtain ⟨dv,hvx,hv,hdv⟩ := oneCase hn ht1 hC hs hc hJ' (-(n:ℤ)) (Or.inr rfl)
  have ha : (H.card:ℝ)*n ≤ C*t^60*(((P.image fun p => p.1 % m).card:ℝ)+da+db) := by
    have ht' : 0 < t := by linarith
    have hC' : 0 < C := by linarith
    exact (poolSum n m H t C hn he hs hH).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpc) (by positivity))
  obtain ⟨q,k,hq,hq',hk,hk',hu',hv',hz⟩ :=
    nums n H.card J.card (P.image fun p => p.1 % m).card (U.image fun i => i % m).card
      (V.image fun i => i % m).card da db du dv C t hC ht hn' h1 h2 h3 hu hv ha hdu hdv hda hdb
  let A := P.image fun p => (p.1,p.1+p.2)
  rw [hl] at hq hq'
  have hA : k ≤ (A.image fun p => p.1 % m).card := by
    apply hk'.trans
    apply card_le_card
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(p.1,p.1+p.2),mem_image.mpr ⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨X,S,T,hx,hc'⟩ := pad n m k q hm (t^20) hq hq' hk A U V (by
    intro a h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact usable n m H t hn hH p hp) (by
    refine ⟨hux,fun x hx => ?_⟩
    have h := (mem_filter.mp (mem_filter.mp hx).1).2 0 (mem_singleton_self 0)
    simpa only [add_zero, Int.natAbs_natCast] using h) (by
    refine ⟨hvx,fun x hx => ?_⟩
    have h := (mem_filter.mp (mem_filter.mp hx).1).2 (-(n:ℤ)) (mem_singleton_self _)
    have hle := (mem_Icc.mp (mem_filter.mp (hvx hx)).1).2
    rwa [show ((x:ℤ)+ -(n:ℤ)).natAbs = n-x by omega] at h) hA hu' hv'
  have ht' : 0 < t := by linarith
  have hC' : 0 < C := by linarith
  exact ⟨X,S,T,hx,hz.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc') (by positivity))⟩

theorem counter (β : ℝ) (hb : β ≤ 5/6) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1024 ≤ n ∧ Even n ∧
      ∃ X S T : Finset ℕ, config n (modH n) ((Real.log n)^β) X S T ∧
        ε*((n:ℝ)/(Real.log n)^2) < (X ∩ T).card := by
  obtain ⟨C,hC,hlo⟩ := windowLower
  have hC' : 0 < C := by linarith
  obtain ⟨N₀,h⟩ := eventually_atTop.1 (hlo.and (eventual C hC))
  refine ⟨1/(256*C),by positivity,fun N => ?_⟩
  let n := 2*(N₀+N+1024)
  have hn : 1024 ≤ n := by dsimp [n]; omega
  have he : Even n := even_two_mul _
  obtain ⟨hs,t,ht,ht',hl,hn',hp,hc⟩ := h n (by dsimp [n]; omega)
  obtain ⟨X,S,T,hx,hz⟩ := build n hn he C t hC ht' hl hn' (hs t ht hl) hc
  have hw : (Real.log n)^β ≤ t^20 := hp ▸ Real.rpow_le_rpow_of_exponent_le
    (hl ▸ one_le_pow₀ ht) hb
  refine ⟨n,by dsimp [n]; omega,hn,he,X,S,T,?_,?_⟩
  · obtain ⟨h1,h2,⟨h3,h4⟩,⟨h5,h6⟩,h7⟩ := hx
    exact ⟨h1,fun x h => hw.trans_lt (h2 x h),⟨h3,fun x h => hw.trans_lt (h4 x h)⟩,
      ⟨h5,fun x h => hw.trans_lt (h6 x h)⟩,h7⟩
  · have ht0 : 0 < t := by linarith
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [← hl, ← pow_mul, div_mul_div_comm, one_mul, div_lt_iff₀ (by positivity)]
    calc
      _ < 2 * (n:ℝ) := by linarith
      _ ≤ 2 * _ := mul_le_mul_of_nonneg_left hz (by norm_num)
      _ = _ := by ring

end RoughH
