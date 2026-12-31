import Conjectures.TriangleLogSaving.Eg05.PairBoundary

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W α β L : ℕ} [NeZero L] {A B : Side}
  {w v : ℤ → Twin → ℂ} {u b : Twin → ℝ} {S T : Finset (ZMod L)}

/-- The two frequency thresholds used in comparing the exact and projected counts. -/
structure Thresholds (M W α β : ℕ) (S T : Finset (ZMod L)) : Prop where
  room : Room M L
  size : PairSize W α β
  span : Span M W
  broad : W^3000 ≤ M
  cutShort : ∃ Q N, ShortArcs M W Q N S
  third : ∀ t ∉ S, MatrixBound ((α:ZMod L)*t) (M^2) M ((W^50000)^2)
  fit : W^50000 ≤ M
  second : ∀ t ∉ T, MatrixBound ((↑(-(α:ℤ)):ZMod L)*t) M M (W^400)
  sparse : (T.card:ℝ)*M^2 ≤ (L:ℝ)*W^2000
  local_bound : ∀ t ∈ T, ∃ Q N : ℕ, 0 < N ∧ Major Q N t ∧
    ((Q:ℝ)*(1 + M*(8*((W*M:ℕ):ℝ)/N)))^2 ≤ (W:ℝ)^3000

def err (M W L : ℕ) := (L:ℝ)*M^8 / W^120

namespace Thresholds

variable (p : Thresholds M W α β S T) (h : Valid A M W) (g : Valid B M W)
include p h g

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
lemma small_off (hc : Regular A B M W α β w v) :
    ‖phaseOff A B α β M W w v (univ \ T)‖ ≤ err M W L := by
  have hA := h.off_support p.span p.size p.room.big w
  have hB := g.off_support p.span p.size p.room.big v
  obtain ⟨⟨u,hw⟩,⟨b,hv⟩,_⟩ := hc
  have hp := Cloud.minor hA hB α β (heights M W) (univ \ T)
    (fun t ht => p.second t (mem_sdiff.mp ht).2)
  have h1 : (A.off α β w).energy (heights M W) ≤ (W:ℝ)^30*M^6 := hw.energy
  have h2 : (B.off α β v).energy (heights M W) ≤ (W:ℝ)^30*M^6 := hv.energy
  rw [Nat.cast_pow] at hp
  let x := ‖phaseOff A B α β M W w v (univ \ T)‖
  have hh : (W:ℝ)^400*x^2 ≤ 198*(W:ℝ)^62*L^2*M^16 := by
    refine hp.trans ?_
    have ha : 0 ≤ (A.off α β w).energy (heights M W) := by unfold Cloud.energy; positivity
    refine le_trans (b:=22*((M:ℝ)*M)^2 *
      (L*(3*(W:ℝ)*(W^30*M^6))*(L*(3*(W:ℝ)*(W^30*M^6))))) ?_ (le_of_eq (by ring))
    have hb : 0 ≤ (B.off α β v).energy (heights M W) := by unfold Cloud.energy; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity))
      (by positivity) (by positivity)) (by positivity)
  have hw' := p.span.positive
  rw [err,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  refine le_of_mul_le_mul_left ?_ (pow_pos hw' 400)
  refine (le_trans (b:=(198*(W:ℝ)^62*L^2*M^16)*(W^120)^2) ?_ ?_)
  · rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · have h0 := p.span.absorb_two (show 302+1 < 400 by decide)
      (show (198:ℝ) ≤ 10000 by norm_num)
    convert mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ (L:ℝ)^2*M^16) using 1 <;> ring

omit h g in
lemma small_edge :
    (L:ℝ)*(2*((W:ℝ)^40*M^7)) ≤ err M W L := by
  have hw := p.span.positive
  rw [err,le_div_iff₀ (by positivity)]
  have hm := (p.span.absorb (show 160 < 3000 by decide) (show (2:ℝ) ≤ 100 by norm_num)).trans
    (by exact_mod_cast p.broad : (W:ℝ)^3000 ≤ M)
  convert mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (L:ℝ)*M^7) using 1 <;> ring

omit h g in
lemma small_arc_edge :
    T.card*(8*(W:ℝ)^42*M^9) ≤ err M W L := by
  have hw := p.span.positive
  rw [err,le_div_iff₀ (by positivity)]
  have hm := (p.span.absorb (show 2162 < 3000 by decide) (show (8:ℝ) ≤ 100 by norm_num)).trans
    (by exact_mod_cast p.broad : (W:ℝ)^3000 ≤ M)
  have h1 := mul_le_mul_of_nonneg_right p.sparse (by positivity :
    0 ≤ 8*(W:ℝ)^162*M^7)
  have h2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (L:ℝ)*M^7)
  exact le_trans (le_of_eq (by ring)) (h1.trans (le_trans (le_of_eq (by ring))
    (h2.trans_eq (by ring))))

lemma compare_one (hc : Regular A B M W α β w v) :
    ‖(L:ℂ)*paired A B α β w v - phaseMass A B α β M W w v T‖ ≤
      L*(2*diagonal A B α β) + 3*err M W L := by
  let x := (L:ℂ)*paired A B α β w v
  let y := phaseOff A B α β M W w v (univ : Finset (ZMod L))
  let y' := phaseOff A B α β M W w v T
  let z := phaseMass A B α β M W w v T
  have h1 : ‖x-y‖ ≤ L*(2*(diagonal A B α β+(W:ℝ)^40*M^7)) :=
    hc.all_boundary h g p.span p.size p.room
  have h2 : ‖y-y'‖ ≤ err M W L := by
    unfold y y' phaseOff
    rw [← sum_sdiff_eq_sub (subset_univ T)]
    exact p.small_off h g hc
  have h3 : ‖y'-z‖ ≤ err M W L := by
    rw [norm_sub_rev]
    exact (hc.major_boundary p.span T).trans p.small_arc_edge
  change ‖x-z‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub x y z).trans
    ((add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub y y' z).trans
      (add_le_add h2 h3))).trans (by linarith only [p.small_edge]))

lemma phase_diff (t : ZMod L) (ht : t ∈ T) :
    ‖(∑ H ∈ heights M W, Cloud.pair
        (A.cloud α β (A.full α β)) (B.cloud α β (B.full α β)) α β H t) -
      (∑ H ∈ heights M W, Cloud.pair
        (A.cloud α β (A.cut α β S)) (B.cloud α β (B.cut α β S)) α β H t)‖ ≤
      2 * ((W:ℝ)^3000 * (magnitude W M/W^50000*magnitude W M)) := by
  let D := univ \ S
  let F := A.cloud α β (A.full α β)
  let G := B.cloud α β (B.full α β)
  let f := A.cloud α β (A.cut α β S)
  let g' := B.cloud α β (B.cut α β S)
  let U := A.cloud α β (A.cut α β D)
  let V := B.cloud α β (B.cut α β D)
  have he : (∑ H ∈ heights M W, Cloud.pair F G α β H t) -
      (∑ H ∈ heights M W, Cloud.pair f g' α β H t) =
      (∑ H ∈ heights M W, Cloud.pair U G α β H t) +
      (∑ H ∈ heights M W, Cloud.pair f V α β H t) := by
    simp only [F,G,f,g',U,V,Cloud.pair,Side.cloud,Cloud.incidence,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun H hh => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hA := h.cut_all p.span p.size p.room.big hx hh
    have hB := g.cut_all p.span p.size p.room.big hy hh
    rw [← hA,← hB,Side.cut_split S,Side.cut_split (A:=B) S]
    unfold D
    ring
  rw [he]
  obtain ⟨Q,N,hn,hmt,hw⟩ := p.local_bound t ht
  have hX (x) (hx : x ∈ A.twins) : (base2 x).1 ≤ M ∧ (base2 x).2 ≤ M :=
    ⟨(h.Dmem hx).hi.le,(h.Dmem' hx).hi.le⟩
  have hY (y) (hy : y ∈ B.twins) : (-(α:ℤ)*(base2 y).1).natAbs ≤ W*M ∧
      ((β:ℤ)*(base2 y).2).natAbs ≤ W*M := by
    simp only [base2,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact ⟨Nat.mul_le_mul p.size.al (g.Dmem hy).hi.le,Nat.mul_le_mul p.size.bl (g.Dmem' hy).hi.le⟩
  obtain ⟨q,n,hc⟩ := p.cutShort
  have hd (k) (hk : k ∈ D) := p.third k (mem_sdiff.mp hk).2
  have hR := pow_pos p.span.pos 50000
  have ha := h.dual_minor p.span p.size p.room t hd hR p.fit
  have hb := g.dual_minor p.span p.size p.room t hd hR p.fit
  have hc' := (h.cut_budget p.span p.size p.room hc).dual p.span α β t
  have hd' := (g.full_budget p.span p.size).dual p.span α β t
  have hm : 0 ≤ magnitude W M := by unfold magnitude; positivity
  have h1 := Cloud.pair_major ha hd' (by positivity) hm hmt hn α β hX hY
  have h2 := Cloud.pair_major hc' hb hm (by positivity) hmt hn α β hX hY
  rw [mul_comm (magnitude W M) (magnitude W M / _)] at h2
  rw [Nat.cast_pow] at h1 h2
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hw (by positivity))
    (mul_le_mul_of_nonneg_right hw (by positivity))

lemma major_error :
    ‖phaseMass A B α β M W (A.full α β) (B.full α β) T -
     phaseMass A B α β M W (A.cut α β S) (B.cut α β S) T‖ ≤ err M W L := by
  unfold phaseMass
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (p.phase_diff h g)).trans ?_)
  have hw := p.span.positive
  rw [sum_const,nsmul_eq_mul,err,le_div_iff₀ (by positivity)]
  have h0 := mul_le_mul_of_nonneg_right p.sparse
    (by positivity : 0 ≤ 2*(W:ℝ)^3164 *M^8 / W^50000)
  have h1 := p.span.absorb (show 5164 < 50000 by decide) (show (2:ℝ) ≤ 100 by norm_num)
  have h2 := div_le_one_of_le₀ h1 (by positivity)
  apply le_trans _ (le_trans h0 ?_)
  · apply le_of_eq; unfold magnitude; ring
  · convert mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (L:ℝ)*M^8) using 1 <;> ring

/-- Remove both high frequencies at a cost confined to the exact diagonal and a power error. -/
theorem projected :
    ‖paired A B α β (A.full α β) (B.full α β) - paired A B α β (A.cut α β S) (B.cut α β S)‖ ≤
      4*diagonal A B α β + (M:ℝ)^8/W^100 := by
  let X := (L:ℂ)*paired A B α β (A.full α β) (B.full α β)
  let Y := (L:ℂ)*paired A B α β (A.cut α β S) (B.cut α β S)
  let U := phaseMass A B α β M W (A.full α β) (B.full α β) T
  let V := phaseMass A B α β M W (A.cut α β S) (B.cut α β S) T
  have hw := p.span.positive
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  obtain ⟨q,n,hc⟩ := p.cutShort
  have h1 := p.compare_one h g (full_regular h g p.span p.size)
  have h2 := p.compare_one h g (cut_regular h g p.span p.size p.room hc)
  have h3 := p.major_error h g
  have h4 : ‖X-Y‖ ≤ L*(4*diagonal A B α β)+7*err M W L := by
    have he := norm_sub_le_norm_sub_add_norm_sub X U Y
    have hf := norm_sub_le_norm_sub_add_norm_sub U V Y
    rw [norm_sub_rev V Y] at hf
    change ‖X-U‖ ≤ _ at h1
    change ‖Y-V‖ ≤ _ at h2
    change ‖U-V‖ ≤ _ at h3
    linarith only [he,hf,h1,h2,h3]
  unfold X Y at h4
  rw [← mul_sub,norm_mul,Complex.norm_natCast] at h4
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add]
  refine h4.trans (add_le_add le_rfl ?_)
  have h5 := p.span.absorb (show 100 < 120 by decide) (show (7:ℝ) ≤ 100 by norm_num)
  rw [err,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ (L:ℝ)*M^8) using 1 <;> ring

end Thresholds
end EG05
end
