import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutConcentration

noncomputable section
namespace FTOD.EndWindow

open Finset Equiv Filter
open scoped Classical

variable {r l : ℕ} {β : ℝ}

variable {b t δ : ℝ} {k n : ℕ}

lemma covered_mgf (hr : r ≤ l) (hb : 0 < β) (hp : 0 < b) (k : ℕ) (u : Fin n → X l)
    (hd : ∀ i j, i ≠ j → Disjoint (Axis.slide (boxSites r l) (u i))
      (Axis.slide (boxSites r l) (u j))) :
    let U := univ.biUnion fun i => Axis.slide (boxSites r l) (u i)
    av l β (fun σ => Real.exp (-b * cnt U k σ)) ≤
      (Real.exp (loss β b k r) * lap r β b k)^n := by
  let B := fun i => Axis.slide (boxSites r l) (u i)
  let U := univ.biUnion B
  have h := patch_cover hr hb k (show |(0:ℝ)| ≤ b by rw [abs_zero]; exact hp.le)
    (le_of_eq (abs_of_pos hp)) univ u (fun i _ j _ hij => hd i j hij)
  rw [lap_zero r hb, one_pow, mul_one,lap_zero l hb,one_mul,card_univ,Fintype.card_fin] at h
  have he : Zval β k (blend U 0 b) = av l β (fun σ => Real.exp (-b * cnt U k σ)) := by
    rw [Zval_eq]
    refine congrArg (av l β) (funext fun σ => ?_)
    have h0 := tally_blend U 0 b k σ
    rw [zero_add,zero_mul,zero_add] at h0
    rw [h0,neg_mul]
  exact he.symm.le.trans h

theorem block_tail (hr : r ≤ l) (hb : 0 < β) (hp : 0 < b)
    (hdens : lap r β b k ≤ Real.exp (-b * (t+2*δ) * V r))
    (hs : loss β b k r ≤ b*δ * V r)
    (u : Fin n → X l) (hd : ∀ i j, i ≠ j → Disjoint (Axis.slide (boxSites r l) (u i))
      (Axis.slide (boxSites r l) (u j)))
    (P : Perm (X l) → Prop) [DecidablePred P]
    (hc : ∀ σ, P σ → ∀ i, cnt (Axis.slide (boxSites r l) (u i)) k σ ≤ t * V r) :
    av l β (fun σ => if P σ then 1 else 0) ≤ Real.exp (-(b*δ)*n*V r) := by
  let B := fun i => Axis.slide (boxSites r l) (u i)
  let U := univ.biUnion B
  have hm (σ : Perm (X l)) (h : P σ) : cnt U k σ ≤ n * (t * V r) := by
    have hh : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint B :=
      fun i _ j _ hij => hd i j hij
    rw [cnt,sum_biUnion hh]
    exact (sum_le_sum (fun i _ => hc σ h i)).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  let d := b * (n * (t * V r))
  have he : av l β (fun σ => if P σ then 1 else 0) ≤
      Real.exp d * av l β (fun σ => Real.exp (-b * cnt U k σ)) := by
    rw [← av_mul]
    refine av_mono hb fun σ => ?_
    by_cases h : P σ
    · rw [ite_eq_left h,← Real.exp_add]
      apply Real.one_le_exp
      exact (by dsimp [d]; linarith only [mul_le_mul_of_nonneg_left (hm σ h) hp.le])
    · rw [ite_eq_right h]
      positivity
  refine he.trans (mul_le_mul_of_nonneg_left (covered_mgf hr hb hp k u hd)
    (Real.exp_pos _).le |>.trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (lap_pos _ hb b k).le)
    (mul_le_mul_of_nonneg_left hdens (Real.exp_pos _).le) n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold d
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) n)]

def rawBox (R : ℕ) (u : X l) : Finset (X l) :=
  (univ : Finset (Fin 3 → Fin R)).image (fun x j => u j + ((x j).val:ZMod (l+3)))

theorem rawBox_eq (r : ℕ) (u : X l) :
    rawBox (r+3) u = Axis.slide (boxSites r l) u := by
  ext z
  rw [rawBox,mem_image,Axis.slide_box_mem]
  constructor
  · rintro ⟨w,_,rfl⟩
    refine ⟨(sideEquiv r).symm w,?_⟩
    funext i
    simp only [coord,sideEquiv,Equiv.coe_fn_symm_mk,Pi.add_apply]
    rw [ZMod.val_natCast_of_lt (w i).isLt]
    exact add_comm _ _
  · rintro ⟨w,rfl⟩
    refine ⟨sideEquiv r w,mem_univ _,?_⟩
    funext i
    exact add_comm _ _

lemma cnt_raw (B : Finset (X l)) (σ : Perm (X l)) (k : ℕ) :
    cnt B k σ ≤ ((B.filter (fun x => k < ((List.range (V l+1)).filter
      (fun j => decide (0 < j ∧ (σ^j) x = x))).headD 0)).card:ℝ) := by
  rw [cnt,sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,by rw [head_period]; exact alive_lt hx⟩

theorem endgame {m : ℝ} (hb : 0 < β) (k : ℕ) (hp : 2*m ≤ floorRate β k)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ l ≥ N, ∀ R : ℕ, N ≤ R → R ≤ l+3 →
      ∀ (n : ℕ) (u : Fin n → X l),
      let B := fun i => (Finset.univ : Finset (Fin 3 → Fin R)).image
        (fun x j => u i j + ((x j).val:ZMod (l+3)))
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      av l β (fun σ => if ∀ i, (((B i).filter (fun x =>
        k < ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0)).card:ℝ) <
        (2*m-ε)*(R:ℝ)^3 then 1 else 0) ≤ Real.exp (-c*n*(R:ℝ)^3) := by
  let δ := ε/4
  let t := 2*m-ε
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : t+2*δ < floorRate β k := by unfold t δ; linarith only [he,hp]
  obtain ⟨b,hb',hd⟩ := above_lap hb ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.and (surface_small β b k (mul_pos hb' hδ)))
  refine ⟨b*δ,N+3,mul_pos hb' hδ,?_⟩
  intro l _ R hR hr n u B h
  let r := R-3
  have h1 : N ≤ r := by unfold r; omega
  have h2 : r ≤ l := by unfold r; omega
  have hv : (R:ℝ)^3 = (V r:ℝ) := by
    unfold V
    rw [show r+3=R by unfold r; omega,Nat.cast_pow]
  have hbq (i : Fin n) : B i = Axis.slide (boxSites r l) (u i) := by
    change rawBox R (u i) = _
    rw [← rawBox_eq,show r+3=R by unfold r; omega]
  have hdis (i j : Fin n) (hne : i ≠ j) :
      Disjoint (Axis.slide (boxSites r l) (u i)) (Axis.slide (boxSites r l) (u j)) := by
    rw [← hbq,← hbq]
    exact h i j hne
  obtain ⟨hD,hS,_⟩ := hN r h1
  rw [hv]
  apply block_tail h2 hb hb' hD hS u hdis
  intro σ hσ i
  rw [← hbq]
  exact (cnt_raw (B i) σ k).trans (hσ i).le

end FTOD.EndWindow
end
