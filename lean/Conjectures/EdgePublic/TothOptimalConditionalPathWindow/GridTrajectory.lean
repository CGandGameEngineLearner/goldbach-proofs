import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.GridTrace
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingNetworkBase

namespace TothOCW

noncomputable section
open scoped Classical
open Finset

variable {d L N j : ℕ} [NeZero L]

private lemma bit_weights {ι : Type} [Fintype ι] (k : ι → ℕ)
    (hk : ∀ i, k i ≤ 1) {p : ℝ} (hp : p < 1) :
    (∏ i, if k i = 0 then 1-p else p) =
      (1-p) ^ Fintype.card ι * (p/(1-p)) ^ (∑ i, k i) := by
  have aux (i) : (if k i = 0 then 1-p else p) = (1-p) * (p/(1-p)) ^ k i := by
    have h := hk i
    by_cases he : k i = 0
    · simp [he]
    · rw [if_neg he, show k i = 1 by omega, pow_one, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
  simp_rw [aux]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum]

lemma grid_bit_weights (k : Fin j × Fin N → GridDir d → ℕ) (hk : ∀ i, jumpsOfCnt (k i) ≤ 1)
    (f : Fin j × Fin (numLayers d N) → Prop) [DecidablePred f] (β : ℝ)
    (he : (∑ p, if f p then 1 else 0) = ∑ i, jumpsOfCnt (k i)) :
    gridPatternWeight β k = ∏ p, if f p then pEdge β N else 1 - pEdge β N := by
  let w := fun p : (Fin j × Fin N) × GridDir d => k p.1 p.2
  let b := fun p => if f p then (1 : ℕ) else 0
  have hw : ∀ p, w p ≤ 1 := fun p =>
    (Finset.single_le_sum (f := k p.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2)).trans (hk p.1)
  have hb : ∀ p, b p ≤ 1 := by intro p; unfold b; split <;> decide
  have hc : Fintype.card ((Fin j × Fin N) × GridDir d) = Fintype.card (Fin j × Fin (numLayers d N)) := by
    simp [GridDir, numLayers]; ring
  have hs : (∑ i, w i) = ∑ i, b i := by
    rw [Fintype.sum_prod_type]
    exact he.symm
  have h1 := bit_weights w hw (pEdge_lt_one (β := β) (N := N))
  rw [hc, hs, ← bit_weights b hb pEdge_lt_one, Fintype.prod_prod_type] at h1
  refine h1.trans ?_
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : f p <;> simp [b,h]

lemma gridTrace_jump_sum (hd : 0 < d) (u : Fin j → ℕ → Tor d L)
    (hk : ∀ (a : Fin j) (r : Fin N),
      u a (r.val+1) = u a r.val ∨ ∃ m, mate m (u a r.val) = u a (r.val+1)) :
    (∑ p : Fin j × Fin (numLayers d N),
      if gridTrace (u p.1) (p.2.val+1) ≠ gridTrace (u p.1) p.2.val then (1 : ℕ) else 0) =
      ∑ i : Fin j × Fin N, if u i.1 (i.2.val+1) = u i.1 i.2.val then 0 else 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (gridLayerEquiv hd N)
    (fun s => if gridTrace (u a) (s.val+1) ≠ gridTrace (u a) s.val then (1 : ℕ) else 0),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  exact gridTrace_changes hd (u a) r (hk a r)

variable {Ξ : Type} {Nproc : GridDir d → ℝ → Ξ → ℕ} {ξ : Ξ}
  {x y : Fin d → ℤ} {β : ℝ} {n M K : ℕ}

lemma grid_walk_bound (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ)) (h0 : ∀ δ ξ, Nproc δ 0 ξ = 0)
    (hb : 0 < β) (hN : 0 < N) (hG : GoodRW Nproc x y β n M K j ξ)
    (a : Fin j) {r : ℕ} (hr : r ≤ N) :
    rhoZ (gridWalk Nproc x ξ (gridTime β N a.val r)) x ≤ (K : ℝ) := by
  have ht := (gridTime_bound hb hN a.val hr).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.isLt) hb.le)
  exact (rhoZ_le_of_grid_walk hmon h0 ht x).trans (Nat.cast_le.mpr hG.2.2.1)

lemma grid_walk_sep (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ)) (h0 : ∀ δ ξ, Nproc δ 0 ξ = 0)
    (hb : 1 ≤ β) (hN : 0 < N) (hG : GoodRW Nproc x y β n (M+2) K j ξ)
    (hKL : 4*K < L) {a b : Fin j} (hab : a ≠ b) {r : ℕ} (hr : r ≤ N) :
    let z := fun a : Fin j => gridWalk Nproc x ξ (gridTime β N a.val r)
    (M : ℝ) + 2 < rhoT (redT (L := L) (z a)) (redT (L := L) (z b)) := by
  intro z
  have hb0 : 0 < β := by linarith
  have hlt : rhoZ (z a) (z b) < (L : ℝ) / 2 := by
    have hR : 4 * (K : ℝ) < (L : ℝ) := by exact_mod_cast hKL
    have h₁ : rhoZ (z a) x ≤ K := grid_walk_bound hmon h0 hb0 hN hG a hr
    have h₂ : rhoZ (z b) x ≤ K := grid_walk_bound hmon h0 hb0 hN hG b hr
    rw [rhoZ_symm (z b)] at h₂
    linarith [rhoZ_tri (z a) x (z b)]
  rw [rhoT_redT_eq_rhoZ hlt]
  have htime : (r : ℝ) * (β / N) ≤ β := by
    calc (r : ℝ) * (β / N) ≤ (N : ℝ) * (β / N) := by gcongr
      _ = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hN.ne')
  have aux (i l : Fin j) (hil : i.val < l.val) : (M : ℝ) + 2 < rhoZ (z i) (z l) := by
    have h : M+2 < lInfDist (z i) (z l) :=
      goodRW_implies_all_real_sep Nproc hmon hb hG i.val l.val hil l.isLt _ (by positivity) htime
    simpa using grid_sep_lt h
  rcases lt_or_gt_of_ne hab with h | h
  · exact aux a b h
  · rw [rhoZ_symm]; exact aux b a h

lemma gridTrace_sep (hd : 0 < d) (u : Fin j → ℕ → Tor d L)
    (hk : ∀ (a : Fin j) (r : Fin N),
      u a (r.val+1) = u a r.val ∨ ∃ m, mate m (u a r.val) = u a (r.val+1))
    (hs : ∀ (a b : Fin j), a ≠ b → ∀ r ≤ N, (M : ℝ) + 2 < rhoT (u a r) (u b r))
    (s : Fin (numLayers d N + 1)) (a b : Fin j) (hab : a ≠ b) :
    (M : ℝ) < rhoT (gridTrace (u a) s.val) (gridTrace (u b) s.val) := by
  by_cases h : s.val < numLayers d N
  · let r : Fin N := ⟨s.val / (2*d), roundOf_lt hd (⟨s.val,h⟩ : Fin (numLayers d N))⟩
    have aux (c : Fin j) : rhoT (gridTrace (u c) s.val) (u c r.val) ≤ 1 :=
      gridTrace_near hd _ s.val (hk c r)
    have h1 := rhoT_tri (u a r.val) (gridTrace (u a) s.val) (gridTrace (u b) s.val)
    rw [rhoT_symm (u a r.val) (gridTrace (u a) s.val)] at h1
    linarith only [hs a b hab r.val r.isLt.le, h1, aux a, aux b,
      rhoT_tri (u a r.val) (gridTrace (u b) s.val) (u b r.val)]
  · rw [show s.val = 2*d*N by change s.val = numLayers d N; omega,
        gridTrace_start hd, gridTrace_start hd]
    linarith only [hs a b hab N le_rfl]


/-- A separated reference trajectory gives a path in the layered network,
with the same likelihood for its discrete switch record. -/
theorem grid_trajectory (hd : 0 < d) (hL : Even L) (hN : 0 < N)
    (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ)) (h0 : ∀ δ ξ, Nproc δ 0 ξ = 0)
    (hb : 1 ≤ β) (hG : GoodRW Nproc x y β n (M+2) K j ξ)
    (hy : gridWalk Nproc x ξ ((j : ℝ) * β) = y)
    (hxy : x ≠ y) (hM : 4 ≤ M) (hKL : 4*K < L) (hc : GridSimple Nproc β N j ξ) :
    ∃ γ : GoodTraj d L N j hL hd hN (redT x) (redT y) M K,
      γ.ordWeight β = gridPatternWeight (j := j) (N := N) β (gridCounts Nproc β ξ) ∧
      ∀ a : Fin j, ∀ r : ℕ, ∀ hr : r ≤ N,
        γ.pos a ⟨2*d*r, Nat.lt_succ_of_le (Nat.mul_le_mul_left (2*d) hr)⟩ =
          redT (gridWalk Nproc x ξ (gridTime β N a.val r)) := by
  have hb0 : 0 < β := by linarith
  have hj := hG.1
  let u := fun (a : Fin j) (r : ℕ) => redT (L := L) (gridWalk Nproc x ξ (gridTime β N a.val r))
  have hk (a : Fin j) (r : Fin N) :
      u a (r.val+1) = u a r.val ∨ ∃ m, mate m (u a r.val) = u a (r.val+1) :=
    (grid_walk_rounds hL hmon x hb0 hN hc a r).1
  let pos := fun (a : Fin j) (s : Fin (numLayers d N + 1)) => gridTrace (u a) s.val
  have hinit (a : Fin j) : pos a ⟨0, by omega⟩ =
      redT (gridWalk Nproc x ξ ((a.val : ℝ) * β)) := by
    have h := gridTrace_start hd (u a) 0
    simpa [pos,u,gridTime] using h
  have hend (a : Fin j) : pos a ⟨numLayers d N, by omega⟩ =
      redT (gridWalk Nproc x ξ (((a.val+1 : ℕ) : ℝ) * β)) := by
    change gridTrace (u a) (2*d*N) = _
    rw [gridTrace_start hd]
    unfold u
    rw [gridTime_end β hN]
  have he : (∑ p : Fin j × Fin (numLayers d N),
      if pos p.1 p.2.succ ≠ pos p.1 p.2.castSucc then (1 : ℕ) else 0) =
      ∑ i : Fin j × Fin N, jumpsOfCnt (gridCounts Nproc β ξ i) := by
    refine (gridTrace_jump_sum hd u hk).trans ?_
    exact Finset.sum_congr rfl fun i _ => (grid_walk_rounds hL hmon x hb0 hN hc i.1 i.2).2
  have hK : rhoZ y x ≤ (K : ℝ) :=
    (hy ▸ (rhoZ_le_of_grid_walk (ξ := ξ) hmon h0 (le_refl ((j : ℝ)*β)) x)).trans (Nat.cast_le.mpr hG.2.2.1)
  have hinj (v w : Fin d → ℤ) (hv : rhoZ v x ≤ K) (hw : rhoZ w x ≤ K)
      (heq : redT (L := L) v = redT w) : v = w := by
    have h1 : rhoZ v x < (L : ℝ)/2 := by
      have : 4*(K : ℝ) < (L : ℝ) := by exact_mod_cast hKL
      linarith
    have h2 : rhoZ w x < (L : ℝ)/2 := by
      have : 4*(K : ℝ) < (L : ℝ) := by exact_mod_cast hKL
      linarith
    rw [← liftT_redT h1, ← liftT_redT h2, heq]
  have hxx : rhoZ x x ≤ K := by rw [rhoZ_self]; positivity
  have hxyT : redT (L := L) x ≠ redT y := fun h => hxy (hinj x y hxx hK h)
  have hstart : pos ⟨0,by omega⟩ ⟨0,by omega⟩ = redT x := by
    rw [hinit]
    simp only [Nat.cast_zero,zero_mul]
    congr 1; funext i; simp [gridWalk,h0]
  have hseam (a : Fin j) (ha : a.val + 1 < j) :
      pos a ⟨numLayers d N, by omega⟩ = pos ⟨a.val+1,ha⟩ ⟨0,by omega⟩ := by
    rw [hend,hinit]
  have hlast : pos ⟨j-1,by omega⟩ ⟨numLayers d N,by omega⟩ = redT y := by
    rw [hend]
    dsimp only
    rw [Nat.sub_add_cancel hj, hy]
  have hint (a : Fin j) (ha : 0 < a.val) :
      pos a ⟨0,by omega⟩ ≠ redT x ∧ pos a ⟨0,by omega⟩ ≠ redT y := by
    rw [hinit]
    have hr : rhoZ (gridWalk Nproc x ξ ((a.val : ℝ) * β)) x ≤ K := by
      simpa [gridTime] using grid_walk_bound hmon h0 hb0 hN hG a (Nat.zero_le N)
    have hn : gridWalk Nproc x ξ ((a.val : ℝ) * β) ∉ ({x,y} : Finset (Fin d → ℤ)) :=
      hG.2.2.2.1 a.val ha a.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ⟨fun h => hn.1 (hinj _ _ hr hxx h), fun h => hn.2 (hinj _ _ hr hK h)⟩
  have hstep (a : Fin j) (s : Fin (numLayers d N)) : pos a s.succ = pos a s.castSucc ∨
      pos a s.succ = mate (layerM hd s) (pos a s.castSucc) := by
    obtain ⟨⟨r,k⟩,rfl⟩ := (gridLayerEquiv hd N).surjective s
    rw [gridLayer_match]
    exact (gridTrace_step hd (u a) r k (hk a r)).1
  have hsep := gridTrace_sep (M := M) hd u hk
    (fun _ _ h _ hr => grid_walk_sep hmon h0 hb hN hG hKL h hr)
  have hjumps : (Finset.univ.filter (fun p : Fin j × Fin (numLayers d N) =>
      pos p.1 p.2.succ ≠ pos p.1 p.2.castSucc)).card ≤ K := by
    rw [Finset.sum_boole,grid_sum_jumps Nproc hmon hb0 hN] at he
    exact (show _ = _ from he).le.trans hG.2.2.1
  let γ : GoodTraj d L N j hL hd hN (redT x) (redT y) M K :=
    ⟨hj,hxyT,hM,pos,hstart,hseam,hlast,hint,hstep,hsep,hjumps⟩
  refine ⟨γ, ?_, fun a r _ => gridTrace_start hd (u a) r⟩
  have h := grid_bit_weights (j := j) (N := N) (gridCounts Nproc β ξ) hc
    (fun p => pos p.1 p.2.succ ≠ pos p.1 p.2.castSucc) β he
  simpa only [GoodTraj.ordWeight, GoodTraj.jumpBit, γ, decide_eq_true_eq] using h.symm

end
end TothOCW
