import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.GridPoisson
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ClockCoupling

namespace TothOCW

noncomputable section
open scoped Classical

variable {d L N : ℕ} [NeZero L]

def gridLayerEquiv (hd : 0 < d) (N : ℕ) : Fin N × Fin (2*d) ≃ Fin (numLayers d N) where
  toFun p := ⟨2*d*p.1.val + p.2.val, by
    have h := Nat.mul_le_mul_left (2*d) p.1.isLt
    rw [Nat.mul_succ] at h
    unfold numLayers
    omega⟩
  invFun s := (⟨roundOf s, roundOf_lt hd s⟩, layerM hd s)
  left_inv p := by
    rcases p with ⟨r,k⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [roundOf, layerM]
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.isLt, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  right_inv s := by
    apply Fin.ext
    change 2*d * (s.val / (2*d)) + s.val % (2*d) = s.val
    rw [Nat.add_comm, Nat.mod_add_div]

lemma gridLayer_match (hd : 0 < d) (r : Fin N) (k : Fin (2*d)) :
    layerM hd (gridLayerEquiv hd N (r,k)) = k :=
  congrArg Prod.snd ((gridLayerEquiv hd N).symm_apply_apply (r,k))

private def gridCut (x y : Tor d L) : ℕ :=
  if h : ∃ m : Fin (2*d), mate m x = y then h.choose.val else 0

private lemma gridCut_spec (x y : Tor d L) (h : ∃ m : Fin (2*d), mate m x = y) :
    ∃ m : Fin (2*d), gridCut x y = m.val ∧ mate m x = y := by
  exact ⟨h.choose, by simp [gridCut, h], h.choose_spec⟩

def gridTrace (u : ℕ → Tor d L) (s : ℕ) : Tor d L :=
  let r := s / (2*d)
  if gridCut (u r) (u (r+1)) < s % (2*d) then u (r+1) else u r

lemma gridTrace_start (hd : 0 < d) (u : ℕ → Tor d L) (r : ℕ) :
    gridTrace u (2*d*r) = u r := by
  simp [gridTrace, Nat.mul_div_cancel_left _ (show 0 < 2*d by omega)]

lemma gridTrace_apply (hd : 0 < d) (u : ℕ → Tor d L) (r k : ℕ) (hk : k ≤ 2*d)
    (h : u (r+1) = u r ∨ ∃ m, mate m (u r) = u (r+1)) :
    gridTrace u (2*d*r+k) =
      if gridCut (u r) (u (r+1)) < k then u (r+1) else u r := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [← Nat.mul_succ, gridTrace_start hd]
    rcases h with h | h
    · simp [h]
    obtain ⟨m,hm,_⟩ := gridCut_spec _ _ h
    rw [if_pos (by rw [hm]; exact m.isLt)]
  · unfold gridTrace
    rw [Nat.add_comm (2*d*r) k, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk,
      zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

lemma gridTrace_step (hd : 0 < d) (u : ℕ → Tor d L) (r : Fin N) (k : Fin (2*d))
    (h : u (r.val+1) = u r.val ∨ ∃ m, mate m (u r.val) = u (r.val+1)) :
    let s := gridLayerEquiv hd N (r,k)
    (gridTrace u (s.val+1) = gridTrace u s.val ∨
      gridTrace u (s.val+1) = mate k (gridTrace u s.val)) ∧
    (gridTrace u (s.val+1) ≠ gridTrace u s.val ↔
      u (r.val+1) ≠ u r.val ∧ gridCut (u r.val) (u (r.val+1)) = k.val) := by
  intro s
  rw [show s.val = 2*d*r.val+k.val from rfl, Nat.add_assoc,
    gridTrace_apply hd u _ _ k.isLt h, gridTrace_apply hd u _ _ k.isLt.le h]
  rcases h with he | he
  · simp [he]
  obtain ⟨m,hm,hstep⟩ := gridCut_spec _ _ he
  rw [hm]
  rcases lt_trichotomy m.val k.val with hlt | heq | hgt
  · simp [hlt, Nat.lt_succ_of_lt hlt, hlt.ne]
  · have hmk := Fin.ext heq
    subst m
    simp [hstep]
  · simp [hgt.ne', Nat.not_lt.mpr hgt, Nat.not_lt.mpr hgt.le]

lemma gridTrace_changes (hd : 0 < d) (u : ℕ → Tor d L) (r : Fin N)
    (h : u (r.val+1) = u r.val ∨ ∃ m, mate m (u r.val) = u (r.val+1)) :
    (∑ k : Fin (2*d), if gridTrace u ((gridLayerEquiv hd N (r,k)).val+1) ≠
        gridTrace u (gridLayerEquiv hd N (r,k)).val then (1 : ℕ) else 0) =
      if u (r.val+1) = u r.val then 0 else 1 := by
  simp_rw [show ∀ k : Fin (2*d), (gridTrace u ((gridLayerEquiv hd N (r,k)).val+1) ≠
      gridTrace u (gridLayerEquiv hd N (r,k)).val ↔ u (r.val+1) ≠ u r.val ∧
      gridCut (u r.val) (u (r.val+1)) = k.val) from fun k => (gridTrace_step hd u r k h).2]
  by_cases he : u (r.val+1) = u r.val
  · simp [he]
  obtain ⟨m,hm,_⟩ := gridCut_spec _ _ (h.resolve_left he)
  simp [he,hm,Fin.val_inj]

lemma gridTrace_near (hd : 0 < d) (u : ℕ → Tor d L) (s : ℕ)
    (h : u (s / (2*d)+1) = u (s / (2*d)) ∨ ∃ m, mate m (u (s / (2*d))) = u (s / (2*d)+1)) :
    rhoT (gridTrace u s) (u (s / (2*d))) ≤ 1 := by
  unfold gridTrace
  dsimp only
  split
  · rcases h with h | ⟨m,h⟩
    · rw [h, rhoT_self]; exact zero_le_one
    · rw [← h]; exact rhoT_mate_le_one _ _
  · rw [rhoT_self]; exact zero_le_one

lemma grid_direction_matching (x : Fin d → ℤ) (i : GridDir d) :
    ∃ m : Fin (2*d), mate m (redT (L := L) x) = redT (stepDir x i) := by
  let p := (redT (L := L) x i.1).val % 2
  let a := if i.2 then p else 1 - p
  have hp : p < 2 := Nat.mod_lt _ (by decide)
  have ha : a < 2 := by unfold a; split <;> omega
  let m : Fin (2*d) := ⟨2*i.1.val + a, by have := i.1.isLt; omega⟩
  have hi : mdir m = i.1 := by apply Fin.ext; dsimp [mdir,m]; omega
  have he : mpar m = a := by dsimp [mpar,m]; omega
  refine ⟨m, ?_⟩
  unfold mate isAnchor stepDir
  rw [hi, he]
  cases hb : i.2
  · have hne : (redT (L := L) x i.1).val % 2 ≠ a := by change p ≠ a; simp [a,hb]; omega
    simp [hne, redT_prevZ]
  · simp [a, hb, p, redT_tipZ]


lemma grid_incr_match (hL : Even L) {x y : Fin d → ℤ} {c : GridDir d → ℕ}
    (hxy : y - x = incOfCnt c) (hc : jumpsOfCnt c ≤ 1) :
    (redT (L := L) y = redT x ∨ ∃ m, mate m (redT (L := L) x) = redT y) ∧
    (if redT (L := L) y = redT x then 0 else 1) = jumpsOfCnt c := by
  by_cases he : ∀ δ, c δ = 0
  · have heq : y = x := by
      apply sub_eq_zero.mp
      rw [hxy]
      funext i
      simp [incOfCnt, he]
    simp [heq, jumpsOfCnt, he]
  push Not at he
  obtain ⟨δ,hδ⟩ := he
  have hd : c δ = 1 := by
    have h := (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ δ)).trans hc
    omega
  have hc' : jumpsOfCnt c = 1 := by
    have h : c δ ≤ jumpsOfCnt c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ δ)
    omega
  have hk (i : GridDir d) : c i = if i = δ then 1 else 0 := by
    split
    · subst i; exact hd
    next hi =>
      have h := Finset.sum_le_univ_sum_of_nonneg (s := {i,δ}) (f := c) (fun _ => Nat.zero_le _)
      have h' : c i + c δ ≤ 1 := by simpa [hi] using h.trans hc
      omega
  have hstep : y = stepDir x δ := by
    funext i
    have h := congrFun hxy i
    obtain ⟨k,b⟩ := δ
    by_cases hi : i = k <;> cases b <;>
      simp [hk, incOfCnt, hi, stepDir, tipZ, prevZ] at h ⊢ <;> omega
  obtain ⟨m, hm⟩ := grid_direction_matching (L := L) x δ
  rw [← hstep] at hm
  refine ⟨Or.inr ⟨m,hm⟩, ?_⟩
  rw [if_neg (fun e => mate_ne hL m (redT x) (hm.trans e)), hc']

def gridWalk {Ξ : Type} (Nproc : GridDir d → ℝ → Ξ → ℕ) (x : Fin d → ℤ) (ξ : Ξ) (t : ℝ) :
    Fin d → ℤ := fun i => x i + (Nproc (i,true) t ξ : ℤ) - Nproc (i,false) t ξ

lemma rhoZ_le_of_grid_walk {Ξ : Type} {Nproc : GridDir d → ℝ → Ξ → ℕ} {ξ : Ξ}
    (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ)) (h0 : ∀ δ ξ, Nproc δ 0 ξ = 0)
    {t T : ℝ} (ht : t ≤ T) (x : Fin d → ℤ) :
    rhoZ (gridWalk Nproc x ξ t) x ≤ (totalJumps Nproc 0 T ξ : ℝ) := by
  have h (δ : GridDir d) : Nproc δ t ξ ≤ totalJumps Nproc 0 T ξ := by
    have hδ : Nproc δ T ξ - Nproc δ 0 ξ ≤ totalJumps Nproc 0 T ξ :=
      Finset.single_le_sum (f := fun δ => Nproc δ T ξ - Nproc δ 0 ξ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ δ)
    rw [h0, Nat.sub_zero] at hδ
    exact (hmon δ ξ ht).trans hδ
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (totalJumps Nproc 0 T ξ : ℝ))).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [gridWalk]
  push_cast
  have h1 := Nat.cast_le (α := ℝ) |>.mpr (h (i,true))
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (h (i,false))
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nproc (i,true) t ξ),
    Nat.cast_nonneg (α := ℝ) (Nproc (i,false) t ξ)]

lemma grid_sep_lt {x y : Fin d → ℤ} {m : ℕ} (hm : m < lInfDist x y) :
    (m : ℝ) < rhoZ x y := by
  by_contra! h
  have hxy : x ∈ cubeZ y m := mem_cubeZ_iff_rhoZ_le.mpr h
  apply hm.not_ge
  apply Finset.sup_le
  intro i _
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxy i)
  omega

lemma grid_walk_rounds {Ξ : Type} {Nproc : GridDir d → ℝ → Ξ → ℕ} {ξ : Ξ}
    (hL : Even L) (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ)) (x : Fin d → ℤ)
    {j : ℕ} {β : ℝ} (hb : 0 < β) (hN : 0 < N) (hc : GridSimple Nproc β N j ξ)
    (a : Fin j) (r : Fin N) :
    let u := fun k => redT (L := L) (gridWalk Nproc x ξ (gridTime β N a.val k))
    (u (r.val+1) = u r.val ∨ ∃ m, mate m (u r.val) = u (r.val+1)) ∧
    (if u (r.val+1) = u r.val then 0 else 1) = jumpsOfCnt (gridCounts Nproc β ξ (a,r)) := by
  exact grid_incr_match hL (rw_sub_eq_rwInc Nproc hmon x (gridTime_step hb hN a.val r.val).2.le ξ)
    (hc (a,r))

end
end TothOCW
