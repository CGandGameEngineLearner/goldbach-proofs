import Mathlib
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat

/-!
# Section 16.3 Multi-Path & Intermediate-Slice Clock Discretization Coupling

Couples the continuous-time interchange process `(Ω, μ, bells, π)` on `ℤ^d` to the discrete
layered torus network `netPerm` on `Tor d L`, proving upper-bound transfer theorems for:
- `exists_D4_coupling`: multi-path entropy tail `(D4)` on arbitrary `A ⊆ T ⊂ ℤ^d`.
- `exists_D5_seam_coupling`: extra pins `F` disjoint from `T` at seam `t = 0`.
- `exists_D5_inter_coupling`: extra pins `F` at any intermediate slice `t ∈ [h, β - h]`.
-/

namespace TothPRG

open scoped Classical

noncomputable section

/-! ## Section 1: Lattice edges, centered lifts, and torus compatibility -/

/-- Forward tip of a lattice edge `(x, i)` in `ℤ^d`. -/
def tipZ {d : ℕ} (e : (Fin d → ℤ) × Fin d) : Fin d → ℤ :=
  fun j => e.1 j + (if j = e.2 then 1 else 0)

/-- Incidence predicate on `ℤ^d`: vertex `x` is an endpoint of edge `e`. -/
def touchesZ {d : ℕ} (e : (Fin d → ℤ) × Fin d) (x : Fin d → ℤ) : Prop :=
  x = e.1 ∨ x = tipZ e

/-- Backward neighbor of `x` in direction `i` on `ℤ^d`. -/
def prevZ {d : ℕ} (x : Fin d → ℤ) (i : Fin d) : Fin d → ℤ :=
  fun j => x j - (if j = i then 1 else 0)

private lemma tipZ_prevZ {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    tipZ (prevZ x i, i) = x := by
  funext j; simp only [tipZ, prevZ]; split_ifs <;> ring

private lemma prevZ_tipZ {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    prevZ (tipZ (x, i)) i = x := by
  funext j; simp only [tipZ, prevZ]; split_ifs <;> ring

private lemma redT_tipZ {d L : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    redT (L := L) (tipZ (x, i)) = stepT (redT (L := L) x) i := by
  funext j; simp only [redT, tipZ, stepT, Function.update]; split_ifs with h <;> simp [h]

private lemma redT_prevZ {d L : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    redT (L := L) (prevZ x i) = prevT (redT (L := L) x) i := by
  funext j; simp only [redT, prevZ, prevT, Function.update]; split_ifs with h <;> simp [h]

lemma mem_cubeZ_zero_iff {d : ℕ} {r : ℕ} {x : Fin d → ℤ} :
    x ∈ cubeZ (0 : Fin d → ℤ) r ↔ ∀ j : Fin d, -(r : ℤ) ≤ x j ∧ x j ≤ (r : ℤ) := by
  simp [cubeZ, Fintype.mem_piFinset]

private lemma liftT_redT_of_mem_cubeZ {d L R : ℕ} [NeZero L] (hRL : 2 * R < L)
    {x : Fin d → ℤ} (hx : x ∈ cubeZ (0 : Fin d → ℤ) R) :
    liftT (L := L) 0 (redT (L := L) x) = x := by
  have hx' := mem_cubeZ_zero_iff.mp hx
  funext j
  have ⟨hlo, hhi⟩ := hx' j
  unfold liftT redT
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero, zero_add]
  by_cases h0 : 0 ≤ x j
  · have hnat : x j = ((x j).toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
    have hlt : (x j).toNat < L := by omega
    have hval : ((x j : ZMod L)).val = (x j).toNat := by
      conv_lhs => rw [hnat]
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
    rw [hval]
    have h2 : 2 * (x j).toNat ≤ L := by omega
    simp only [h2, ite_true]
    exact hnat.symm
  · push Not at h0
    set m : ℕ := (-x j).toNat
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ R := by omega
    have hxm : x j = -(m : ℤ) := by omega
    have hcast : (x j : ZMod L) = ((L - m : ℕ) : ZMod L) := by
      rw [hxm, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hval : ((x j : ZMod L)).val = L - m := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    have h2 : ¬ 2 * (L - m) ≤ L := by omega
    simp only [h2, ite_false]
    omega

lemma redT_inj_on_cubeZ {d L R : ℕ} [NeZero L] (hRL : 2 * R < L)
    {x y : Fin d → ℤ} (hx : x ∈ cubeZ (0 : Fin d → ℤ) R) (hy : y ∈ cubeZ (0 : Fin d → ℤ) R)
    (heq : redT (L := L) x = redT (L := L) y) : x = y := by
  rw [← liftT_redT_of_mem_cubeZ hRL hx, ← liftT_redT_of_mem_cubeZ hRL hy, heq]

/-- Round index `0 ≤ r < N` of layer `s : Fin (numLayers d N)`. -/
def roundOf {d N : ℕ} (s : Fin (numLayers d N)) : ℕ := s.val / (2 * d)

private lemma roundOf_lt {d N : ℕ} (_hd : 0 < d) (s : Fin (numLayers d N)) : roundOf s < N := by
  unfold roundOf
  have hs := s.isLt
  unfold numLayers at hs
  exact Nat.div_lt_of_lt_mul (by linarith)

/-- Canonical `ℤ^d`-edge associated to a torus edge switch `e : EdgeSw d L N hd`. -/
def edgeOfSw {d L N : ℕ} {hd : 0 < d} (e : EdgeSw d L N hd) : (Fin d → ℤ) × Fin d :=
  (liftT (L := L) 0 e.1.2, mdir (layerM hd e.1.1))

private lemma edgeOfSw_roundOf_ne {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {e₁ e₂ : EdgeSw d L N hd} (hne : e₁ ≠ e₂) (heq : edgeOfSw e₁ = edgeOfSw e₂) :
    roundOf e₁.1.1 ≠ roundOf e₂.1.1 := by
  intro hr
  apply hne
  have h1 : liftT (L := L) 0 e₁.1.2 = liftT (L := L) 0 e₂.1.2 := congrArg Prod.fst heq
  have hv : e₁.1.2 = e₂.1.2 := by
    rw [← redT_liftT (L := L) 0 e₁.1.2, ← redT_liftT (L := L) 0 e₂.1.2, h1]
  have hdir : mdir (layerM hd e₁.1.1) = mdir (layerM hd e₂.1.1) := congrArg Prod.snd heq
  have hanc1 : isAnchor (layerM hd e₁.1.1) e₁.1.2 = true := e₁.2
  have hanc2 : isAnchor (layerM hd e₂.1.1) e₂.1.2 = true := e₂.2
  rw [← hv] at hanc2
  have hpar : mpar (layerM hd e₁.1.1) = mpar (layerM hd e₂.1.1) := by
    unfold isAnchor at hanc1 hanc2
    rw [decide_eq_true_iff] at hanc1 hanc2
    rw [← hanc1, ← hanc2, hdir]
  have hmod : e₁.1.1.val % (2 * d) = e₂.1.1.val % (2 * d) := by
    have hdm : ∀ s : Fin (numLayers d N),
        s.val % (2 * d) = 2 * (mdir (layerM hd s)).val + mpar (layerM hd s) := by
      intro s
      simp only [layerM, mdir, mpar]
      exact (Nat.div_add_mod (s.val % (2 * d)) 2).symm
    rw [hdm e₁.1.1, hdm e₂.1.1, hdir, hpar]
  have hs : e₁.1.1 = e₂.1.1 := by
    apply Fin.ext
    have hdiv1 := (Nat.div_add_mod e₁.1.1.val (2 * d)).symm
    have hdiv2 := (Nat.div_add_mod e₂.1.1.val (2 * d)).symm
    have hmul_eq : (2 * d) * (e₁.1.1.val / (2 * d)) = (2 * d) * (e₂.1.1.val / (2 * d)) :=
      congrArg (2 * d * ·) hr
    omega
  apply Subtype.ext
  exact Prod.ext hs hv

private lemma edgeOfSw_edgeSwOf_of_mem_cubeZ {d L N R : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hRL : 2 * (R + 1) < L) {x : Fin d → ℤ} (hx : x ∈ cubeZ (0 : Fin d → ℤ) R)
    (s : Fin (numLayers d N)) :
    let m := layerM hd s
    let dir := mdir m
    let e := edgeSwOf hL hd s (redT (L := L) x)
    if isAnchor m (redT (L := L) x) then
      edgeOfSw e = (x, dir) ∧ mate m (redT (L := L) x) = redT (L := L) (tipZ (x, dir))
    else
      edgeOfSw e = (prevZ x dir, dir) ∧ mate m (redT (L := L) x) = redT (L := L) (prevZ x dir) := by
  intro m dir e
  have hx' := mem_cubeZ_zero_iff.mp hx
  have hprev_mem : prevZ x dir ∈ cubeZ (0 : Fin d → ℤ) (R + 1) := by
    rw [mem_cubeZ_zero_iff]; intro j; have ⟨h1, h2⟩ := hx' j
    unfold prevZ; split_ifs <;> omega
  have hx_mem1 : x ∈ cubeZ (0 : Fin d → ℤ) (R + 1) := by
    rw [mem_cubeZ_zero_iff]; intro j; have ⟨h1, h2⟩ := hx' j; omega
  by_cases ha : isAnchor m (redT (L := L) x) = true
  · simp only [ha, ite_true]
    have he1 : e.1 = (s, redT (L := L) x) := by unfold e edgeSwOf; simp [m, ha]
    constructor
    · unfold edgeOfSw; rw [he1]; dsimp only
      exact Prod.ext (liftT_redT_of_mem_cubeZ hRL hx_mem1) rfl
    · unfold mate; simp only [ha, ite_true]; exact (redT_tipZ x dir).symm
  · have haf : isAnchor m (redT (L := L) x) = false := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.false_eq_true, ite_false]
    have he1 : e.1 = (s, prevT (redT (L := L) x) dir) := by unfold e edgeSwOf; simp [m, dir, ha]
    constructor
    · unfold edgeOfSw; rw [he1]; dsimp only
      rw [← redT_prevZ]
      exact Prod.ext (liftT_redT_of_mem_cubeZ hRL hprev_mem) rfl
    · unfold mate; simp only [haf, Bool.false_eq_true, ite_false]; exact (redT_prevZ x dir).symm

/-- Enumeration of the `2 * d` edges incident to `x` in `ℤ^d`. -/
def incEdge {d : ℕ} (_hd : 0 < d) (x : Fin d → ℤ) (k : Fin (2 * d)) : (Fin d → ℤ) × Fin d :=
  let dir : Fin d := ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then (x, dir) else (prevZ x dir, dir)

private lemma incEdge_injective {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) :
    Function.Injective (incEdge hd x) := by
  intro a b hab
  have h2 : (incEdge hd x a).2 = (incEdge hd x b).2 := congrArg Prod.snd hab
  have hdiv : a.val / 2 = b.val / 2 := by
    unfold incEdge at h2; dsimp only at h2
    split_ifs at h2 <;> exact congrArg Fin.val h2
  have hmod : a.val % 2 = b.val % 2 := by
    by_contra hne
    have h1 : (incEdge hd x a).1 = (incEdge hd x b).1 := congrArg Prod.fst hab
    unfold incEdge at h1; dsimp only at h1
    split_ifs at h1 with ha hb
    · omega
    · have := congrFun h1 ⟨b.val / 2, by omega⟩; simp [prevZ] at this; omega
    · have := congrFun h1 ⟨a.val / 2, by omega⟩; simp [prevZ] at this
    · omega
  exact Fin.ext (by omega)

private lemma touchesZ_iff_incEdge {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) (e : (Fin d → ℤ) × Fin d) :
    touchesZ e x ↔ ∃ k : Fin (2 * d), incEdge hd x k = e := by
  constructor
  · rintro (rfl | htip)
    · refine ⟨⟨2 * e.2.val, by omega⟩, ?_⟩
      unfold incEdge; simp [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    · refine ⟨⟨2 * e.2.val + 1, by omega⟩, ?_⟩
      unfold incEdge
      have hdiv : (2 * e.2.val + 1) / 2 = e.2.val := by omega
      have hmod : (2 * e.2.val + 1) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ite_false]
      have hdir : (⟨(2 * e.2.val + 1) / 2, by omega⟩ : Fin d) = e.2 := Fin.ext hdiv
      rw [hdir, htip]
      exact Prod.ext (prevZ_tipZ e.1 e.2) rfl
  · rintro ⟨k, rfl⟩
    unfold incEdge touchesZ; dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (tipZ_prevZ x _).symm

/-! ## Section 2: Exact Poisson-to-Bernoulli Law & Loop Erasure -/

/-- Exact product Bernoulli law for `0 < count` indicators across disjoint space-time slices. -/
private lemma prob_count_bool_eq_prod {d : ℕ} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {α : Type*} [DecidableEq α] (I : Finset α)
    (edge : α → (Fin d → ℤ) × Fin d) (a b : α → ℝ) (h : ℝ)
    (hab : ∀ i ∈ I, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β ∧ b i - a i = h)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i)
    (f : α → Bool) :
    (μ {ω | ∀ i ∈ I, (0 < ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card) ↔ f i = true}).toReal =
      ∏ i ∈ I, (if f i then 1 - Real.exp (-h) else Real.exp (-h)) := by
  let count : ((Fin d → ℤ) × Fin d) → ℝ → ℝ → Ω → ℕ :=
    fun e s t ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
  suffices hmain : ∀ m : ℕ, ∀ (J : Finset α) (g : α → Bool),
      J ⊆ I → (J.filter (fun i => g i = true)).card = m →
      (μ {ω | ∀ i ∈ J, (0 < count (edge i) (a i) (b i) ω) ↔ g i = true}).toReal =
        ∏ i ∈ J, (if g i then 1 - Real.exp (-h) else Real.exp (-h)) by
    exact hmain (I.filter (fun i => f i = true)).card I f Finset.Subset.rfl rfl
  intro m; induction m with
  | zero =>
    intro J g hJI hm
    have hgf : ∀ i ∈ J, g i = false := by
      intro i hi; by_contra hne
      have hgt : g i = true := Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < (J.filter (fun j => g j = true)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hgt⟩⟩
      omega
    let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    have hset : {ω | ∀ i ∈ J, (0 < count (edge i) (a i) (b i) ω) ↔ g i = true} =
        {ω | ∀ j : Fin J.card, count (edge (eJ j).1) (a (eJ j).1) (b (eJ j).1) ω = 0} := by
      ext ω; simp only [Set.mem_ofPred_eq]; constructor
      · intro hall j; have := hall (eJ j).1 (eJ j).2; rw [hgf (eJ j).1 (eJ j).2] at this
        simp only [Bool.false_eq_true, iff_false, not_lt, Nat.le_zero] at this; exact this
      · intro hall i hi; rw [hgf i hi]
        have := hall (eJ.symm ⟨i, hi⟩); simp only [Equiv.apply_symm_apply] at this; simp [this]
    rw [hset]
    have hlaw := hcount_law J.card (fun j => edge (eJ j).1) (fun j => a (eJ j).1) (fun j => b (eJ j).1)
      (fun _ => 0)
      (fun j => let h1 := hab (eJ j).1 (hJI (eJ j).2); ⟨h1.1, h1.2.1, h1.2.2.1⟩)
      (fun j₁ j₂ hne heq => hdisj (eJ j₁).1 (hJI (eJ j₁).2) (eJ j₂).1 (hJI (eJ j₂).2)
        (fun h => hne (eJ.injective (Subtype.ext h))) heq)
    rw [hlaw]
    calc ∏ j : Fin J.card, Real.exp (-(b (eJ j).1 - a (eJ j).1)) * (b (eJ j).1 - a (eJ j).1) ^ 0 / (Nat.factorial 0 : ℝ)
        = ∏ j : Fin J.card, Real.exp (-h) := by
          apply Finset.prod_congr rfl; intro j _; rw [(hab (eJ j).1 (hJI (eJ j).2)).2.2.2]; simp
      _ = ∏ i ∈ J, Real.exp (-h) := by rw [← Finset.prod_coe_sort J, ← Equiv.prod_comp eJ]
      _ = ∏ i ∈ J, (if g i then 1 - Real.exp (-h) else Real.exp (-h)) := by
          apply Finset.prod_congr rfl; intro i hi; simp [hgf i hi]
  | succ m ih =>
    intro J g hJI hm
    obtain ⟨i₀, hi₀f⟩ := Finset.card_pos.mp (by omega : 0 < (J.filter (fun i => g i = true)).card)
    have hi₀J : i₀ ∈ J := (Finset.mem_filter.mp hi₀f).1
    have hgi₀ : g i₀ = true := (Finset.mem_filter.mp hi₀f).2
    let J' := J.erase i₀
    let g' := Function.update g i₀ false
    have hJ'_card : (J'.filter (fun i => g i = true)).card = m := by
      have heq : J'.filter (fun i => g i = true) = (J.filter (fun i => g i = true)).erase i₀ := by
        ext i; simp only [J', Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hi₀f, hm]; omega
    have hg'_card : (J.filter (fun i => g' i = true)).card = m := by
      have heq : J.filter (fun i => g' i = true) = (J.filter (fun i => g i = true)).erase i₀ := by
        ext i; simp only [g', Finset.mem_filter, Finset.mem_erase]
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi, Function.update_of_ne]
      rw [heq, Finset.card_erase_of_mem hi₀f, hm]; omega
    let S_all : Set Ω := {ω | ∀ i ∈ J', (0 < count (edge i) (a i) (b i) ω) ↔ g i = true}
    let S_pos : Set Ω := {ω | ∀ i ∈ J, (0 < count (edge i) (a i) (b i) ω) ↔ g i = true}
    let S_zero : Set Ω := {ω | ∀ i ∈ J, (0 < count (edge i) (a i) (b i) ω) ↔ g' i = true}
    have hmeas_c : ∀ (i : α) (bval : Bool),
        MeasurableSet {ω | (0 < count (edge i) (a i) (b i) ω) ↔ bval = true} := by
      intro i bval; cases bval
      · have heq : {ω | (0 < count (edge i) (a i) (b i) ω) ↔ false = true} =
            (count (edge i) (a i) (b i)) ⁻¹' {0} := by ext ω; simp
        rw [heq]; exact (hcount_m (edge i) (a i) (b i)) (MeasurableSet.singleton 0)
      · have heq : {ω | (0 < count (edge i) (a i) (b i) ω) ↔ true = true} =
            ((count (edge i) (a i) (b i)) ⁻¹' {0})ᶜ := by ext ω; simp [Nat.pos_iff_ne_zero]
        rw [heq]; exact ((hcount_m (edge i) (a i) (b i)) (MeasurableSet.singleton 0)).compl
    have hmeas_zero : MeasurableSet S_zero := by
      have heq : S_zero = ⋂ i ∈ J, {ω | (0 < count (edge i) (a i) (b i) ω) ↔ g' i = true} := by ext ω; simp [S_zero]
      rw [heq]; exact Finset.measurableSet_biInter J (fun i _ => hmeas_c i (g' i))
    have hunion : S_all = S_pos ∪ S_zero := by
      ext ω; simp only [S_all, S_pos, S_zero, Set.mem_union, Set.mem_ofPred_eq]; constructor
      · intro hall
        by_cases hc : 0 < count (edge i₀) (a i₀) (b i₀) ω
        · left; intro i hi
          by_cases he : i = i₀
          · subst he; simp [hc, hgi₀]
          · exact hall i (Finset.mem_erase.mpr ⟨he, hi⟩)
        · right; intro i hi
          by_cases he : i = i₀
          · subst he; simp [hc, g']
          · simp only [g', Function.update_of_ne he]; exact hall i (Finset.mem_erase.mpr ⟨he, hi⟩)
      · rintro (h | h) i hi
        · exact h i (Finset.mem_of_mem_erase hi)
        · have hne := (Finset.mem_erase.mp hi).1
          have := h i (Finset.mem_of_mem_erase hi)
          simp only [g', Function.update_of_ne hne] at this; exact this
    have hdisj_S : Disjoint S_pos S_zero := by
      rw [Set.disjoint_left]; intro ω h1 h2
      have a1 := h1 i₀ hi₀J; have a2 := h2 i₀ hi₀J
      simp [hgi₀, g'] at a1 a2; omega
    have hadd : (μ S_all).toReal = (μ S_pos).toReal + (μ S_zero).toReal := by
      rw [hunion, MeasureTheory.measure_union hdisj_S hmeas_zero,
        ENNReal.toReal_add (MeasureTheory.measure_ne_top μ S_pos) (MeasureTheory.measure_ne_top μ S_zero)]
    have hIH1 := ih J' g ((Finset.erase_subset i₀ J).trans hJI) hJ'_card
    have hIH2 := ih J g' hJI hg'_card
    have hprod_g' : ∏ i ∈ J, (if g' i then 1 - Real.exp (-h) else Real.exp (-h)) =
        Real.exp (-h) * ∏ i ∈ J', (if g i then 1 - Real.exp (-h) else Real.exp (-h)) := by
      rw [← Finset.mul_prod_erase J (fun i => if g' i then 1 - Real.exp (-h) else Real.exp (-h)) hi₀J]
      simp only [g', Function.update_self, Bool.false_eq_true, ite_false]
      congr 1; apply Finset.prod_congr rfl; intro i hi
      simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hprod_g : ∏ i ∈ J, (if g i then 1 - Real.exp (-h) else Real.exp (-h)) =
        (1 - Real.exp (-h)) * ∏ i ∈ J', (if g i then 1 - Real.exp (-h) else Real.exp (-h)) := by
      rw [← Finset.mul_prod_erase J (fun i => if g i then 1 - Real.exp (-h) else Real.exp (-h)) hi₀J]
      simp [hgi₀, J']
    change (μ S_pos).toReal = _
    rw [hprod_g]; linarith [hadd, hIH1, hIH2, hprod_g']

private def stepDir {d : ℕ} (x : Fin d → ℤ) (s : Fin d × Bool) : Fin d → ℤ :=
  if s.2 then tipZ (x, s.1) else prevZ x s.1

private def pathOfN {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) : ℕ → (Fin d → ℤ)
  | 0 => x₀
  | k + 1 => if h : k < R then stepDir (pathOfN x₀ dirs k) (dirs ⟨k, h⟩) else x₀

private def pathOf {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin (R + 1)) : Fin d → ℤ :=
  pathOfN x₀ dirs i.val

private def pathEdge {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin R) :
    (Fin d → ℤ) × Fin d :=
  if (dirs i).2 then (pathOf x₀ dirs i.castSucc, (dirs i).1)
  else (pathOf x₀ dirs i.succ, (dirs i).1)

private lemma pathOf_succ {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin R) :
    pathOf x₀ dirs i.succ = stepDir (pathOf x₀ dirs i.castSucc) (dirs i) := by
  simp [pathOf, pathOfN, i.isLt]

private lemma pathEdge_endpoints {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin R) :
    let e := pathEdge x₀ dirs i
    (pathOf x₀ dirs i.castSucc = e.1 ∧ pathOf x₀ dirs i.succ = tipZ e) ∨
    (pathOf x₀ dirs i.castSucc = tipZ e ∧ pathOf x₀ dirs i.succ = e.1) := by
  intro e; have hnext := pathOf_succ x₀ dirs i
  dsimp only [e]; unfold pathEdge
  cases hb : (dirs i).2
  · right; simp only [Bool.false_eq_true, ite_false, and_true]; rw [hnext]; unfold stepDir; simp [hb, tipZ_prevZ]
  · left; simp only [ite_true, true_and]; rw [hnext]; unfold stepDir; simp [hb]

private lemma pathEdge_injective_of_pathOf_injective {d R : ℕ} (x₀ : Fin d → ℤ)
    (dirs : Fin R → Fin d × Bool) (hinj : Function.Injective (pathOf x₀ dirs)) :
    Function.Injective (pathEdge x₀ dirs) := by
  intro i j hij
  have hi := pathEdge_endpoints x₀ dirs i; have hj := pathEdge_endpoints x₀ dirs j
  rw [hij] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := hinj (h1.trans h3.symm); exact Fin.ext (by have := congrArg Fin.val this; simpa using this)
  · have ha := congrArg Fin.val (hinj (h1.trans h4.symm))
    have hb := congrArg Fin.val (hinj (h2.trans h3.symm))
    simp at ha hb; omega
  · have ha := congrArg Fin.val (hinj (h1.trans h4.symm))
    have hb := congrArg Fin.val (hinj (h2.trans h3.symm))
    simp at ha hb; omega
  · have := hinj (h1.trans h3.symm); exact Fin.ext (by have := congrArg Fin.val this; simpa using this)

private def ActiveStep {d : ℕ} (active : ((Fin d → ℤ) × Fin d) → Prop) (x y : Fin d → ℤ) : Prop :=
  ∃ e, active e ∧ ((x = e.1 ∧ y = tipZ e) ∨ (x = tipZ e ∧ y = e.1))

private lemma active_chain_nodup {d : ℕ} {active : ((Fin d → ℤ) × Fin d) → Prop}
    {x y : Fin d → ℤ} (L : List (Fin d → ℤ))
    (hhead : L.head? = some x) (hlast : L.getLast? = some y)
    (hchain : L.IsChain (ActiveStep active)) :
    ∃ L' : List (Fin d → ℤ), L'.Nodup ∧ L'.head? = some x ∧ L'.getLast? = some y ∧
      L'.IsChain (ActiveStep active) := by
  suffices h : ∀ n : ℕ, ∀ L : List (Fin d → ℤ), L.length ≤ n →
      L.head? = some x → L.getLast? = some y → L.IsChain (ActiveStep active) →
      ∃ L' : List (Fin d → ℤ), L'.Nodup ∧ L'.head? = some x ∧ L'.getLast? = some y ∧
        L'.IsChain (ActiveStep active) from h L.length L le_rfl hhead hlast hchain
  intro n; induction n with
  | zero => intro L hlen hhead _ _; cases L with | nil => simp at hhead | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hhead hlast hchain
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, hhead, hlast, hchain⟩
    · have hrep : ∃ (p q r : List (Fin d → ℤ)) (v : Fin d → ℤ), L = p ++ v :: q ++ v :: r := by
        clear hlen hhead hlast hchain ih
        induction L with
        | nil => exact False.elim (hnd List.nodup_nil)
        | cons a tl ihtl =>
          rw [List.nodup_cons] at hnd; push Not at hnd
          by_cases ha : a ∈ tl
          · obtain ⟨q, r, rfl⟩ := List.append_of_mem ha; exact ⟨[], q, r, a, by simp⟩
          · obtain ⟨p, q, r, v, rfl⟩ := ihtl (hnd ha); exact ⟨a :: p, q, r, v, by simp⟩
      obtain ⟨p, q, r, v, rfl⟩ := hrep
      let L1 : List (Fin d → ℤ) := p ++ v :: r
      have hlen1 : L1.length ≤ n := by
        have hlenL : (p ++ v :: q ++ v :: r).length = p.length + q.length + r.length + 2 := by simp; omega
        have hlenL1 : L1.length = p.length + r.length + 1 := by simp [L1]; omega
        omega
      have hhead1 : L1.head? = some x := by cases p <;> simpa [L1] using hhead
      have hlast1 : L1.getLast? = some y := by
        have h1 : (p ++ v :: q ++ v :: r).getLast? = (v :: r).getLast? := by
          rw [show p ++ v :: q ++ v :: r = (p ++ v :: q) ++ (v :: r) by simp [List.append_assoc],
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v r)]
        have h2 : L1.getLast? = (v :: r).getLast? := List.getLast?_append_of_ne_nil p (List.cons_ne_nil v r)
        rw [h2, ← h1]; exact hlast
      have hchain1 : L1.IsChain (ActiveStep active) := by
        rw [List.isChain_iff_getElem] at hchain ⊢
        intro i hi
        have hL_eq : p ++ v :: q ++ v :: r = p ++ (v :: q) ++ (v :: r) := by simp [List.append_assoc]
        by_cases hip : i < p.length
        · have h1 : L1[i] = (p ++ v :: q ++ v :: r)[i]'(by simp [L1] at hi; simp; omega) := by
            simp [L1, List.getElem_append_left hip]
          have h2 : L1[i + 1] = (p ++ v :: q ++ v :: r)[i + 1]'(by simp [L1] at hi; simp; omega) := by
            by_cases hip1 : i + 1 < p.length
            · simp [L1, List.getElem_append_left hip1]
            · have heq : i + 1 = p.length := by omega
              simp only [L1, heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
          rw [h1, h2]; exact hchain i (by simp [L1] at hi; simp; omega)
        · have hshift : i + q.length + 1 + 1 < (p ++ v :: q ++ v :: r).length := by
            simp [L1] at hi; simp; omega
          have h1 : L1[i] = (p ++ v :: q ++ v :: r)[i + q.length + 1]'(by omega) := by
            have hA : L1[i] = (v :: r)[i - p.length]'(by simp [L1] at hi; simp; omega) :=
              List.getElem_append_right (by omega)
            have hB : (p ++ (v :: q) ++ (v :: r))[i + q.length + 1]'(by rw [← hL_eq]; omega) =
                (v :: r)[i - p.length]'(by simp [L1] at hi; simp; omega) := by
              rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
            rw [hA, ← hB]
          have h2 : L1[i + 1] = (p ++ v :: q ++ v :: r)[i + q.length + 1 + 1]'(by omega) := by
            have hA : L1[i + 1] = (v :: r)[i + 1 - p.length]'(by simp [L1] at hi; simp; omega) :=
              List.getElem_append_right (by omega)
            have hB : (p ++ (v :: q) ++ (v :: r))[i + q.length + 1 + 1]'(by rw [← hL_eq]; omega) =
                (v :: r)[i + 1 - p.length]'(by simp [L1] at hi; simp; omega) := by
              rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
            rw [hA, ← hB]
          rw [h1, h2]; exact hchain (i + q.length + 1) hshift
      exact ih L1 hlen1 hhead1 hlast1 hchain1

private lemma exists_simple_path_of_nodup_chain {d R : ℕ}
    {active : ((Fin d → ℤ) × Fin d) → Prop} {x₀ : Fin d → ℤ}
    (L : List (Fin d → ℤ)) (hnd : L.Nodup) (hhead : L.head? = some x₀)
    (hlen : R + 1 ≤ L.length) (hchain : L.IsChain (ActiveStep active)) :
    ∃ dirs : Fin R → Fin d × Bool,
      Function.Injective (pathOf x₀ dirs) ∧ ∀ i : Fin R, active (pathEdge x₀ dirs i) := by
  rw [List.isChain_iff_getElem] at hchain
  have hstep : ∀ i : Fin R, ∃ s : Fin d × Bool,
      L[i.val + 1]'(by omega) = stepDir (L[i.val]'(by omega)) s ∧
      active (if s.2 then (L[i.val]'(by omega), s.1) else (L[i.val + 1]'(by omega), s.1)) := by
    intro i; obtain ⟨e, he_act, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hchain i.val (by omega)
    · refine ⟨(e.2, true), by simp [stepDir, h1, h2], ?_⟩; simp only [ite_true]; rw [h1, Prod.mk.eta]; exact he_act
    · refine ⟨(e.2, false), ?_, ?_⟩
      · simp only [stepDir, Bool.false_eq_true, ite_false]; rw [h1, h2, prevZ_tipZ]
      · simp only [Bool.false_eq_true, ite_false]; rw [h2, Prod.mk.eta]; exact he_act
  let dirs : Fin R → Fin d × Bool := fun i => Classical.choose (hstep i)
  have hdirs_spec := fun i => Classical.choose_spec (hstep i)
  have hpath_eq : ∀ k (hk : k < R + 1), pathOf x₀ dirs ⟨k, hk⟩ = L[k]'(by omega) := by
    intro k; induction k with
    | zero => intro hk; cases L with | nil => simp at hhead | cons a tl => simp at hhead; subst hhead; simp [pathOf, pathOfN]
    | succ k ih =>
      intro hk
      have hs : pathOf x₀ dirs ⟨k + 1, hk⟩ = stepDir (pathOf x₀ dirs ⟨k, by omega⟩) (dirs ⟨k, by omega⟩) := by
        simp [pathOf, pathOfN, show k < R by omega]
      rw [hs, ih (by omega)]; exact (hdirs_spec ⟨k, by omega⟩).1.symm
  refine ⟨dirs, ?_, ?_⟩
  · intro a b hab; rw [hpath_eq a.val a.isLt, hpath_eq b.val b.isLt] at hab
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro i; unfold pathEdge
    have h1 : pathOf x₀ dirs i.castSucc = L[i.val]'(by omega) := hpath_eq i.val (by omega)
    have h2 : pathOf x₀ dirs i.succ = L[i.val + 1]'(by omega) := hpath_eq (i.val + 1) (by omega)
    rw [h1, h2]; exact (hdirs_spec i).2

private lemma active_chain_length_ge {d : ℕ} {active : ((Fin d → ℤ) × Fin d) → Prop}
    {x y : Fin d → ℤ} (L : List (Fin d → ℤ))
    (hhead : L.head? = some x) (hlast : L.getLast? = some y)
    (hchain : L.IsChain (ActiveStep active)) (j : Fin d) :
    |y j - x j| ≤ (L.length - 1 : ℕ) := by
  induction L generalizing x with
  | nil => simp at hhead
  | cons a tl ih =>
    simp at hhead; subst hhead; cases tl with
    | nil => simp at hlast; subst hlast; simp
    | cons b tl' =>
      rw [List.isChain_cons_cons] at hchain
      have hih := ih rfl (by simpa using hlast) hchain.2
      have hstep1 : |b j - a j| ≤ 1 := by
        obtain ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hchain.1
        · rw [h1, h2]; unfold tipZ; split_ifs <;> simp
        · rw [h1, h2]; unfold tipZ; split_ifs <;> simp
      have htri : |y j - a j| ≤ |y j - b j| + |b j - a j| := by
        have := abs_add_le (y j - b j) (b j - a j); simpa using this
      simp only [List.length_cons] at hih ⊢; omega

/-! ## Section 3: Displacement Bound, Bad-Slice Bound, and Round-by-Round Exact Agreement -/

private lemma step_reflTransGen_to_chain {d : ℕ}
    (bells : ((Fin d → ℤ) × Fin d) → Finset ℝ) {t0 t1 : ℝ}
    {p₁ p₂ : ℝ × (Fin d → ℤ)} (hp1t : t0 ≤ p₁.1) (hp2t : p₂.1 ≤ t1)
    (hrt : Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
      p.1 < r.1 ∧
      (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
      ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) p₁ p₂) :
    ∃ L : List (Fin d → ℤ), L.head? = some p₁.2 ∧ L.getLast? = some p₂.2 ∧
      L.IsChain (ActiveStep (fun e => 0 < ((bells e).filter (fun u => t0 < u ∧ u ≤ t1)).card)) := by
  let stepRel : (ℝ × (Fin d → ℤ)) → (ℝ × (Fin d → ℤ)) → Prop := fun p r =>
    p.1 < r.1 ∧
    (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
    ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
  have hmono : ∀ {u v : ℝ × (Fin d → ℤ)}, Relation.ReflTransGen stepRel u v → u.1 ≤ v.1 := by
    intro u v hr; induction hr with | refl => exact le_rfl | tail _ hs ihs => exact ihs.trans hs.1.le
  induction hrt with
  | refl => exact ⟨[p₁.2], rfl, rfl, List.isChain_singleton _⟩
  | @tail q r hrt_q hstep ih =>
    obtain ⟨L, hhead, hlast, hch⟩ := ih (by linarith [hstep.1, hp2t])
    have hq_ge : t0 ≤ q.1 := hp1t.trans (hmono hrt_q)
    have hact : ActiveStep (fun e => 0 < ((bells e).filter (fun u => t0 < u ∧ u ≤ t1)).card) q.2 r.2 := by
      obtain ⟨e, hbell, hend⟩ := hstep.2.2
      exact ⟨e, Finset.card_pos.mpr ⟨r.1, Finset.mem_filter.mpr ⟨hbell, lt_of_le_of_lt hq_ge hstep.1, hp2t⟩⟩, hend⟩
    refine ⟨L ++ [r.2], ?_, by simp, ?_⟩
    · cases L with | nil => simp at hhead | cons a tl => simpa using hhead
    · obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
      rw [List.isChain_iff_getElem] at hch ⊢; intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < (init ++ [q.2]).length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hch i hlt
      · have hi_eq : i = init.length := by simp at hlt; omega
        have h1 : ((init ++ [q.2]) ++ [r.2])[i]'(by simp; omega) = q.2 := by
          rw [List.getElem_append_left (by simp; omega)]; simp [hi_eq]
        have h2 : ((init ++ [q.2]) ++ [r.2])[i + 1]'(by simp; omega) = r.2 := by
          rw [List.getElem_append_right (by simp; omega)]; simp [hi_eq]
        rw [h1, h2]; exact hact

private lemma badSlice_prob_le {d : ℕ} (hd : 0 < d) {β : ℝ}
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (x : Fin d → ℤ) {a_r b_r : ℝ} (hab_r : 0 ≤ a_r ∧ a_r < b_r ∧ b_r ≤ β) :
    let count : ((Fin d → ℤ) × Fin d) → ℝ → ℝ → Ω → ℕ :=
      fun e s t ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
    let Bad := {ω : Ω | ¬ ((∑ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω) ≤ 1)}
    MeasurableSet Bad ∧ (μ Bad).toReal ≤ 4 * (d : ℝ) ^ 2 * (b_r - a_r) ^ 2 := by
  intro count Bad
  have hBad_m : MeasurableSet Bad := by
    have hm : Measurable (fun ω => ∑ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω) :=
      Finset.measurable_sum Finset.univ (fun k _ => hcount_m _ _ _)
    have heq : Bad = ((fun ω => ∑ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω) ⁻¹' ({0, 1} : Set ℕ))ᶜ := by
      ext ω; simp only [Bad, Set.mem_compl_iff, Set.mem_preimage, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]; constructor <;> intro h <;> omega
    rw [heq]; exact (hm (Set.Finite.measurableSet (by simp : ({0, 1} : Set ℕ).Finite))).compl
  refine ⟨hBad_m, ?_⟩
  set h : ℝ := b_r - a_r
  have hh_pos : 0 < h := sub_pos.mpr hab_r.2.1
  let S0 : Set Ω := {ω | ∀ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω = 0}
  let S1 : Fin (2 * d) → Set Ω := fun k₀ =>
    {ω | ∀ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω = if k = k₀ then 1 else 0}
  have hS1_m : ∀ k₀, MeasurableSet (S1 k₀) := fun k₀ => by
    have heq : S1 k₀ = ⋂ k : Fin (2 * d), (count (incEdge hd x k) a_r b_r) ⁻¹' {if k = k₀ then 1 else 0} := by
      ext ω; simp [S1]
    rw [heq]; exact MeasurableSet.iInter (fun k => (hcount_m _ _ _) (MeasurableSet.singleton _))
  have hcompl : Badᶜ = S0 ∪ ⋃ k₀ : Fin (2 * d), S1 k₀ := by
    ext ω; simp only [Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_union, Set.mem_iUnion, S0, S1]
    constructor
    · intro hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · left; intro k; exact (Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_univ k)
      · right
        have hex : ∃ k₀ : Fin (2 * d), count (incEdge hd x k₀) a_r b_r ω ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω = 0 := Finset.sum_eq_zero (fun k _ => hall k)
          omega
        obtain ⟨k₀, hk₀⟩ := hex; refine ⟨k₀, fun k => ?_⟩
        have hle_k₀ : count (incEdge hd x k₀) a_r b_r ω ≤ 1 :=
          (Finset.single_le_sum (f := fun j => count (incEdge hd x j) a_r b_r ω)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)).trans h1.le
        have hk₀1 : count (incEdge hd x k₀) a_r b_r ω = 1 := by omega
        by_cases hk : k = k₀
        · subst hk; simpa using hk₀1
        · simp only [hk, ite_false]
          have hsum_er : count (incEdge hd x k₀) a_r b_r ω +
              ∑ j ∈ Finset.univ.erase k₀, count (incEdge hd x j) a_r b_r ω = 1 := by
            rw [Finset.add_sum_erase Finset.univ (fun j => count (incEdge hd x j) a_r b_r ω) (Finset.mem_univ k₀)]
            exact h1
          have h0 : ∑ j ∈ Finset.univ.erase k₀, count (incEdge hd x j) a_r b_r ω = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    · rintro (h0 | ⟨k₀, h1⟩)
      · simp [h0]
      · simp [h1]
  have hdisj01 : Disjoint S0 (⋃ k₀ : Fin (2 * d), S1 k₀) := by
    rw [Set.disjoint_left]; intro ω h0 h1
    rw [Set.mem_iUnion] at h1; obtain ⟨k₀, hk₀⟩ := h1
    have hA := h0 k₀; have hB := hk₀ k₀; simp only [ite_true] at hB; omega
  have hdisj1 : Pairwise (Function.onFun Disjoint S1) := by
    intro a b hab; rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
    have hA := ha a; have hB := hb a; simp only [ite_true, hab, ite_false] at hA hB; omega
  have hmu_good : (μ Badᶜ).toReal = (μ S0).toReal + ∑ k₀ : Fin (2 * d), (μ (S1 k₀)).toReal := by
    rw [hcompl, MeasureTheory.measure_union hdisj01 (MeasurableSet.iUnion hS1_m),
      MeasureTheory.measure_iUnion hdisj1 hS1_m, tsum_fintype,
      ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _)
        (ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _)),
      ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
  have hP0 : (μ S0).toReal = Real.exp (-(2 * (d : ℝ) * h)) := by
    have hlaw := hcount_law (2 * d) (incEdge hd x) (fun _ => a_r) (fun _ => b_r) (fun _ => 0)
      (fun _ => hab_r) (fun i j hne heq => False.elim (hne (incEdge_injective hd x heq)))
    rw [hlaw]; simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; dsimp only [h]; push_cast; ring
  have hP1 : ∀ k₀ : Fin (2 * d), (μ (S1 k₀)).toReal = h * Real.exp (-(2 * (d : ℝ) * h)) := by
    intro k₀
    have hlaw := hcount_law (2 * d) (incEdge hd x) (fun _ => a_r) (fun _ => b_r)
      (fun k => if k = k₀ then 1 else 0)
      (fun _ => hab_r) (fun i j hne heq => False.elim (hne (incEdge_injective hd x heq)))
    rw [hlaw, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hterm : Real.exp (-(b_r - a_r)) * (b_r - a_r) ^ (if k₀ = k₀ then 1 else 0) /
        (Nat.factorial (if k₀ = k₀ then 1 else 0) : ℝ) = h * Real.exp (-h) := by simp [h]; ring
    have hrest : ∏ k ∈ Finset.univ.erase k₀,
        (Real.exp (-(b_r - a_r)) * (b_r - a_r) ^ (if k = k₀ then 1 else 0) /
          (Nat.factorial (if k = k₀ then 1 else 0) : ℝ)) =
        (Real.exp (-h)) ^ (2 * d - 1) := by
      calc _ = ∏ _k ∈ Finset.univ.erase k₀, Real.exp (-h) := by
            apply Finset.prod_congr rfl; intro k hk; simp [(Finset.mem_erase.mp hk).1, h]
        _ = _ := by simp [Finset.card_erase_of_mem]
    rw [hterm, hrest, mul_assoc, ← pow_succ', show 2 * d - 1 + 1 = 2 * d by omega, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hgood_val : (μ Badᶜ).toReal = (1 + 2 * (d : ℝ) * h) * Real.exp (-(2 * (d : ℝ) * h)) := by
    rw [hmu_good, hP0]; simp_rw [hP1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hsum1 : (μ Bad).toReal + (μ Badᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _),
      MeasureTheory.measure_add_measure_compl hBad_m, MeasureTheory.measure_univ]; simp
  have hexp_lb : 1 - 2 * (d : ℝ) * h ≤ Real.exp (-(2 * (d : ℝ) * h)) := by
    have := Real.add_one_le_exp (-(2 * (d : ℝ) * h)); linarith
  have hprod_lb : 1 - 4 * (d : ℝ) ^ 2 * h ^ 2 ≤ (μ Badᶜ).toReal := by
    rw [hgood_val]
    have h1 := mul_le_mul_of_nonneg_left hexp_lb (show 0 ≤ 1 + 2 * (d : ℝ) * h by positivity)
    nlinarith [h1]
  linarith [hsum1, hprod_lb]

private lemma det_displacement_bound {d T_sub R_sub R_box : ℕ}
    {β : ℝ} (hβ : 0 < β) (hTsub_pos : 0 < T_sub) (hRsub1 : 1 ≤ R_sub)
    (bells : ((Fin d → ℤ) × Fin d) → Finset ℝ)
    (hndisp : ∀ (t : Fin T_sub) (z₀ : Fin d → ℤ), z₀ ∈ cubeZ (0 : Fin d → ℤ) R_box →
      ∀ (dirs : Fin R_sub → Fin d × Bool), Function.Injective (pathOf z₀ dirs) →
        ¬ ∀ i : Fin R_sub, 0 < ((bells (pathEdge z₀ dirs i)).filter
          (fun u => (t.val : ℝ) * (β / (T_sub : ℝ)) < u ∧ u ≤ ((t.val + 1 : ℕ) : ℝ) * (β / (T_sub : ℝ)))).card)
    {R : ℕ} (hRle : R + T_sub * R_sub ≤ R_box)
    {x₀ y : Fin d → ℤ} (hx₀ : x₀ ∈ cubeZ (0 : Fin d → ℤ) R) {a : ℝ} (haβ : a ≤ β)
    (hrt : Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
      p.1 < r.1 ∧
      (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
      ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x₀) (a, y)) :
    y ∈ cubeZ (0 : Fin d → ℤ) (R + T_sub * R_sub) := by
  let h_sub : ℝ := β / (T_sub : ℝ)
  let stepRel : (ℝ × (Fin d → ℤ)) → (ℝ × (Fin d → ℤ)) → Prop := fun p r =>
    p.1 < r.1 ∧
    (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
    ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
  have hmono : ∀ {u v : ℝ × (Fin d → ℤ)}, Relation.ReflTransGen stepRel u v → u.1 ≤ v.1 := by
    intro u v hr; induction hr with | refl => exact le_rfl | tail _ hs ihs => exact ihs.trans hs.1.le
  have hsub_disp : ∀ (t : Fin T_sub) (z₀ : Fin d → ℤ), z₀ ∈ cubeZ (0 : Fin d → ℤ) R_box →
      ∀ (p₁ p₂ : ℝ × (Fin d → ℤ)), p₁.2 = z₀ → (t.val : ℝ) * h_sub ≤ p₁.1 → p₂.1 ≤ ((t.val + 1 : ℕ) : ℝ) * h_sub →
      Relation.ReflTransGen stepRel p₁ p₂ → ∀ j : Fin d, |p₂.2 j - z₀ j| < (R_sub : ℤ) := by
    intro t z₀ hz₀ p₁ p₂ hp1x hp1t hp2t hrt'
    obtain ⟨L, hhead, hlast, hch⟩ := step_reflTransGen_to_chain bells hp1t hp2t hrt'
    rw [hp1x] at hhead
    obtain ⟨L', hnd, hhead', hlast', hch'⟩ := active_chain_nodup L hhead hlast hch
    intro j; by_contra hge; push Not at hge
    have hlen_ge := active_chain_length_ge L' hhead' hlast' hch' j
    have hlen : R_sub + 1 ≤ L'.length := by omega
    obtain ⟨dirs, hinj, hact_all⟩ := exists_simple_path_of_nodup_chain L' hnd hhead' hlen hch'
    exact hndisp t z₀ hz₀ dirs hinj hact_all
  have hchain_sub : ∀ k : ℕ, k ≤ T_sub →
      ∀ (p : ℝ × (Fin d → ℤ)), p.1 ≤ (k : ℝ) * h_sub → Relation.ReflTransGen stepRel (0, x₀) p →
      p.2 ∈ cubeZ (0 : Fin d → ℤ) (R + k * R_sub) := by
    intro k; induction k with
    | zero =>
      intro _ p hp hr
      have hp0 : p = (0, x₀) := by
        rcases Relation.ReflTransGen.cases_head hr with h | ⟨q, hstep, hrest⟩
        · exact h.symm
        · have : (0 : ℝ) < p.1 := lt_of_lt_of_le hstep.1 (hmono hrest); simp at hp; linarith
      rw [hp0]; simpa using hx₀
    | succ k ih =>
      intro hk p hp hr
      have hsplit : ∃ q : ℝ × (Fin d → ℤ), q.1 ≤ (k : ℝ) * h_sub ∧
          Relation.ReflTransGen stepRel (0, x₀) q ∧
          (q = p ∨ ∃ q' : ℝ × (Fin d → ℤ), stepRel q q' ∧ (k : ℝ) * h_sub < q'.1 ∧ Relation.ReflTransGen stepRel q' p) := by
        clear hp; induction hr with
        | refl => exact ⟨(0, x₀), by positivity, Relation.ReflTransGen.refl, Or.inl rfl⟩
        | @tail u v huv hstep ihu =>
          by_cases hv : v.1 ≤ (k : ℝ) * h_sub
          · exact ⟨v, hv, huv.tail hstep, Or.inl rfl⟩
          · push Not at hv
            by_cases hu : u.1 ≤ (k : ℝ) * h_sub
            · exact ⟨u, hu, huv, Or.inr ⟨v, hstep, hv, Relation.ReflTransGen.refl⟩⟩
            · obtain ⟨q, hq1, hq2, hq3⟩ := ihu
              rcases hq3 with rfl | ⟨q', h1, h2, h3⟩
              · exact False.elim (hu hq1)
              · exact ⟨q, hq1, hq2, Or.inr ⟨q', h1, h2, h3.tail hstep⟩⟩
      obtain ⟨q, hq_t, hq_rt, hq_or⟩ := hsplit
      have hq_mem : q.2 ∈ cubeZ (0 : Fin d → ℤ) (R + k * R_sub) := ih (by omega) q hq_t hq_rt
      rcases hq_or with rfl | ⟨q', hqq', hq't, hq'p⟩
      · rw [mem_cubeZ_zero_iff] at hq_mem ⊢; intro j; have ⟨h1, h2⟩ := hq_mem j
        have : R + k * R_sub ≤ R + (k + 1) * R_sub := by nlinarith
        omega
      · have hstep_shift : stepRel ((k : ℝ) * h_sub, q.2) q' := by
          refine ⟨hq't, fun e he u hu h1 h2 => hqq'.2.1 e he u hu (lt_of_le_of_lt hq_t h1) h2, hqq'.2.2⟩
        have hq_box : q.2 ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          rw [mem_cubeZ_zero_iff] at hq_mem ⊢; intro j; have ⟨h1, h2⟩ := hq_mem j
          have : R + k * R_sub ≤ R_box := by nlinarith
          omega
        have hbd := hsub_disp ⟨k, by omega⟩ q.2 hq_box ((k : ℝ) * h_sub, q.2) p rfl le_rfl
          (by simpa [Nat.cast_add, Nat.cast_one] using hp) (Relation.ReflTransGen.head hstep_shift hq'p)
        rw [mem_cubeZ_zero_iff] at hq_mem ⊢; intro j
        have ⟨h1, h2⟩ := hq_mem j; have h3 := abs_lt.mp (hbd j)
        have hmul : (k + 1) * R_sub = k * R_sub + R_sub := by ring
        omega
  have hTβ : (T_sub : ℝ) * h_sub = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hTsub_pos.ne')
  exact hchain_sub T_sub le_rfl (a, y) (hTβ.symm ▸ haβ) hrt

private lemma segPerm_succ_apply {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (s m : ℕ) (h : s + (m + 1) ≤ numLayers d N) (x : Tor d L) :
    segPerm hL hd ω s (m + 1) h x =
      layerPerm hL hd ω ⟨s + m, by omega⟩ (segPerm hL hd ω s m (by omega) x) := rfl

/-- Deterministic exact round-by-round agreement for ALL `r ≤ N` (both full period `r = N` and
any intermediate round `r = r_t`). -/
private lemma det_round_agree {d L N R_box Δ : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (hRL_strict : 2 * (R_box + 2) < L) {β : ℝ} (hβ : 0 < β)
    (bells : ((Fin d → ℤ) × Fin d) → Finset ℝ)
    (hbells_ran : ∀ e, ∀ u ∈ bells e, 0 < u ∧ u ≤ β)
    (hdisp : ∀ (R : ℕ), R + Δ ≤ R_box → ∀ x₀ ∈ cubeZ (0 : Fin d → ℤ) R, ∀ (a : ℝ) (y : Fin d → ℤ),
      a ≤ β →
      Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
        p.1 < r.1 ∧
        (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
        ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x₀) (a, y) →
      y ∈ cubeZ (0 : Fin d → ℤ) (R + Δ))
    (h1bell : ∀ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∀ r : Fin N,
      (∑ k : Fin (2 * d), ((bells (incEdge hd x k)).filter
        (fun u => (r.val : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card) ≤ 1)
    {R : ℕ} (hRle : R + Δ ≤ R_box) {x₀ : Fin d → ℤ} (hx₀ : x₀ ∈ cubeZ (0 : Fin d → ℤ) R)
    (r : ℕ) (hr : r ≤ N) :
    let stepRel : (ℝ × (Fin d → ℤ)) → (ℝ × (Fin d → ℤ)) → Prop := fun p r =>
      p.1 < r.1 ∧
      (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
      ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
    let ωe : EdgeCfg d L N hd := fun e =>
      decide (0 < ((bells (edgeOfSw e)).filter
        (fun u => (roundOf e.1.1 : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card)
    ∃ (a : ℝ) (x : Fin d → ℤ),
      a ≤ (r : ℝ) * (β / (N : ℝ)) ∧
      Relation.ReflTransGen stepRel (0, x₀) (a, x) ∧
      (∀ e, touchesZ e x → ∀ u ∈ bells e, u ≤ (r : ℝ) * (β / (N : ℝ)) → u ≤ a) ∧
      x ∈ cubeZ (0 : Fin d → ℤ) (R + Δ) ∧
      redT (L := L) x = segPerm hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * r)
        (by unfold numLayers; nlinarith) (redT (L := L) x₀) := by
  intro stepRel ωe
  let count : ((Fin d → ℤ) × Fin d) → ℝ → ℝ → ℕ :=
    fun e s t => ((bells e).filter (fun u => s < u ∧ u ≤ t)).card
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  induction r with
  | zero =>
    refine ⟨0, x₀, by simp, Relation.ReflTransGen.refl, ?_, ?_, by simp [segPerm]⟩
    · intro e _ u hu hle; have := (hbells_ran e u hu).1; simp at hle; linarith
    · rw [mem_cubeZ_zero_iff] at hx₀ ⊢; intro j; have ⟨h1, h2⟩ := hx₀ j; omega
  | succ r ih =>
    obtain ⟨a_r, x_r, har_le, hrt_r, hq_r, hxr_mem, hxr_seg⟩ := ih (by omega)
    have hxr_box : x_r ∈ cubeZ (0 : Fin d → ℤ) R_box := by
      rw [mem_cubeZ_zero_iff] at hxr_mem ⊢; intro j; have ⟨h1, h2⟩ := hxr_mem j; omega
    have hxr_box1 : x_r ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1) := by
      rw [mem_cubeZ_zero_iff] at hxr_box ⊢; intro j; have ⟨h1, h2⟩ := hxr_box j; omega
    let rFin : Fin N := ⟨r, by omega⟩
    set t0 := (r : ℝ) * (β / (N : ℝ))
    set t1 := ((r + 1 : ℕ) : ℝ) * (β / (N : ℝ))
    have ht1_le_β : t1 ≤ β := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      calc t1 ≤ (N : ℝ) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hr1 (div_pos hβ hNpos).le
        _ = β := mul_div_cancel₀ β hNpos.ne'
    have hseg_split : segPerm hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * (r + 1))
          (by unfold numLayers; nlinarith) (redT (L := L) x₀) =
        segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * r) (2 * d)
          (by unfold numLayers; nlinarith) (redT (L := L) x_r) := by
      rw [hxr_seg]
      have hcomp := segPerm_append hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * r) (2 * d)
        (by unfold numLayers; nlinarith)
      have h2 : 2 * d * (r + 1) = 2 * d * r + 2 * d := by ring
      have hfun := congrArg (fun p : Equiv.Perm (Tor d L) => p (redT (L := L) x₀)) hcomp
      simp only [Equiv.Perm.mul_apply, zero_add] at hfun; simpa [h2] using hfun
    have hlay_act : ∀ (z : Fin d → ℤ) (hz : z ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1)) (k : Fin (2 * d)),
        let s : Fin (numLayers d N) := ⟨2 * d * r + k.val, by unfold numLayers; nlinarith [k.isLt]⟩
        let eSw := edgeSwOf hL hd s (redT (L := L) z)
        touchesZ (edgeOfSw eSw) z ∧ sliceA eSw = t0 ∧ sliceB eSw = t1 ∧
        (count (edgeOfSw eSw) t0 t1 = 0 →
          layerPerm hL hd (mkSwCfg ωe (fun _ => false)) s (redT (L := L) z) = redT (L := L) z) ∧
        (0 < count (edgeOfSw eSw) t0 t1 →
          layerPerm hL hd (mkSwCfg ωe (fun _ => false)) s (redT (L := L) z) =
            mate (layerM hd s) (redT (L := L) z)) := by
      intro z hz k s eSw
      have hround_eq : roundOf eSw.1.1 = r := by
        have hs_eq : eSw.1.1 = s := by unfold eSw edgeSwOf; split_ifs <;> rfl
        rw [hs_eq]; unfold roundOf; dsimp only [s]
        calc (2 * d * r + k.val) / (2 * d) = (k.val + 2 * d * r) / (2 * d) := by ring_nf
          _ = k.val / (2 * d) + r := Nat.add_mul_div_left k.val r (by omega)
          _ = r := by rw [Nat.div_eq_of_lt k.isLt, zero_add]
      have hA_eq : sliceA eSw = t0 := by simp [sliceA, hround_eq, t0]
      have hB_eq : sliceB eSw = t1 := by simp [sliceB, hround_eq, t1]
      have htouch : touchesZ (edgeOfSw eSw) z := by
        have h := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd hRL_strict hz s
        dsimp only at h; split_ifs at h
        · rw [h.1]; exact Or.inl rfl
        · rw [h.1]; exact Or.inr (tipZ_prevZ z _).symm
      refine ⟨htouch, hA_eq, hB_eq, ?_, ?_⟩
      · intro hc0; unfold layerPerm; dsimp only [Equiv.coe_fn_mk, mkSwCfg, Sum.elim_inl, ωe]
        change (if decide (0 < count (edgeOfSw eSw) (sliceA eSw) (sliceB eSw)) = true then _ else _) = _
        rw [hA_eq, hB_eq, hc0]; simp
      · intro hcpos; unfold layerPerm; dsimp only [Equiv.coe_fn_mk, mkSwCfg, Sum.elim_inl, ωe]
        change (if decide (0 < count (edgeOfSw eSw) (sliceA eSw) (sliceB eSw)) = true then _ else _) = _
        rw [hA_eq, hB_eq]; simp [hcpos]
    have hsum_le1 : ∑ k : Fin (2 * d), count (incEdge hd x_r k) t0 t1 ≤ 1 := h1bell x_r hxr_box1 rFin
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum_le1 with hsum0 | hsum1
    · have hall0 : ∀ e, touchesZ e x_r → count e t0 t1 = 0 := by
        intro e he; obtain ⟨k, rfl⟩ := (touchesZ_iff_incEdge hd x_r e).mp he
        exact (Finset.sum_eq_zero_iff.mp hsum0) k (Finset.mem_univ k)
      have hfix : ∀ m (hm : m ≤ 2 * d),
          segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * r) m
            (by unfold numLayers; nlinarith) (redT (L := L) x_r) = redT (L := L) x_r := by
        intro m; induction m with
        | zero => intro _; simp [segPerm]
        | succ m ihm =>
          intro hm; rw [segPerm_succ_apply, ihm (by omega)]
          have hl := hlay_act x_r hxr_box1 ⟨m, by omega⟩
          exact hl.2.2.2.1 (hall0 _ hl.1)
      refine ⟨a_r, x_r, by dsimp only [t0, t1] at har_le ⊢; push_cast; nlinarith [div_pos hβ (Nat.cast_pos.mpr hN)],
        hrt_r, ?_, hxr_mem, ?_⟩
      · intro e he u hu hu_le
        by_cases hgt : t0 < u
        · exfalso
          have hpos : 0 < count e t0 t1 := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hgt, hu_le⟩⟩
          have := hall0 e he; omega
        · exact hq_r e he u hu (le_of_not_gt hgt)
      · rw [hseg_split, hfix (2 * d) le_rfl]
    · have hex : ∃ k₀ : Fin (2 * d), count (incEdge hd x_r k₀) t0 t1 = 1 := by
        by_contra hall; push Not at hall
        have h0 : ∑ k : Fin (2 * d), count (incEdge hd x_r k) t0 t1 = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hle := (Finset.single_le_sum (f := fun j => count (incEdge hd x_r j) t0 t1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hsum1.le
          have := hall k; omega
        omega
      obtain ⟨k₀, hk₀1⟩ := hex
      set e_star := incEdge hd x_r k₀
      have he_other0 : ∀ e, touchesZ e x_r → e ≠ e_star → count e t0 t1 = 0 := by
        intro e he hne; obtain ⟨k, rfl⟩ := (touchesZ_iff_incEdge hd x_r e).mp he
        have hk_ne : k ≠ k₀ := fun h => hne (by rw [h])
        have hsum_er : count (incEdge hd x_r k₀) t0 t1 +
            ∑ j ∈ Finset.univ.erase k₀, count (incEdge hd x_r j) t0 t1 = 1 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => count (incEdge hd x_r j) t0 t1) (Finset.mem_univ k₀)]
          exact hsum1
        have h0 : ∑ j ∈ Finset.univ.erase k₀, count (incEdge hd x_r j) t0 t1 = 0 := by
          dsimp only [e_star] at hk₀1; omega
        exact (Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩)
      obtain ⟨u_star, hu_mem⟩ := Finset.card_pos.mp (show 0 < count e_star t0 t1 by omega)
      have hu_bell : u_star ∈ bells e_star := (Finset.mem_filter.mp hu_mem).1
      have hu_gt : t0 < u_star := (Finset.mem_filter.mp hu_mem).2.1
      have hu_le : u_star ≤ t1 := (Finset.mem_filter.mp hu_mem).2.2
      have hu_uniq : ∀ u ∈ bells e_star, t0 < u → u ≤ t1 → u = u_star := by
        intro u hu h1 h2
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show ((bells e_star).filter (fun v => t0 < v ∧ v ≤ t1)).card = 1 from hk₀1)
        have hmem1 : u ∈ ({w} : Finset ℝ) := hw ▸ Finset.mem_filter.mpr ⟨hu, h1, h2⟩
        have hmem2 : u_star ∈ ({w} : Finset ℝ) := hw ▸ hu_mem
        rw [Finset.mem_singleton] at hmem1 hmem2; exact hmem1.trans hmem2.symm
      have he_star_touch : touchesZ e_star x_r := (touchesZ_iff_incEdge hd x_r e_star).mpr ⟨k₀, rfl⟩
      let x_next : Fin d → ℤ := if x_r = e_star.1 then tipZ e_star else e_star.1
      have hend_star : (x_r = e_star.1 ∧ x_next = tipZ e_star) ∨ (x_r = tipZ e_star ∧ x_next = e_star.1) := by
        rcases he_star_touch with h1 | h2
        · left; exact ⟨h1, by simp [x_next, h1]⟩
        · right
          have hne : x_r ≠ e_star.1 := by rw [h2]; intro h; have := congrFun h e_star.2; simp [tipZ] at this
          exact ⟨h2, by simp [x_next, hne]⟩
      have hxnext_touch : touchesZ e_star x_next := by
        rcases hend_star with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr h2
        · exact Or.inl h2
      have hxnext_box1 : x_next ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1) := by
        rw [mem_cubeZ_zero_iff] at hxr_box ⊢; intro j; have ⟨h1, h2⟩ := hxr_box j
        rcases hend_star with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hb]; unfold tipZ; rw [← ha]; split_ifs <;> omega
        · rw [ha] at h1 h2; rw [hb]; unfold tipZ at h1 h2; split_ifs at h1 h2 <;> omega
      have hstep_next : stepRel (a_r, x_r) (u_star, x_next) := by
        refine ⟨lt_of_le_of_lt har_le hu_gt, ?_, ⟨e_star, hu_bell, hend_star⟩⟩
        intro e he u hu h1 h2
        by_cases hle0 : u ≤ t0
        · have := hq_r e he u hu hle0; linarith
        · push Not at hle0
          by_cases hee : e = e_star
          · subst hee; have := hu_uniq u hu hle0 (h2.le.trans hu_le); linarith
          · have hpos : 0 < count e t0 t1 := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hle0, h2.le.trans hu_le⟩⟩
            have := he_other0 e he hee; omega
      have hrt_next : Relation.ReflTransGen stepRel (0, x₀) (u_star, x_next) := hrt_r.tail hstep_next
      have hxnext_mem : x_next ∈ cubeZ (0 : Fin d → ℤ) (R + Δ) :=
        hdisp R hRle x₀ hx₀ u_star x_next (hu_le.trans ht1_le_β) hrt_next
      have hxnext_other0 : ∀ e, touchesZ e x_next → e ≠ e_star → count e t0 t1 = 0 := by
        have hsum_next : ∑ k : Fin (2 * d), count (incEdge hd x_next k) t0 t1 ≤ 1 := h1bell x_next hxnext_box1 rFin
        obtain ⟨k₁, hk₁⟩ := (touchesZ_iff_incEdge hd x_next e_star).mp hxnext_touch
        intro e he hne; obtain ⟨k, rfl⟩ := (touchesZ_iff_incEdge hd x_next e).mp he
        have hk_ne : k ≠ k₁ := fun h => hne (by rw [h, hk₁])
        have hsum_er : count (incEdge hd x_next k₁) t0 t1 +
            ∑ j ∈ Finset.univ.erase k₁, count (incEdge hd x_next j) t0 t1 ≤ 1 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => count (incEdge hd x_next j) t0 t1) (Finset.mem_univ k₁)]
          exact hsum_next
        rw [hk₁, hk₀1] at hsum_er
        have h0 : ∑ j ∈ Finset.univ.erase k₁, count (incEdge hd x_next j) t0 t1 = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩)
      have hq_next : ∀ e, touchesZ e x_next → ∀ u ∈ bells e, u ≤ t1 → u ≤ u_star := by
        intro e he u hu hule
        by_cases hgt0 : t0 < u
        · by_cases hee : e = e_star
          · subst hee; exact (hu_uniq u hu hgt0 hule).le
          · exfalso
            have hpos : 0 < count e t0 t1 := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hgt0, hule⟩⟩
            have := hxnext_other0 e he hee; omega
        · linarith
      let dir_s : Fin d := e_star.2
      let par_s : ℕ := ((redT (L := L) e_star.1) dir_s).val % 2
      let m_star : ℕ := 2 * dir_s.val + par_s
      have hm_star_lt : m_star < 2 * d := by
        have h1 := dir_s.isLt; have h2 : par_s < 2 := Nat.mod_lt _ (by norm_num); omega
      have hlayer_edge : ∀ k : Fin (2 * d),
          let s : Fin (numLayers d N) := ⟨2 * d * r + k.val, by unfold numLayers; nlinarith [k.isLt]⟩
          edgeOfSw (edgeSwOf hL hd s (redT (L := L) x_r)) = e_star ↔ k.val = m_star := by
        intro k s
        have hmod : s.val % (2 * d) = k.val := by
          dsimp only [s]
          calc (2 * d * r + k.val) % (2 * d) = (k.val + 2 * d * r) % (2 * d) := by ring_nf
            _ = k.val % (2 * d) := Nat.add_mul_mod_self_left k.val (2 * d) r
            _ = k.val := Nat.mod_eq_of_lt k.isLt
        have hmdir : mdir (layerM hd s) = ⟨k.val / 2, by omega⟩ := by
          apply Fin.ext; simp [layerM, mdir, hmod]
        have hmpar : mpar (layerM hd s) = k.val % 2 := by simp [layerM, mpar, hmod]
        have hedge := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd hRL_strict hxr_box1 s
        dsimp only at hedge
        rcases hend_star with ⟨hx1, _⟩ | ⟨hx2, _⟩
        · have hanc_iff : isAnchor (layerM hd s) (redT (L := L) x_r) = true ↔
              ((redT (L := L) e_star.1) (mdir (layerM hd s))).val % 2 = k.val % 2 := by
            simp [isAnchor, hx1, hmpar]
          constructor
          · intro heq
            by_cases ha : isAnchor (layerM hd s) (redT (L := L) x_r) = true
            · simp only [ha, ite_true] at hedge; rw [hedge.1] at heq
              have hdir_eq : mdir (layerM hd s) = dir_s := congrArg Prod.snd heq
              have hkdiv : k.val / 2 = dir_s.val := by rw [hmdir] at hdir_eq; exact congrArg Fin.val hdir_eq
              have hkmod : k.val % 2 = par_s := by have := hanc_iff.mp ha; rw [hdir_eq] at this; exact this.symm
              omega
            · simp only [ha] at hedge; rw [hedge.1] at heq
              have hfst := congrFun (congrArg Prod.fst heq) (mdir (layerM hd s))
              simp [prevZ, hx1] at hfst
          · intro hkm
            have hkdiv : k.val / 2 = dir_s.val := by omega
            have hkmod : k.val % 2 = par_s := by have : par_s < 2 := Nat.mod_lt _ (by norm_num); omega
            have hdir_eq : mdir (layerM hd s) = dir_s := Fin.ext (by rw [hmdir]; exact hkdiv)
            have ha : isAnchor (layerM hd s) (redT (L := L) x_r) = true := hanc_iff.mpr (by rw [hdir_eq, hkmod])
            simp only [ha, ite_true] at hedge; rw [hedge.1, hdir_eq, hx1]
        · have hpar_flip : ((redT (L := L) x_r) dir_s).val % 2 ≠ par_s := by
            rw [hx2, redT_tipZ]
            have h1 := zmod_add_one_val_mod_two hL ((redT (L := L) e_star.1) dir_s)
            have hstep : stepT (redT (L := L) e_star.1) dir_s dir_s = (redT (L := L) e_star.1) dir_s + 1 := by
              simp [stepT]
            rw [hstep, h1]; dsimp only [par_s]; omega
          constructor
          · intro heq
            by_cases ha : isAnchor (layerM hd s) (redT (L := L) x_r) = true
            · simp only [ha, ite_true] at hedge; rw [hedge.1] at heq
              have hfst := congrFun (congrArg Prod.fst heq) dir_s; rw [hx2] at hfst; simp [tipZ, dir_s] at hfst
            · simp only [ha] at hedge; rw [hedge.1] at heq
              have hdir_eq : mdir (layerM hd s) = dir_s := congrArg Prod.snd heq
              have hkdiv : k.val / 2 = dir_s.val := by rw [hmdir] at hdir_eq; exact congrArg Fin.val hdir_eq
              have hnot : ((redT (L := L) x_r) dir_s).val % 2 ≠ k.val % 2 := by
                intro he; apply ha; simp [isAnchor, hdir_eq, hmpar, he]
              have hkmod : k.val % 2 = par_s := by
                have hlt1 : ((redT (L := L) x_r) dir_s).val % 2 < 2 := Nat.mod_lt _ (by norm_num)
                have hlt2 : par_s < 2 := Nat.mod_lt _ (by norm_num)
                have hlt3 : k.val % 2 < 2 := Nat.mod_lt _ (by norm_num); omega
              omega
          · intro hkm
            have hkdiv : k.val / 2 = dir_s.val := by omega
            have hkmod : k.val % 2 = par_s := by have : par_s < 2 := Nat.mod_lt _ (by norm_num); omega
            have hdir_eq : mdir (layerM hd s) = dir_s := Fin.ext (by rw [hmdir]; exact hkdiv)
            have ha : ¬ isAnchor (layerM hd s) (redT (L := L) x_r) = true := by
              intro h; simp [isAnchor, hdir_eq, hmpar, hkmod] at h; exact hpar_flip h
            simp only [ha] at hedge; rw [hedge.1, hdir_eq, hx2, prevZ_tipZ]
      have htrace_r : ∀ m (hm : m ≤ 2 * d),
          segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * r) m
            (by unfold numLayers; nlinarith) (redT (L := L) x_r) =
          if m ≤ m_star then redT (L := L) x_r else redT (L := L) x_next := by
        intro m; induction m with
        | zero => intro _; simp [segPerm]
        | succ m ihm =>
          intro hm; rw [segPerm_succ_apply, ihm (by omega)]
          set s_m : Fin (numLayers d N) := ⟨2 * d * r + m, by unfold numLayers; nlinarith⟩
          by_cases hlt : m < m_star
          · simp only [show m ≤ m_star by omega, show m + 1 ≤ m_star by omega, ite_true]
            have hl := hlay_act x_r hxr_box1 ⟨m, by omega⟩
            have hne_e : edgeOfSw (edgeSwOf hL hd s_m (redT (L := L) x_r)) ≠ e_star := by
              intro h; have := (hlayer_edge ⟨m, by omega⟩).mp h; dsimp only at this; omega
            exact hl.2.2.2.1 (he_other0 _ hl.1 hne_e)
          · by_cases heq : m = m_star
            · simp only [show m ≤ m_star by omega, show ¬ m + 1 ≤ m_star by omega, ite_true, ite_false]
              have hl := hlay_act x_r hxr_box1 ⟨m, by omega⟩
              have he_eq : edgeOfSw (edgeSwOf hL hd s_m (redT (L := L) x_r)) = e_star :=
                (hlayer_edge ⟨m, by omega⟩).mpr heq
              rw [hl.2.2.2.2 (by rw [he_eq, hk₀1]; omega)]
              have hedge := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd hRL_strict hxr_box1 s_m
              dsimp only at hedge
              split_ifs at hedge with ha
              · rw [hedge.2]; rw [hedge.1] at he_eq
                rcases hend_star with ⟨hx1, hx2⟩ | ⟨hx1, _⟩
                · rw [hx2, ← he_eq]
                · exfalso; have := congrFun (congrArg Prod.fst he_eq) e_star.2; rw [hx1] at this; simp [tipZ] at this
              · rw [hedge.2]; rw [hedge.1] at he_eq
                rcases hend_star with ⟨hx1, _⟩ | ⟨hx1, hx2⟩
                · exfalso; have := congrFun (congrArg Prod.fst he_eq) (mdir (layerM hd s_m)); simp [prevZ, hx1] at this
                · rw [hx2]; congr 1; exact congrArg Prod.fst he_eq
            · simp only [show ¬ m ≤ m_star by omega, show ¬ m + 1 ≤ m_star by omega, ite_false]
              have hl := hlay_act x_next hxnext_box1 ⟨m, by omega⟩
              have hne_e : edgeOfSw (edgeSwOf hL hd s_m (redT (L := L) x_next)) ≠ e_star := by
                intro h
                have hmat_eq : edgeSwOf hL hd s_m (redT (L := L) x_next) = edgeSwOf hL hd s_m (redT (L := L) x_r) := by
                  have hred : redT (L := L) x_next = mate (layerM hd s_m) (redT (L := L) x_r) := by
                    have hedge2 := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd hRL_strict hxnext_box1 s_m
                    dsimp only at hedge2
                    split_ifs at hedge2 with ha2
                    · rw [hedge2.1] at h
                      rcases hend_star with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
                      · exfalso; have := congrFun (congrArg Prod.fst h) e_star.2; rw [hx2] at this; simp [tipZ] at this
                      · have := hedge2.2; rw [← h] at hx1; rw [← hx1] at this
                        have hinv := congrArg (mate (layerM hd s_m)) this; rw [mate_invol hL] at hinv; exact hinv
                    · rw [hedge2.1] at h
                      rcases hend_star with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
                      · have := hedge2.2; have hfst := congrArg Prod.fst h; dsimp only at hfst; rw [hfst, ← hx1] at this
                        have hinv := congrArg (mate (layerM hd s_m)) this; rw [mate_invol hL] at hinv; exact hinv
                      · exfalso; have := congrFun (congrArg Prod.fst h) (mdir (layerM hd s_m)); simp [prevZ, hx2] at this
                  rw [hred, edgeSwOf_mate]
                rw [hmat_eq] at h; have := (hlayer_edge ⟨m, by omega⟩).mp h; dsimp only at this; omega
              exact hl.2.2.2.1 (hxnext_other0 _ hl.1 hne_e)
      refine ⟨u_star, x_next, hu_le, hrt_next, hq_next, hxnext_mem, ?_⟩
      rw [hseg_split, htrace_r (2 * d) le_rfl]; simp [show ¬ 2 * d ≤ m_star by omega]

/-! ## Section 4: Soft-Pin Product Transfer & Deterministic Network Path Lemmas -/

/-- Product-measure transfer: if every edge config `ωe` in `E_disc` admits a set `S_vis` of
`≤ K₀` seam vertices whose silence forces `H_disc (mkSwCfg ωe ωs)`, then
`edgeProb(E_disc) ≤ cfgProb(H_disc) + K₀ * q`. -/
lemma edgeProb_le_cfgProb_add {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (K₀ : ℕ) (E_disc : EdgeCfg d L N hd → Prop) (H_disc : SwCfg d L N hd → Prop)
    (himp : ∀ ωe : EdgeCfg d L N hd, E_disc ωe →
      ∃ S_vis : Finset (Tor d L), S_vis.card ≤ K₀ ∧
        ∀ ωs : Tor d L → Bool, (∀ u ∈ S_vis, ωs u = false) → H_disc (mkSwCfg ωe ωs)) :
    (∑ ωe : EdgeCfg d L N hd, if E_disc ωe then edgeMass β ωe else 0) ≤
      cfgProb (L := L) (N := N) (hd := hd) β q H_disc + (K₀ : ℝ) * q := by
  let softMass : (Tor d L → Bool) → ℝ := fun ωs => ∏ u : Tor d L, if ωs u then q else 1 - q
  have hsoft_nn : ∀ ωs, 0 ≤ softMass ωs := fun ωs =>
    Finset.prod_nonneg (fun u _ => by cases ωs u <;> simp [hq0, sub_nonneg.mpr hq1])
  have hedge_nn : ∀ ωe : EdgeCfg d L N hd, 0 ≤ edgeMass β ωe := fun ωe =>
    Finset.prod_nonneg (fun e _ => by
      have h1 := (pEdge_pos hβ hN).le; have h2 := sub_nonneg.mpr (pEdge_lt_one (β := β) (N := N)).le
      cases ωe e
      · simp [h2]
      · simp [h1])
  have hcfg_split : ∀ (ωe : EdgeCfg d L N hd) (ωs : Tor d L → Bool), cfgMass β q (mkSwCfg ωe ωs) = edgeMass β ωe * softMass ωs := by
    intro ωe ωs; unfold cfgMass edgeMass softMass
    rw [Fintype.prod_sum_type]; rfl
  let eProd : SwCfg d L N hd ≃ EdgeCfg d L N hd × (Tor d L → Bool) :=
    { toFun := fun ω => (fun e => ω (Sum.inl e), fun u => ω (Sum.inr u))
      invFun := fun p => mkSwCfg p.1 p.2
      left_inv := fun ω => by funext i; cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hsoft_cyl : ∀ S_vis : Finset (Tor d L),
      ∑ ωs : Tor d L → Bool, (if ∀ u ∈ S_vis, ωs u = false then softMass ωs else 0) = (1 - q) ^ S_vis.card := by
    intro S_vis
    let S_c : Finset (Tor d L) := Finset.univ \ S_vis
    let eS : (Tor d L → Bool) ≃ ((u : S_vis) → Bool) × ((v : S_c) → Bool) :=
      { toFun := fun ωs => (fun u => ωs u.1, fun v => ωs v.1)
        invFun := fun p u => if h : u ∈ S_vis then p.1 ⟨u, h⟩ else p.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩⟩
        left_inv := fun ωs => by funext u; by_cases h : u ∈ S_vis <;> simp [h]
        right_inv := fun p => by
          ext u
          · simp [u.2]
          · simp [(Finset.mem_sdiff.mp u.2).2] }
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    have honly : ∀ (p₁ : (u : S_vis) → Bool) (p₂ : (v : S_c) → Bool),
        (if ∀ u ∈ S_vis, eS.symm (p₁, p₂) u = false then softMass (eS.symm (p₁, p₂)) else 0) =
        (if p₁ = fun _ => false then
          (1 - q) ^ S_vis.card * (∏ v : S_c, if p₂ v then q else 1 - q) else 0) := by
      intro p₁ p₂
      have hiff : (∀ u ∈ S_vis, eS.symm (p₁, p₂) u = false) ↔ p₁ = fun _ => false := by
        constructor
        · intro h; funext u; simpa [eS, u.2] using h u.1 u.2
        · intro h u hu; subst h; simp [eS, hu]
      rw [if_congr hiff rfl rfl]
      by_cases hp : p₁ = fun _ => false
      · subst hp; simp only [ite_true]
        unfold softMass
        have hu : S_vis ∪ S_c = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S_vis)
        rw [← hu, Finset.prod_union Finset.disjoint_sdiff]
        congr 1
        · rw [← Finset.prod_const]; apply Finset.prod_congr rfl; intro u hu'; simp [eS, hu']
        · rw [← Finset.prod_coe_sort S_c]; apply Finset.prod_congr rfl; intro v _
          simp [eS, (Finset.mem_sdiff.mp v.2).2]
      · simp [hp]
    simp_rw [honly]
    rw [Fintype.sum_eq_single (fun _ => false) (fun p₁ hp₁ => by simp [hp₁])]
    simp only [ite_true, ← Finset.mul_sum]
    have hsum1 : ∑ p₂ : (v : S_c) → Bool, ∏ v : S_c, (if p₂ v then q else 1 - q) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : S_c) (b : Bool) => if b then q else 1 - q)]
      apply Finset.prod_eq_one; intro _ _; rw [Fintype.sum_bool]; simp
    rw [hsum1, mul_one]
  have hbern : ∀ k : ℕ, 1 - (k : ℝ) * q ≤ (1 - q) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      push_cast; rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq1)
      have h2 : 0 ≤ (k : ℝ) * q * q := by positivity
      nlinarith only [h1, h2]
  have hcfg_ge : (1 - (K₀ : ℝ) * q) * (∑ ωe : EdgeCfg d L N hd, if E_disc ωe then edgeMass β ωe else 0) ≤
      cfgProb (L := L) (N := N) (hd := hd) β q H_disc := by
    unfold cfgProb
    rw [← Equiv.sum_comp eProd.symm, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro ωe _
    by_cases hE : E_disc ωe
    · simp only [hE, ite_true]
      obtain ⟨S_vis, hScard, hS_imp⟩ := himp ωe hE
      have h1 : (1 - (K₀ : ℝ) * q) * edgeMass β ωe ≤
          edgeMass β ωe * (∑ ωs : Tor d L → Bool, if ∀ u ∈ S_vis, ωs u = false then softMass ωs else 0) := by
        rw [hsoft_cyl, mul_comm]
        have hSc : (S_vis.card : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hScard
        exact mul_le_mul_of_nonneg_left (by linarith only [hbern S_vis.card, mul_le_mul_of_nonneg_right hSc hq0]) (hedge_nn ωe)
      refine h1.trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro ωs _
      rw [mul_ite, mul_zero]
      split_ifs with h1' h2'
      · rw [← hcfg_split]; exact le_rfl
      · exact absurd (hS_imp ωs h1') h2'
      · exact cfgMass_nonneg hβ hN hq0 hq1 _
      · exact le_rfl
    · simp only [hE, ite_false, mul_zero]
      exact Finset.sum_nonneg (fun ωs _ => by
        split_ifs
        · exact cfgMass_nonneg hβ hN hq0 hq1 _
        · exact le_rfl)
  have hedge_le1 : ∑ ωe : EdgeCfg d L N hd, (if E_disc ωe then edgeMass β ωe else 0) ≤ 1 := by
    have hsum1 : ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe = 1 := by
      unfold edgeMass
      rw [← Fintype.prod_sum (fun (_ : EdgeSw d L N hd) (b : Bool) => if b then pEdge β N else 1 - pEdge β N)]
      apply Finset.prod_eq_one; intro _ _; rw [Fintype.sum_bool]; simp
    rw [← hsum1]
    exact Finset.sum_le_sum (fun ωe _ => by
      split_ifs
      · exact le_rfl
      · exact hedge_nn ωe)
  have hKq_nn : 0 ≤ (K₀ : ℝ) * q := by positivity
  nlinarith only [hcfg_ge, hedge_le1, hKq_nn]

/-- Pin-Escape Lemma: if `P = softPins ∪ Y`, `v ∈ P`, and `netPerm^[M] v ∈ Y` (`M > 0`) without
hitting `softPins` at any step `1 ≤ k ≤ M`, then `nextPinV P ω v ∈ Y`. -/
lemma nextPinV_mem_of_avoid_softPins {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {Y : Finset (VNet d L N)} (ω : SwCfg d L N hd) {v : VNet d L N}
    (hv : v ∈ softPins d L N ∪ Y) {M : ℕ} (hM : 0 < M)
    (hreach : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[M]) v ∈ Y)
    (havoid : ∀ k : ℕ, 0 < k → k ≤ M →
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k]) v ∉ softPins d L N) :
    nextPinV hL hd hN (softPins d L N ∪ Y) ω v ∈ Y := by
  let P := softPins d L N ∪ Y
  have hspec := hitStep_spec hL hd hN P ω hv
  have hle : hitStep hL hd hN P ω v ≤ M := hspec.2.2.2 M hM (Finset.mem_union_right _ hreach)
  have hmem : nextPinV hL hd hN P ω v ∈ softPins d L N ∪ Y := hspec.2.2.1
  rcases Finset.mem_union.mp hmem with hsoft | hY
  · exact False.elim (havoid _ hspec.1 hle hsoft)
  · exact hY

/-- Stepping `k` full periods from `(s₀, x)` in `netPerm (mkSwCfg ωe ωs)` when `ωs = false` on
the `k` visited seam vertices `(edgeTorusPerm ωe)^[1..k] x`. -/
lemma netPerm_periods_of_soft_false {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ωe : EdgeCfg d L N hd) (ωs : Tor d L → Bool) (x : Tor d L) (k : ℕ)
    (hsoft : ∀ j : ℕ, 1 ≤ j → j ≤ k → ωs (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j]) x) = false) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    let S := numLayers d N
    let ω := mkSwCfg ωe ωs
    ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k * (S + 1)]) (Sum.inl (s₀, x)) =
      Sum.inl (s₀, ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) x) ∧
    (∀ m : ℕ, 0 < m → m ≤ k * (S + 1) →
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s₀, x)) ∉ softPins d L N) := by
  intro s₀ S ω
  have htor_eq : torusPerm hL hd ω = edgeTorusPerm hL hd ωe := by
    unfold edgeTorusPerm torusPerm
    have hseg : ∀ (a len : ℕ) (h : a + len ≤ numLayers d N),
        segPerm hL hd (mkSwCfg ωe ωs) a len h = segPerm hL hd (mkSwCfg ωe (fun _ => false)) a len h := by
      intro a len; induction len with
      | zero => intro _; rfl
      | succ len ih =>
        intro h; ext z; simp only [segPerm, Equiv.Perm.mul_apply, ih (by omega)]
        unfold layerPerm; rfl
    exact hseg 0 (numLayers d N) (by omega)
  have hiter : ∀ j : ℕ, j ≤ k →
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[j * (S + 1)]) (Sum.inl (s₀, x)) =
        Sum.inl (s₀, ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j]) x) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show (j + 1) * (S + 1) = (S + 1) + j * (S + 1) by ring, Function.iterate_add_apply,
        ih (by omega), show S + 1 = 1 + S by ring, Function.iterate_add_apply, Function.iterate_one,
        netPerm_period_from_zero, netPerm_from_seam_false, htor_eq,
        ← Function.iterate_succ_apply' (edgeTorusPerm hL hd ωe : Tor d L → Tor d L) j x]
      have hf : ω (Sum.inr (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j + 1]) x)) = false :=
        hsoft (j + 1) (by omega) hj
      simp only [hf, Bool.false_eq_true, ite_false]; rfl
  refine ⟨hiter k le_rfl, ?_⟩
  intro m hm0 hmle
  by_cases hmeq : m = k * (S + 1)
  · rw [hmeq, hiter k le_rfl]
    simp only [softPins, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro z h; exact Sum.inr_ne_inl h
  · have hmlt : m < k * (S + 1) := by omega
    let q' := m / (S + 1); let r' := m % (S + 1)
    have hm_eq : m = r' + q' * (S + 1) := by
      have := Nat.div_add_mod m (S + 1); dsimp only [q', r']; nlinarith only [this]
    have hr_lt : r' < S + 1 := Nat.mod_lt m (by omega)
    have hq_lt : q' < k := Nat.div_lt_of_lt_mul (by nlinarith only [hmlt])
    rw [hm_eq, Function.iterate_add_apply, hiter q' hq_lt.le]
    by_cases hrS : r' < S
    · rw [netPerm_iterate_inl hL hd hN ω 0 r' (by omega)]
      simp only [softPins, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro z h; exact Sum.inr_ne_inl h
    · have hr_eq : r' = S := by omega
      rw [hr_eq, netPerm_period_from_zero]
      simp only [softPins, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro z h; injection h with h'; exact Bool.noConfusion (Prod.mk.inj h').2

/-- Stepping from intermediate slice `(s_t, segPerm 0 (2*d*r_t) u)` to the seam and then `k`
more periods without hitting `softPins`. -/
lemma netPerm_from_inter_of_soft_false {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ωe : EdgeCfg d L N hd) (ωs : Tor d L → Bool) {r_t : ℕ} (hrt : r_t < N) (u : Tor d L) (k : ℕ)
    (hsoft : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ωs (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j]) u) = false) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    let s_t : Fin (numLayers d N) := ⟨2 * d * r_t, by unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrt (by positivity)⟩
    let S := numLayers d N
    let ω := mkSwCfg ωe ωs
    let z := segPerm hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * r_t) (by unfold numLayers; nlinarith) u
    let M := (S - 2 * d * r_t) + 1 + k * (S + 1)
    0 < M ∧
    ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[M]) (Sum.inl (s_t, z)) =
      Sum.inl (s₀, ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k + 1]) u) ∧
    (∀ m : ℕ, 0 < m → m ≤ M →
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s_t, z)) ∉ softPins d L N) := by
  intro s₀ s_t S ω z M
  have ha_lt : 2 * d * r_t < S := s_t.isLt
  have hseg_eq : ∀ (a len : ℕ) (h : a + len ≤ numLayers d N),
      segPerm hL hd ω a len h = segPerm hL hd (mkSwCfg ωe (fun _ => false)) a len h := by
    intro a len; induction len with
    | zero => intro _; rfl
    | succ len ih =>
      intro h; ext w; simp only [segPerm, Equiv.Perm.mul_apply, ih (by omega)]; unfold layerPerm; rfl
  have hto_seam : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[S - 2 * d * r_t]) (Sum.inl (s_t, z)) =
      Sum.inr (edgeTorusPerm hL hd ωe u, false) := by
    rw [netPerm_iterate_to_seam hL hd hN ω (2 * d * r_t) ha_lt z, hseg_eq]
    congr 1; ext1
    · dsimp only [z]
      have hcomp := segPerm_append hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * r_t) (S - 2 * d * r_t) (by omega)
      have hfun := congrArg (fun p : Equiv.Perm (Tor d L) => p u) hcomp
      simp only [Equiv.Perm.mul_apply, zero_add] at hfun
      rw [← hfun]; unfold edgeTorusPerm torusPerm
      have hlen : 2 * d * r_t + (S - 2 * d * r_t) = numLayers d N := by omega
      generalize_proofs hp1 hp2; revert hp1; rw [hlen]; intro hp1; rfl
    · rfl
  have hto_s0 : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[(S - 2 * d * r_t) + 1]) (Sum.inl (s_t, z)) =
      Sum.inl (s₀, edgeTorusPerm hL hd ωe u) := by
    rw [show (S - 2 * d * r_t) + 1 = 1 + (S - 2 * d * r_t) by ring, Function.iterate_add_apply,
      Function.iterate_one, hto_seam, netPerm_from_seam_false]
    have hf : ω (Sum.inr (edgeTorusPerm hL hd ωe u)) = false := by
      simpa [ω, mkSwCfg] using hsoft 1 le_rfl (by omega)
    simp [hf, s₀]
  have htail := netPerm_periods_of_soft_false hL hd hN ωe ωs (edgeTorusPerm hL hd ωe u) k
    (fun j hj1 hjk => by
      have h1 := hsoft (j + 1) (by omega) (by omega)
      rwa [Function.iterate_succ_apply] at h1)
  refine ⟨by dsimp only [M]; omega, ?_, ?_⟩
  · dsimp only [M]
    rw [show (S - 2 * d * r_t) + 1 + k * (S + 1) = k * (S + 1) + ((S - 2 * d * r_t) + 1) by ring,
      Function.iterate_add_apply, hto_s0, htail.1, Function.iterate_succ_apply]
  · intro m hm0 hmle
    by_cases h1 : m < S - 2 * d * r_t
    · rw [netPerm_iterate_inl hL hd hN ω (2 * d * r_t) m (by omega)]
      simp only [softPins, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro w h; exact Sum.inr_ne_inl h
    · by_cases h2 : m = S - 2 * d * r_t
      · rw [h2, hto_seam]
        simp only [softPins, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro w h; injection h with h'; exact Bool.noConfusion (Prod.mk.inj h').2
      · by_cases h3 : m = (S - 2 * d * r_t) + 1
        · rw [h3, hto_s0]
          simp only [softPins, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro w h; exact Sum.inr_ne_inl h
        · have hm' : 0 < m - ((S - 2 * d * r_t) + 1) := by omega
          have hmle' : m - ((S - 2 * d * r_t) + 1) ≤ k * (S + 1) := by dsimp only [M] at hmle; omega
          have hsplit : m = (m - ((S - 2 * d * r_t) + 1)) + ((S - 2 * d * r_t) + 1) := by omega
          rw [hsplit, Function.iterate_add_apply, hto_s0]
          exact htail.2 _ hm' hmle'

/-! ## Section 5: Master Coupling Engine (Modular Sub-Bounds + Assembly) -/

/-- Exact discrete Bernoulli product law & measurability of `disc`. -/
private lemma disc_law_and_meas {d L N : ℕ} [NeZero L] (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (ωe : EdgeCfg d L N hd) :
    let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
    let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
    let disc : Ω → EdgeCfg d L N hd := fun ω e =>
      decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
    (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧ MeasurableSet {ω | disc ω = ωe} := by
  intro sliceA sliceB disc
  let count : ((Fin d → ℤ) × Fin d) → ℝ → ℝ → Ω → ℕ :=
    fun e s t' ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t')).card
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < β / (N : ℝ) := div_pos hβ hNpos
  constructor
  · have hset : {ω | disc ω = ωe} =
        {ω | ∀ e ∈ (Finset.univ : Finset (EdgeSw d L N hd)),
          (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) ↔ ωe e = true} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_implies, disc, count]
      constructor
      · intro h e; rw [← h]; simp
      · intro h; funext e; have he := h e; cases hω : ωe e <;> simp_all
    rw [hset]
    have hlaw := prob_count_bool_eq_prod μ bells hcount_m hcount_law
      (Finset.univ : Finset (EdgeSw d L N hd)) edgeOfSw sliceA sliceB (β / (N : ℝ))
      (fun e _ => by
        have hr_lt := roundOf_lt hd e.1.1
        refine ⟨by dsimp only [sliceA]; positivity, by dsimp only [sliceA, sliceB]; push_cast; nlinarith, ?_,
          by dsimp only [sliceA, sliceB]; push_cast; ring⟩
        have hr1 : ((roundOf e.1.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr_lt
        calc ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
            ≤ (N : ℝ) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hr1 hstep_pos.le
          _ = β := mul_div_cancel₀ β hNpos.ne')
      (fun e₁ _ e₂ _ hne heq => by
        have hne_r := edgeOfSw_roundOf_ne hne heq
        dsimp only [sliceA, sliceB]
        rcases lt_or_gt_of_ne hne_r with hlt | hgt
        · left; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hstep_pos.le
        · right; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hstep_pos.le)
      ωe
    rw [hlaw]; unfold edgeMass pEdge
    apply Finset.prod_congr rfl; intro e _
    have hneg : -(β / (N : ℝ)) = -β / (N : ℝ) := by ring
    rw [hneg]; cases ωe e <;> simp
  · have hset : {ω | disc ω = ωe} =
        ⋂ e : EdgeSw d L N hd, {ω | decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) = ωe e} := by
      ext ω; simp [disc, count, funext_iff]
    rw [hset]; refine MeasurableSet.iInter (fun e => ?_)
    cases h : ωe e
    · have heq : {ω | decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) = false} =
          (count (edgeOfSw e) (sliceA e) (sliceB e)) ⁻¹' {0} := by ext ω; simp
      rw [heq]; exact (hcount_m _ _ _) (MeasurableSet.singleton 0)
    · have heq : {ω | decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) = true} =
          ((count (edgeOfSw e) (sliceA e) (sliceB e)) ⁻¹' {0})ᶜ := by ext ω; simp [Nat.pos_iff_ne_zero]
      rw [heq]; exact ((hcount_m _ _ _) (MeasurableSet.singleton 0)).compl

/-- Union bound on long active self-avoiding displacement paths (`BadDisp`). -/
private lemma badDisp_prob_le {d T_sub R_sub R_box : ℕ} (hd : 0 < d) (hTsub_pos : 0 < T_sub)
    {β : ℝ} (hβ : 0 < β) (hhsub_le : β / (T_sub : ℝ) ≤ 1 / (8 * (d : ℝ)))
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) :
    let h_sub : ℝ := β / (T_sub : ℝ)
    let BadPath : Fin T_sub → (Fin d → ℤ) → (Fin R_sub → Fin d × Bool) → Set Ω := fun t' x₀ dirs =>
      if Function.Injective (pathOf x₀ dirs) then
        {ω | ∀ i : Fin R_sub, 0 < ((bells (pathEdge x₀ dirs i) ω).filter
          (fun u => (t'.val : ℝ) * h_sub < u ∧ u ≤ ((t'.val + 1 : ℕ) : ℝ) * h_sub)).card}
      else ∅
    let BadDisp : Set Ω := ⋃ t' : Fin T_sub, ⋃ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
      ⋃ dirs : Fin R_sub → Fin d × Bool, BadPath t' x₀ dirs
    (μ BadDisp).toReal ≤ (T_sub : ℝ) * ((2 * R_box + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub := by
  intro h_sub BadPath BadDisp
  have hhsub_pos : 0 < h_sub := div_pos hβ (Nat.cast_pos.mpr hTsub_pos)
  have hBadPath_le : ∀ (t' : Fin T_sub) (x₀ : Fin d → ℤ) (dirs : Fin R_sub → Fin d × Bool),
      (μ (BadPath t' x₀ dirs)).toReal ≤ (1 / (8 * (d : ℝ))) ^ R_sub := by
    intro t' x₀ dirs; dsimp only [BadPath]; split_ifs with hinj
    · have hset : {ω | ∀ i : Fin R_sub, 0 < ((bells (pathEdge x₀ dirs i) ω).filter
            (fun u => (t'.val : ℝ) * h_sub < u ∧ u ≤ ((t'.val + 1 : ℕ) : ℝ) * h_sub)).card} =
          {ω | ∀ i ∈ (Finset.univ : Finset (Fin R_sub)),
            (0 < ((bells (pathEdge x₀ dirs i) ω).filter
              (fun u => (t'.val : ℝ) * h_sub < u ∧ u ≤ ((t'.val + 1 : ℕ) : ℝ) * h_sub)).card) ↔
            (fun _ => true) i = true} := by ext ω; simp
      rw [hset]
      have hlaw := prob_count_bool_eq_prod μ bells hcount_m hcount_law
        (Finset.univ : Finset (Fin R_sub)) (pathEdge x₀ dirs)
        (fun _ => (t'.val : ℝ) * h_sub) (fun _ => ((t'.val + 1 : ℕ) : ℝ) * h_sub) h_sub
        (fun _ _ => by
          refine ⟨by positivity, by push_cast; nlinarith, ?_, by push_cast; ring⟩
          have ht1 : ((t'.val + 1 : ℕ) : ℝ) ≤ (T_sub : ℝ) := by exact_mod_cast t'.isLt
          calc ((t'.val + 1 : ℕ) : ℝ) * h_sub ≤ (T_sub : ℝ) * h_sub := mul_le_mul_of_nonneg_right ht1 hhsub_pos.le
            _ = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hTsub_pos.ne'))
        (fun i _ j _ hne heq => False.elim (hne (pathEdge_injective_of_pathOf_injective x₀ dirs hinj heq)))
        (fun _ => true)
      rw [hlaw]; simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 : 1 - Real.exp (-h_sub) ≤ h_sub := by have := Real.add_one_le_exp (-h_sub); linarith
      have h0 : 0 ≤ 1 - Real.exp (-h_sub) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      exact pow_le_pow_left₀ h0 (h1.trans hhsub_le) R_sub
    · simp
  have hmu_le : μ BadDisp ≤ ∑ t' : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
      ∑ dirs : Fin R_sub → Fin d × Bool, μ (BadPath t' x₀ dirs) := by
    refine (MeasureTheory.measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum (fun t' _ => ?_))
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun x₀ _ => ?_))
    exact MeasureTheory.measure_iUnion_fintype_le μ _
  have htoReal : (μ BadDisp).toReal ≤ ∑ t' : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
      ∑ dirs : Fin R_sub → Fin d × Bool, (μ (BadPath t' x₀ dirs)).toReal := by
    have hfin : (∑ t' : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
        ∑ dirs : Fin R_sub → Fin d × Bool, μ (BadPath t' x₀ dirs)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ =>
        ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _)))
    have h1 := ENNReal.toReal_mono hfin hmu_le
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ =>
      ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _)))] at h1
    refine h1.trans (Finset.sum_le_sum (fun t' _ => ?_))
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _))]
    refine Finset.sum_le_sum (fun x₀ _ => ?_)
    rw [ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
  refine htoReal.trans ?_
  calc ∑ t' : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
          ∑ dirs : Fin R_sub → Fin d × Bool, (μ (BadPath t' x₀ dirs)).toReal
      ≤ ∑ _t' : Fin T_sub, ∑ _x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
          ∑ _dirs : Fin R_sub → Fin d × Bool, (1 / (8 * (d : ℝ))) ^ R_sub :=
        Finset.sum_le_sum (fun t' _ => Finset.sum_le_sum (fun x₀ _ =>
          Finset.sum_le_sum (fun dirs _ => hBadPath_le t' x₀ dirs)))
    _ = (T_sub : ℝ) * ((2 * R_box + 1 : ℕ) : ℝ) ^ d *
          (((2 * d : ℕ) : ℝ) ^ R_sub * (1 / (8 * (d : ℝ))) ^ R_sub) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, card_cubeZ, nsmul_eq_mul]; push_cast; ring
    _ = (T_sub : ℝ) * ((2 * R_box + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub := by
        congr 1; rw [← mul_pow]; congr 1
        have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        push_cast; field_simp; ring

/-- Union bound on ≥ 2 bells touching a vertex in a single round (`Bad1Bell`). -/
private lemma bad1Bell_prob_le {d N R_box : ℕ} (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) :
    let BadSlice : (Fin d → ℤ) → Fin N → Set Ω := fun x r =>
      {ω | ¬ ((∑ k : Fin (2 * d), ((bells (incEdge hd x k) ω).filter
        (fun u => (r.val : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card) ≤ 1)}
    let Bad1Bell : Set Ω := ⋃ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ⋃ r : Fin N, BadSlice x r
    (μ Bad1Bell).toReal ≤ ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
  intro BadSlice Bad1Bell
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < β / (N : ℝ) := div_pos hβ hNpos
  have hSlice_all : ∀ x r, (μ (BadSlice x r)).toReal ≤ 4 * (d : ℝ) ^ 2 * (β / (N : ℝ)) ^ 2 := by
    intro x r
    have hab_r : 0 ≤ (r.val : ℝ) * (β / (N : ℝ)) ∧
        (r.val : ℝ) * (β / (N : ℝ)) < ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ∧
        ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ β := by
      refine ⟨by positivity, by push_cast; nlinarith, ?_⟩
      have hr1 : ((r.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast r.isLt
      calc ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (N : ℝ) * (β / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hr1 hstep_pos.le
        _ = β := mul_div_cancel₀ β hNpos.ne'
    have hba : ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) - (r.val : ℝ) * (β / (N : ℝ)) = β / (N : ℝ) := by
      push_cast; ring
    have h := (badSlice_prob_le hd Ω μ bells hcount_m hcount_law x hab_r).2
    rw [hba] at h; exact h
  have hmu_le : μ Bad1Bell ≤ ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ r : Fin N, μ (BadSlice x r) := by
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    exact MeasureTheory.measure_iUnion_fintype_le μ _
  have htoReal : (μ Bad1Bell).toReal ≤
      ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ r : Fin N, (μ (BadSlice x r)).toReal := by
    have hfin : (∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ r : Fin N, μ (BadSlice x r)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _))
    have h1 := ENNReal.toReal_mono hfin hmu_le
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _))] at h1
    refine h1.trans (Finset.sum_le_sum (fun x _ => ?_))
    rw [ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
  refine htoReal.trans ?_
  calc ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ r : Fin N, (μ (BadSlice x r)).toReal
      ≤ ∑ _x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ _r : Fin N, (4 * (d : ℝ) ^ 2 * (β / (N : ℝ)) ^ 2) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun r _ => hSlice_all x r))
    _ = ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_cubeZ, nsmul_eq_mul]
        have h23 : 2 * (R_box + 1) + 1 = 2 * R_box + 3 := by omega
        rw [h23]; have hNne := hNpos.ne'; push_cast; field_simp

/-- Union bound on any bell firing in the single intermediate round `r_t` (`BadRt`). -/
private lemma badRt_prob_le {d N R_box r_t : ℕ} (hd : 0 < d) (hN : 0 < N) (hrt_lt : r_t < N)
    {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) :
    let BadRtEdge : (Fin d → ℤ) → Fin (2 * d) → Set Ω := fun x k =>
      {ω | 0 < ((bells (incEdge hd x k) ω).filter
        (fun u => (r_t : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card}
    let BadRt : Set Ω := ⋃ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ⋃ k : Fin (2 * d), BadRtEdge x k
    (μ BadRt).toReal ≤ ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * β / (N : ℝ) := by
  intro BadRtEdge BadRt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < β / (N : ℝ) := div_pos hβ hNpos
  have hEdge_le : ∀ x k, (μ (BadRtEdge x k)).toReal ≤ β / (N : ℝ) := by
    intro x k
    have hset : BadRtEdge x k =
        {ω | ∀ _i ∈ (Finset.univ : Finset (Fin 1)),
          (0 < ((bells (incEdge hd x k) ω).filter
            (fun u => (r_t : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card) ↔
          (fun _ => true) _i = true} := by ext ω; simp [BadRtEdge]
    rw [hset]
    have hlaw := prob_count_bool_eq_prod μ bells hcount_m hcount_law
      (Finset.univ : Finset (Fin 1)) (fun _ => incEdge hd x k)
      (fun _ => (r_t : ℝ) * (β / (N : ℝ))) (fun _ => ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ))) (β / (N : ℝ))
      (fun _ _ => by
        refine ⟨by positivity, by push_cast; nlinarith, ?_, by push_cast; ring⟩
        have hr1 : ((r_t + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrt_lt
        calc ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (N : ℝ) * (β / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hr1 hstep_pos.le
          _ = β := mul_div_cancel₀ β hNpos.ne')
      (fun i _ j _ hne _ => False.elim (hne (Subsingleton.elim i j)))
      (fun _ => true)
    rw [hlaw]; simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    have := Real.add_one_le_exp (-(β / (N : ℝ))); linarith
  have hmu_le : μ BadRt ≤ ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ k : Fin (2 * d), μ (BadRtEdge x k) := by
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    exact MeasureTheory.measure_iUnion_fintype_le μ _
  have htoReal : (μ BadRt).toReal ≤
      ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ k : Fin (2 * d), (μ (BadRtEdge x k)).toReal := by
    have hfin : (∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ k : Fin (2 * d), μ (BadRtEdge x k)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _))
    have h1 := ENNReal.toReal_mono hfin hmu_le
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _))] at h1
    refine h1.trans (Finset.sum_le_sum (fun x _ => ?_))
    rw [ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
  refine htoReal.trans ?_
  calc ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ k : Fin (2 * d), (μ (BadRtEdge x k)).toReal
      ≤ ∑ _x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ _k : Fin (2 * d), (β / (N : ℝ)) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun k _ => hEdge_le x k))
    _ = ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * β / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_cubeZ, nsmul_eq_mul]
        have h23 : 2 * (R_box + 1) + 1 = 2 * R_box + 3 := by omega
        rw [h23]; push_cast; ring

/-- Master multi-path coupling engine for fixed truncation `K₀`, initial radius `R_init`,
time `t ∈ [0, β]`, error budget `ε > 0`, and `q_max ∈ (0, 1)`. -/
theorem exists_multi_coupling_base {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (K₀ R_init : ℕ) {t ε q_max : ℝ} (ht0 : 0 ≤ t) (htβ : t ≤ β)
    (hε : 0 < ε) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    ∃ (q L_coup : ℝ) (R_box : ℕ), 0 < q ∧ q ≤ q_max ∧ (K₀ : ℝ) * q ≤ ε / 4 ∧
      R_init ≤ R_box ∧ max 100 ((2 * (R_box + 3) : ℕ) : ℝ) ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            let r_t : ℕ := min (N - 1) (Nat.floor (t * (N : ℝ) / β))
            let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
            let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
            let disc : Ω → EdgeCfg d L N hd := fun ω e =>
              decide (0 < ((bells (edgeOfSw e) ω).filter (fun u => sliceA e < u ∧ u ≤ sliceB e)).card)
            (∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧
              MeasurableSet {ω | disc ω = ωe}) ∧
            ∃ BadAll : Set Ω, (μ BadAll).toReal ≤ ε / 2 ∧
              ∀ ω, ω ∉ BadAll →
                (∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init, ∀ k ≤ K₀,
                  orbit ω k x ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
                  redT (L := L) (orbit ω k x) =
                    ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) x)) ∧
                (t = 0 → ∀ x, π 0 ω x = x) ∧
                (t < β → (r_t : ℝ) * (β / (N : ℝ)) ≤ t → t ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)) →
                  ∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init, ∀ k < K₀,
                    π t ω (orbit ω k x) ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
                    redT (L := L) (π t ω (orbit ω k x)) =
                      segPerm hL hd (mkSwCfg (disc ω) (fun _ => false)) 0 (2 * d * r_t)
                        (by unfold numLayers; have : r_t < N := lt_of_le_of_lt (min_le_left _ _) (by omega); nlinarith)
                        (redT (L := L) (orbit ω k x))) := by
  intro orbit
  let X := Fin d → ℤ
  let E := X × Fin d
  let count : E → ℝ → ℝ → Ω → ℕ := fun e s t' ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t')).card
  let step : Ω → (ℝ × X) → (ℝ × X) → Prop := fun ω p r =>
    p.1 < r.1 ∧
    (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
  let q : ℝ := min q_max (ε / (4 * ((K₀ : ℝ) + 1)))
  have hq0 : 0 < q := lt_min hq_max0 (by positivity)
  have hq_le_max : q ≤ q_max := min_le_left _ _
  have hK0q : (K₀ : ℝ) * q ≤ ε / 4 := by
    have hq2 : q ≤ ε / (4 * ((K₀ : ℝ) + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show (0 : ℝ) < 4 * ((K₀ : ℝ) + 1) by positivity)).mp hq2
    nlinarith [hq0]
  obtain ⟨T_sub, hTsub_pos, hTge⟩ : ∃ T_sub : ℕ, 0 < T_sub ∧ 8 * (d : ℝ) * β ≤ (T_sub : ℝ) :=
    ⟨max 1 (Nat.ceil (8 * (d : ℝ) * β)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (8 * (d : ℝ) * β)))⟩
  let h_sub : ℝ := β / (T_sub : ℝ)
  have hhsub_pos : 0 < h_sub := div_pos hβ (Nat.cast_pos.mpr hTsub_pos)
  have hhsub_le : h_sub ≤ 1 / (8 * (d : ℝ)) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hTsub_pos) (by positivity)]; nlinarith
  have hRsub_ex : ∃ R_sub : ℕ, 1 ≤ R_sub ∧
      (T_sub : ℝ) * ((2 * (R_init + K₀ * T_sub * R_sub) + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub ≤ ε / 6 := by
    have htend : Filter.Tendsto (fun R : ℕ => ((R : ℝ) ^ d) / (4 : ℝ) ^ R) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 4)
    let C_rad : ℝ := (T_sub : ℝ) * (2 * (R_init : ℝ) + 2 * (K₀ : ℝ) * (T_sub : ℝ) + 1) ^ d
    have hCrad_pos : 0 < C_rad := by positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨R₀, hR₀⟩ := htend ((ε / 6) / C_rad) (by positivity)
    let R_sub := max 1 R₀
    refine ⟨R_sub, le_max_left _ _, ?_⟩
    have hR1 : (1 : ℝ) ≤ (R_sub : ℝ) := by exact_mod_cast le_max_left 1 R₀
    have hrad : ((2 * (R_init + K₀ * T_sub * R_sub) + 1 : ℕ) : ℝ) ≤
        (2 * (R_init : ℝ) + 2 * (K₀ : ℝ) * (T_sub : ℝ) + 1) * (R_sub : ℝ) := by
      push_cast; nlinarith
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad d
    rw [mul_pow] at hpow
    have hR_t := hR₀ R_sub (le_max_right 1 R₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR_t
    have hdiv_eq : ((R_sub : ℝ) ^ d) * (1 / 4 : ℝ) ^ R_sub = ((R_sub : ℝ) ^ d) / (4 : ℝ) ^ R_sub := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    calc (T_sub : ℝ) * ((2 * (R_init + K₀ * T_sub * R_sub) + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub
        ≤ (T_sub : ℝ) * ((2 * (R_init : ℝ) + 2 * (K₀ : ℝ) * (T_sub : ℝ) + 1) ^ d * (R_sub : ℝ) ^ d) * (1 / 4 : ℝ) ^ R_sub :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (by positivity)
      _ = C_rad * (((R_sub : ℝ) ^ d) / (4 : ℝ) ^ R_sub) := by rw [← hdiv_eq]; unfold C_rad; ring
      _ ≤ C_rad * ((ε / 6) / C_rad) := mul_le_mul_of_nonneg_left hR_t.le hCrad_pos.le
      _ = ε / 6 := mul_div_cancel₀ _ hCrad_pos.ne'
  obtain ⟨R_sub, hRsub1, hDisp_err⟩ := hRsub_ex
  let R_box : ℕ := R_init + K₀ * T_sub * R_sub
  let L_coup : ℝ := max 100 ((2 * (R_box + 3) : ℕ) : ℝ)
  refine ⟨q, L_coup, R_box, hq0, hq_le_max, hK0q, Nat.le_add_right _ _, le_rfl, ?_⟩
  intro L _ hL hL_ge
  have hRL_strict : 2 * (R_box + 2) < L := by
    have h1 : ((2 * (R_box + 3) : ℕ) : ℝ) ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge
    have h2 : 2 * (R_box + 3) ≤ L := by exact_mod_cast h1
    omega
  let N_1bell : ℝ := 6 * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / ε
  let N_rt : ℝ := 6 * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * β / ε
  let N_coup : ℝ := max 1 (max N_1bell N_rt)
  refine ⟨N_coup, le_max_left _ _, ?_⟩
  intro N hN hN_ge r_t sliceA sliceB disc
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < β / (N : ℝ) := div_pos hβ hNpos
  have h1bell_err : ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / (N : ℝ) ≤ ε / 6 := by
    have hN1 : N_1bell ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN_ge)
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have hmul := (div_le_iff₀ hε).mp hN1
    linarith
  have hrt_err : ((2 * R_box + 3 : ℕ) : ℝ) ^ d * (2 * (d : ℝ)) * β / (N : ℝ) ≤ ε / 6 := by
    have hN2 : N_rt ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hN_ge)
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have hmul := (div_le_iff₀ hε).mp hN2
    linarith
  -- Step 1: Exact law & measurability of `disc`:
  have hdisc_all : ∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe ∧
      MeasurableSet {ω | disc ω = ωe} :=
    fun ωe => disc_law_and_meas hd hN hβ Ω μ bells hcount_m hcount_law ωe
  refine ⟨hdisc_all, ?_⟩
  -- Step 2: Bad sets `G_pi_βᶜ`, `G_pi_tᶜ`, `BadDisp`, `Bad1Bell`, `BadRt`!
  let G_pi : ℝ → Set Ω := fun s => {ω | ∀ x y, π s ω x = y ↔
    (∃ a : ℝ, a ≤ s ∧ Relation.ReflTransGen (step ω) (0, x) (a, y) ∧
      ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ s → u ≤ a)}
  have hGpi_β : μ (G_pi β)ᶜ = 0 := hπdef β hβ.le le_rfl
  have hGpi_t : μ (G_pi t)ᶜ = 0 := hπdef t ht0 htβ
  let BadPath : Fin T_sub → X → (Fin R_sub → Fin d × Bool) → Set Ω := fun t' x₀ dirs =>
    if Function.Injective (pathOf x₀ dirs) then
      {ω | ∀ i : Fin R_sub, 0 < ((bells (pathEdge x₀ dirs i) ω).filter
        (fun u => (t'.val : ℝ) * h_sub < u ∧ u ≤ ((t'.val + 1 : ℕ) : ℝ) * h_sub)).card}
    else ∅
  let BadDisp : Set Ω := ⋃ t' : Fin T_sub, ⋃ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
    ⋃ dirs : Fin R_sub → Fin d × Bool, BadPath t' x₀ dirs
  have hBadDisp_prob : (μ BadDisp).toReal ≤ ε / 6 :=
    (badDisp_prob_le (R_sub := R_sub) (R_box := R_box) hd hTsub_pos hβ hhsub_le Ω μ bells hcount_m hcount_law).trans hDisp_err
  let BadSlice : X → Fin N → Set Ω := fun x r =>
    {ω | ¬ ((∑ k : Fin (2 * d), ((bells (incEdge hd x k) ω).filter
      (fun u => (r.val : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card) ≤ 1)}
  let Bad1Bell : Set Ω := ⋃ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ⋃ r : Fin N, BadSlice x r
  have hBad1Bell_prob : (μ Bad1Bell).toReal ≤ ε / 6 :=
    (bad1Bell_prob_le (R_box := R_box) hd hN hβ Ω μ bells hcount_m hcount_law).trans h1bell_err
  have hrt_lt : r_t < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
  let BadRtEdge : X → Fin (2 * d) → Set Ω := fun x k =>
    {ω | 0 < ((bells (incEdge hd x k) ω).filter
      (fun u => (r_t : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r_t + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card}
  let BadRt : Set Ω := ⋃ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ⋃ k : Fin (2 * d), BadRtEdge x k
  have hBadRt_prob : (μ BadRt).toReal ≤ ε / 6 :=
    (badRt_prob_le (R_box := R_box) hd hN hrt_lt hβ Ω μ bells hcount_m hcount_law).trans hrt_err
  let BadAll : Set Ω := (G_pi β)ᶜ ∪ (G_pi t)ᶜ ∪ BadDisp ∪ Bad1Bell ∪ BadRt
  have hBadAll_prob : (μ BadAll).toReal ≤ ε / 2 := by
    have hmu : μ BadAll ≤ μ (G_pi β)ᶜ + μ (G_pi t)ᶜ + μ BadDisp + μ Bad1Bell + μ BadRt := by
      have h1 := MeasureTheory.measure_union_le (μ := μ) ((G_pi β)ᶜ ∪ (G_pi t)ᶜ ∪ BadDisp ∪ Bad1Bell) BadRt
      have h2 := MeasureTheory.measure_union_le (μ := μ) ((G_pi β)ᶜ ∪ (G_pi t)ᶜ ∪ BadDisp) Bad1Bell
      have h3 := MeasureTheory.measure_union_le (μ := μ) ((G_pi β)ᶜ ∪ (G_pi t)ᶜ) BadDisp
      have h4 := MeasureTheory.measure_union_le (μ := μ) (G_pi β)ᶜ (G_pi t)ᶜ
      exact h1.trans (add_le_add (h2.trans (add_le_add (h3.trans (add_le_add h4 le_rfl)) le_rfl)) le_rfl)
    rw [hGpi_β, hGpi_t, zero_add, zero_add] at hmu
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩, MeasureTheory.measure_ne_top μ _⟩) hmu
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩)
      (MeasureTheory.measure_ne_top μ _),
      ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)] at hto
    linarith only [hto, hBadDisp_prob, hBad1Bell_prob, hBadRt_prob]
  refine ⟨BadAll, hBadAll_prob, ?_⟩
  intro ω hnotBad
  have hpiβ : ω ∈ G_pi β := by
    by_contra hc; exact hnotBad (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  have hpit : ω ∈ G_pi t := by
    by_contra hc; exact hnotBad (Or.inl (Or.inl (Or.inl (Or.inr hc))))
  have hndisp : ω ∉ BadDisp := fun h => hnotBad (Or.inl (Or.inl (Or.inr h)))
  have hn1b : ω ∉ Bad1Bell := fun h => hnotBad (Or.inl (Or.inr h))
  have hnrt : ω ∉ BadRt := fun h => hnotBad (Or.inr h)
  have hdisp_det : ∀ (R : ℕ), R + T_sub * R_sub ≤ R_box →
      ∀ x₀ ∈ cubeZ (0 : Fin d → ℤ) R, ∀ (a : ℝ) (y : X),
        a ≤ β → Relation.ReflTransGen (step ω) (0, x₀) (a, y) →
        y ∈ cubeZ (0 : Fin d → ℤ) (R + T_sub * R_sub) := by
    intro R hRle x₀ hx₀ a y haβ hrt'
    refine det_displacement_bound hβ hTsub_pos hRsub1 (fun e => bells e ω) ?_ hRle hx₀ haβ hrt'
    intro t' z₀ hz₀ dirs hinj hact; apply hndisp
    refine Set.mem_iUnion.mpr ⟨t', Set.mem_iUnion.mpr ⟨z₀, Set.mem_iUnion.mpr ⟨hz₀,
      Set.mem_iUnion.mpr ⟨dirs, ?_⟩⟩⟩⟩
    simp only [BadPath, hinj, ite_true]; exact hact
  have h1bell : ∀ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∀ r : Fin N,
      (∑ k : Fin (2 * d), ((bells (incEdge hd x k) ω).filter
        (fun u => (r.val : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card) ≤ 1 := by
    intro x hx r; by_contra hnot
    exact hn1b (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, Set.mem_iUnion.mpr ⟨r, hnot⟩⟩⟩)
  have hstep_β : ∀ (R : ℕ), R + T_sub * R_sub ≤ R_box → ∀ x₀ ∈ cubeZ (0 : Fin d → ℤ) R,
      π β ω x₀ ∈ cubeZ (0 : Fin d → ℤ) (R + T_sub * R_sub) ∧
      redT (L := L) (π β ω x₀) = edgeTorusPerm hL hd (disc ω) (redT (L := L) x₀) := by
    intro R hRle x₀ hx₀
    obtain ⟨a_N, x_N, haN, hrtN, hqN, hxN_mem, hxN_seg⟩ :=
      det_round_agree hL hd hN hRL_strict hβ (fun e => bells e ω) (fun e => hbells_ran e ω)
        hdisp_det h1bell hRle hx₀ N le_rfl
    have hNβ : (N : ℝ) * (β / (N : ℝ)) = β := mul_div_cancel₀ β hNpos.ne'
    rw [hNβ] at haN hqN
    have hπ_eq : π β ω x₀ = x_N := (hpiβ x₀ x_N).mpr ⟨a_N, haN, hrtN, hqN⟩
    rw [hπ_eq]
    refine ⟨hxN_mem, ?_⟩
    unfold edgeTorusPerm torusPerm
    exact hxN_seg
  have horb_rad : ∀ x ∈ cubeZ (0 : Fin d → ℤ) R_init, ∀ k ≤ K₀,
      orbit ω k x ∈ cubeZ (0 : Fin d → ℤ) (R_init + k * T_sub * R_sub) ∧
      redT (L := L) (orbit ω k x) = ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[k]) (redT (L := L) x) := by
    intro x hx k; induction k with
    | zero => intro _; exact ⟨by simpa [orbit] using hx, by simp [orbit]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hmem, hred⟩ := ih (by omega)
      have hle : R_init + k * T_sub * R_sub + T_sub * R_sub ≤ R_box := by
        dsimp only [R_box]
        have : (k + 1) * T_sub * R_sub ≤ K₀ * T_sub * R_sub :=
          Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hk)
        nlinarith only [this]
      obtain ⟨hmem', hred'⟩ := hstep_β (R_init + k * T_sub * R_sub) hle (orbit ω k x) hmem
      have hmul : R_init + (k + 1) * T_sub * R_sub = R_init + k * T_sub * R_sub + T_sub * R_sub := by ring
      have horb_s : orbit ω (k + 1) x = π β ω (orbit ω k x) :=
        Function.iterate_succ_apply' (π β ω : X → X) k x
      rw [hmul, horb_s]
      refine ⟨hmem', ?_⟩
      rw [hred', hred, ← Function.iterate_succ_apply' (edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L) k (redT (L := L) x)]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx k hk
    obtain ⟨hmem, hred⟩ := horb_rad x hx k hk
    refine ⟨?_, hred⟩
    rw [mem_cubeZ_zero_iff] at hmem ⊢; intro j; have ⟨h1, h2⟩ := hmem j
    have : R_init + k * T_sub * R_sub ≤ R_box := by
      dsimp only [R_box]; exact Nat.add_le_add_left (Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hk)) R_init
    omega
  · intro ht0_eq x; subst ht0_eq
    exact (hpit x x).mpr ⟨0, le_rfl, Relation.ReflTransGen.refl,
      fun e _ u hu hu0 => by have := (hbells_ran e ω u hu).1; linarith⟩
  · intro _ ht_lo ht_hi x hx k hk
    obtain ⟨hmem, _⟩ := horb_rad x hx k (by omega)
    have hle : R_init + k * T_sub * R_sub + T_sub * R_sub ≤ R_box := by
      dsimp only [R_box]
      have : (k + 1) * T_sub * R_sub ≤ K₀ * T_sub * R_sub :=
        Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub (by omega))
      nlinarith only [this]
    obtain ⟨a_r, x_r, har_le, hrt_r, hq_r, hxr_mem, hxr_seg⟩ :=
      det_round_agree hL hd hN hRL_strict hβ (fun e => bells e ω) (fun e => hbells_ran e ω)
        hdisp_det h1bell hle hmem r_t hrt_lt.le
    have hxr_box : x_r ∈ cubeZ (0 : Fin d → ℤ) R_box := by
      rw [mem_cubeZ_zero_iff] at hxr_mem ⊢; intro j; have ⟨h1, h2⟩ := hxr_mem j; omega
    have hxr_box1 : x_r ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1) := by
      rw [mem_cubeZ_zero_iff] at hxr_box ⊢; intro j; have ⟨h1, h2⟩ := hxr_box j; omega
    have hq_t : ∀ e, touchesZ e x_r → ∀ u ∈ bells e ω, u ≤ t → u ≤ a_r := by
      intro e he u hu hut
      by_cases hgt : (r_t : ℝ) * (β / (N : ℝ)) < u
      · exfalso
        obtain ⟨k_e, rfl⟩ := (touchesZ_iff_incEdge hd x_r e).mp he
        apply hnrt
        refine Set.mem_iUnion.mpr ⟨x_r, Set.mem_iUnion.mpr ⟨hxr_box1, Set.mem_iUnion.mpr ⟨k_e, ?_⟩⟩⟩
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hgt, hut.trans ht_hi⟩⟩
      · exact hq_r e he u hu (le_of_not_gt hgt)
    have hπt_eq : π t ω (orbit ω k x) = x_r :=
      (hpit (orbit ω k x) x_r).mpr ⟨a_r, har_le.trans ht_lo, hrt_r, hq_t⟩
    rw [hπt_eq]; exact ⟨hxr_box, hxr_seg⟩

end
end TothPRG
