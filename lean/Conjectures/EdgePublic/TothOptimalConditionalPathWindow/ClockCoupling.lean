import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat

/-!
# Section 7.3 Clock Discretization and Cycle-Length Coupling

Couples the continuous-time interchange process `(Ω, μ, bells, π)` on `ℤ^d` to the discrete
layered torus permutation `edgeTorusPerm hL hd (disc ω)` on `Tor d L`, proving that for any
`δ > 0` and `q_max ∈ (0, 1)`, one can choose `q ∈ (0, q_max]`, large even `L`, and large `N`
so that `|returnRate hL hd hN β q ⟨0, _⟩ {0} - (1 - η)| ≤ δ`.
-/

namespace TothOCW

open Classical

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

lemma tipZ_prevZ {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    tipZ (prevZ x i, i) = x := by
  funext j; simp only [tipZ, prevZ]; split_ifs <;> ring

lemma prevZ_tipZ {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    prevZ (tipZ (x, i)) i = x := by
  funext j; simp only [tipZ, prevZ]; split_ifs <;> ring

lemma redT_tipZ {d L : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    redT (L := L) (tipZ (x, i)) = stepT (redT (L := L) x) i := by
  funext j; simp only [redT, tipZ, stepT, Function.update]; split_ifs with h <;> simp [h]

lemma redT_prevZ {d L : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    redT (L := L) (prevZ x i) = prevT (redT (L := L) x) i := by
  funext j; simp only [redT, prevZ, prevT, Function.update]; split_ifs with h <;> simp [h]

lemma mem_cubeZ_zero_iff {d : ℕ} {r : ℕ} {x : Fin d → ℤ} :
    x ∈ cubeZ (0 : Fin d → ℤ) r ↔ ∀ j : Fin d, -(r : ℤ) ≤ x j ∧ x j ≤ (r : ℤ) := by
  simp [cubeZ, Fintype.mem_piFinset]

lemma liftT_redT_of_mem_cubeZ {d L R : ℕ} [NeZero L] (hRL : 2 * R < L)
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

lemma roundOf_lt {d N : ℕ} (_hd : 0 < d) (s : Fin (numLayers d N)) : roundOf s < N := by
  unfold roundOf
  have hs := s.isLt
  unfold numLayers at hs
  exact Nat.div_lt_of_lt_mul (by linarith)

/-- Canonical `ℤ^d`-edge associated to a torus edge switch `e : EdgeSw d L N hd`. -/
def edgeOfSw {d L N : ℕ} {hd : 0 < d} (e : EdgeSw d L N hd) : (Fin d → ℤ) × Fin d :=
  (liftT (L := L) 0 e.1.2, mdir (layerM hd e.1.1))

lemma edgeOfSw_roundOf_ne {d L N : ℕ} [NeZero L] {hd : 0 < d}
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

lemma edgeOfSw_edgeSwOf_of_mem_cubeZ {d L N R : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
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
    have he1 : e.1 = (s, redT (L := L) x) := by
      unfold e edgeSwOf; simp [m, ha]
    constructor
    · unfold edgeOfSw; rw [he1]; dsimp only
      exact Prod.ext (liftT_redT_of_mem_cubeZ hRL hx_mem1) rfl
    · unfold mate; simp only [ha, ite_true]; exact (redT_tipZ x dir).symm
  · have haf : isAnchor m (redT (L := L) x) = false := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.false_eq_true, ite_false]
    have he1 : e.1 = (s, prevT (redT (L := L) x) dir) := by
      unfold e edgeSwOf; simp [m, dir, ha]
    constructor
    · unfold edgeOfSw; rw [he1]; dsimp only
      rw [← redT_prevZ]
      exact Prod.ext (liftT_redT_of_mem_cubeZ hRL hprev_mem) rfl
    · unfold mate; simp only [haf, Bool.false_eq_true, ite_false]; exact (redT_prevZ x dir).symm

/-- Enumeration of the `2 * d` edges incident to `x` in `ℤ^d`. -/
def incEdge {d : ℕ} (_hd : 0 < d) (x : Fin d → ℤ) (k : Fin (2 * d)) : (Fin d → ℤ) × Fin d :=
  let dir : Fin d := ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then (x, dir) else (prevZ x dir, dir)

lemma incEdge_injective {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) :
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
    have hdir : (⟨a.val / 2, by omega⟩ : Fin d) = ⟨b.val / 2, by omega⟩ := Fin.ext hdiv
    split_ifs at h1 with ha hb
    · omega
    · have := congrFun h1 ⟨b.val / 2, by omega⟩; simp [prevZ] at this; omega
    · have := congrFun h1 ⟨a.val / 2, by omega⟩; simp [prevZ] at this
    · omega
  exact Fin.ext (by omega)

lemma touchesZ_iff_incEdge {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) (e : (Fin d → ℤ) × Fin d) :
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

/-! ## Section 2: Exact Poisson-to-Bernoulli Law via Complement Induction -/

/-- Exact product Bernoulli law for `0 < count` indicators across disjoint space-time slices. -/
lemma prob_count_bool_eq_prod {d : ℕ} {β : ℝ}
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
  intro m
  induction m with
  | zero =>
    intro J g hJI hm
    have hgf : ∀ i ∈ J, g i = false := by
      intro i hi
      by_contra hne
      have hgt : g i = true := Bool.eq_true_of_not_eq_false hne
      have hmem : i ∈ J.filter (fun j => g j = true) := Finset.mem_filter.mpr ⟨hi, hgt⟩
      have hpos : 0 < (J.filter (fun j => g j = true)).card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    have hset : {ω | ∀ i ∈ J, (0 < count (edge i) (a i) (b i) ω) ↔ g i = true} =
        {ω | ∀ j : Fin J.card, count (edge (eJ j).1) (a (eJ j).1) (b (eJ j).1) ω = 0} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hall j
        have := hall (eJ j).1 (eJ j).2
        rw [hgf (eJ j).1 (eJ j).2] at this
        simp only [Bool.false_eq_true, iff_false, not_lt, Nat.le_zero] at this
        exact this
      · intro hall i hi
        rw [hgf i hi]
        have := hall (eJ.symm ⟨i, hi⟩)
        simp only [Equiv.apply_symm_apply] at this
        simp [this]
    rw [hset]
    have hlaw := hcount_law J.card (fun j => edge (eJ j).1) (fun j => a (eJ j).1) (fun j => b (eJ j).1)
      (fun _ => 0)
      (fun j => let h1 := hab (eJ j).1 (hJI (eJ j).2); ⟨h1.1, h1.2.1, h1.2.2.1⟩)
      (fun j₁ j₂ hne heq => hdisj (eJ j₁).1 (hJI (eJ j₁).2) (eJ j₂).1 (hJI (eJ j₂).2)
        (fun h => hne (eJ.injective (Subtype.ext h))) heq)
    rw [hlaw]
    calc ∏ j : Fin J.card, Real.exp (-(b (eJ j).1 - a (eJ j).1)) * (b (eJ j).1 - a (eJ j).1) ^ 0 / (Nat.factorial 0 : ℝ)
        = ∏ j : Fin J.card, Real.exp (-h) := by
          apply Finset.prod_congr rfl; intro j _
          rw [(hab (eJ j).1 (hJI (eJ j).2)).2.2.2]; simp
      _ = ∏ i ∈ J, Real.exp (-h) := by
          rw [← Finset.prod_coe_sort J, ← Equiv.prod_comp eJ]
      _ = ∏ i ∈ J, (if g i then 1 - Real.exp (-h) else Real.exp (-h)) := by
          apply Finset.prod_congr rfl; intro i hi; simp [hgf i hi]
  | succ m ih =>
    intro J g hJI hm
    have hpos : 0 < (J.filter (fun i => g i = true)).card := by omega
    obtain ⟨i₀, hi₀f⟩ := Finset.card_pos.mp hpos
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
      intro i bval
      cases bval
      · have heq : {ω | (0 < count (edge i) (a i) (b i) ω) ↔ false = true} =
            (count (edge i) (a i) (b i)) ⁻¹' {0} := by
          ext ω; simp
        rw [heq]; exact (hcount_m (edge i) (a i) (b i)) (MeasurableSet.singleton 0)
      · have heq : {ω | (0 < count (edge i) (a i) (b i) ω) ↔ true = true} =
            ((count (edge i) (a i) (b i)) ⁻¹' {0})ᶜ := by
          ext ω; simp [Nat.pos_iff_ne_zero]
        rw [heq]; exact ((hcount_m (edge i) (a i) (b i)) (MeasurableSet.singleton 0)).compl
    have hmeas_pos : MeasurableSet S_pos := by
      have heq : S_pos = ⋂ i ∈ J, {ω | (0 < count (edge i) (a i) (b i) ω) ↔ g i = true} := by
        ext ω; simp [S_pos]
      rw [heq]; exact Finset.measurableSet_biInter J (fun i _ => hmeas_c i (g i))
    have hmeas_zero : MeasurableSet S_zero := by
      have heq : S_zero = ⋂ i ∈ J, {ω | (0 < count (edge i) (a i) (b i) ω) ↔ g' i = true} := by
        ext ω; simp [S_zero]
      rw [heq]; exact Finset.measurableSet_biInter J (fun i _ => hmeas_c i (g' i))
    have hunion : S_all = S_pos ∪ S_zero := by
      ext ω; simp only [S_all, S_pos, S_zero, Set.mem_union, Set.mem_ofPred_eq]
      constructor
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
          simp only [g', Function.update_of_ne hne] at this
          exact this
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
    rw [hprod_g]
    linarith [hadd, hIH1, hIH2, hprod_g']

/-! ## Section 3: Loop Erasure and Sub-Interval Simple-Path Displacement Bound -/

/-- Step from `x` in signed lattice direction `(j, dir)` (`true` = `+e_j`, `false` = `-e_j`). -/
def stepDir {d : ℕ} (x : Fin d → ℤ) (s : Fin d × Bool) : Fin d → ℤ :=
  if s.2 then tipZ (x, s.1) else prevZ x s.1

/-- Lattice path of length `R` starting at `x₀` following signed directions `dirs` (on `ℕ`). -/
def pathOfN {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) : ℕ → (Fin d → ℤ)
  | 0 => x₀
  | k + 1 => if h : k < R then stepDir (pathOfN x₀ dirs k) (dirs ⟨k, h⟩) else x₀

/-- Lattice path of length `R` starting at `x₀` following signed directions `dirs`. -/
def pathOf {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin (R + 1)) : Fin d → ℤ :=
  pathOfN x₀ dirs i.val

/-- Lattice edge traversed at step `i : Fin R` of `pathOf x₀ dirs`. -/
def pathEdge {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin R) :
    (Fin d → ℤ) × Fin d :=
  if (dirs i).2 then (pathOf x₀ dirs i.castSucc, (dirs i).1)
  else (pathOf x₀ dirs i.succ, (dirs i).1)

lemma pathOf_succ {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin R) :
    pathOf x₀ dirs i.succ = stepDir (pathOf x₀ dirs i.castSucc) (dirs i) := by
  simp [pathOf, pathOfN, i.isLt]

lemma pathEdge_endpoints {d R : ℕ} (x₀ : Fin d → ℤ) (dirs : Fin R → Fin d × Bool) (i : Fin R) :
    let e := pathEdge x₀ dirs i
    (pathOf x₀ dirs i.castSucc = e.1 ∧ pathOf x₀ dirs i.succ = tipZ e) ∨
    (pathOf x₀ dirs i.castSucc = tipZ e ∧ pathOf x₀ dirs i.succ = e.1) := by
  intro e
  have hnext := pathOf_succ x₀ dirs i
  dsimp only [e]; unfold pathEdge
  cases hb : (dirs i).2
  · right
    simp only [Bool.false_eq_true, ite_false, and_true]
    rw [hnext]; unfold stepDir; simp [hb, tipZ_prevZ]
  · left
    simp only [ite_true, true_and]
    rw [hnext]; unfold stepDir; simp [hb]

lemma pathEdge_injective_of_pathOf_injective {d R : ℕ} (x₀ : Fin d → ℤ)
    (dirs : Fin R → Fin d × Bool) (hinj : Function.Injective (pathOf x₀ dirs)) :
    Function.Injective (pathEdge x₀ dirs) := by
  intro i j hij
  have hi := pathEdge_endpoints x₀ dirs i
  have hj := pathEdge_endpoints x₀ dirs j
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

/-- Valid active-edge step between two lattice vertices. -/
def ActiveStep {d : ℕ} (active : ((Fin d → ℤ) × Fin d) → Prop) (x y : Fin d → ℤ) : Prop :=
  ∃ e, active e ∧ ((x = e.1 ∧ y = tipZ e) ∨ (x = tipZ e ∧ y = e.1))

/-- Loop erasure: any finite chain of `ActiveStep`s from `x` to `y` can be shortened to a
`Nodup` list from `x` to `y` with consecutive pairs satisfying `ActiveStep`. -/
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
  intro n
  induction n with
  | zero =>
    intro L hlen hhead _ _
    cases L with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hhead hlast hchain
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, hhead, hlast, hchain⟩
    · -- Split `L` at a repeated element `v`:
      have hrep : ∃ (p q r : List (Fin d → ℤ)) (v : Fin d → ℤ), L = p ++ v :: q ++ v :: r := by
        clear hlen hhead hlast hchain ih
        induction L with
        | nil => exact False.elim (hnd List.nodup_nil)
        | cons a tl ihtl =>
          rw [List.nodup_cons] at hnd
          push Not at hnd
          by_cases ha : a ∈ tl
          · obtain ⟨q, r, rfl⟩ := List.append_of_mem ha
            exact ⟨[], q, r, a, by simp⟩
          · obtain ⟨p, q, r, v, rfl⟩ := ihtl (hnd ha)
            exact ⟨a :: p, q, r, v, by simp⟩
      obtain ⟨p, q, r, v, rfl⟩ := hrep
      let L1 : List (Fin d → ℤ) := p ++ v :: r
      have hlen1 : L1.length ≤ n := by
        have hlenL : (p ++ v :: q ++ v :: r).length = p.length + q.length + r.length + 2 := by
          simp; omega
        have hlenL1 : L1.length = p.length + r.length + 1 := by simp [L1]; omega
        omega
      have hhead1 : L1.head? = some x := by
        cases p with
        | nil => simpa [L1] using hhead
        | cons a p' => simpa [L1] using hhead
      have hlast1 : L1.getLast? = some y := by
        have h1 : (p ++ v :: q ++ v :: r).getLast? = (v :: r).getLast? := by
          rw [show p ++ v :: q ++ v :: r = (p ++ v :: q) ++ (v :: r) by simp [List.append_assoc],
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v r)]
        have h2 : L1.getLast? = (v :: r).getLast? := by
          exact List.getLast?_append_of_ne_nil p (List.cons_ne_nil v r)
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
          rw [h1, h2]
          exact hchain i (by simp [L1] at hi; simp; omega)
        · have hshift : i + q.length + 1 + 1 < (p ++ v :: q ++ v :: r).length := by
            simp [L1] at hi; simp; omega
          have h1 : L1[i] = (p ++ v :: q ++ v :: r)[i + q.length + 1]'(by omega) := by
            have hge : p.length ≤ i := by omega
            have hA : L1[i] = (v :: r)[i - p.length]'(by simp [L1] at hi; simp; omega) :=
              List.getElem_append_right hge
            have hB : (p ++ (v :: q) ++ (v :: r))[i + q.length + 1]'(by rw [← hL_eq]; omega) =
                (v :: r)[i - p.length]'(by simp [L1] at hi; simp; omega) := by
              rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp; omega
            rw [hA, ← hB]
          have h2 : L1[i + 1] = (p ++ v :: q ++ v :: r)[i + q.length + 1 + 1]'(by omega) := by
            have hge : p.length ≤ i + 1 := by omega
            have hA : L1[i + 1] = (v :: r)[i + 1 - p.length]'(by simp [L1] at hi; simp; omega) :=
              List.getElem_append_right hge
            have hB : (p ++ (v :: q) ++ (v :: r))[i + q.length + 1 + 1]'(by rw [← hL_eq]; omega) =
                (v :: r)[i + 1 - p.length]'(by simp [L1] at hi; simp; omega) := by
              rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp; omega
            rw [hA, ← hB]
          rw [h1, h2]
          exact hchain (i + q.length + 1) hshift
      exact ih L1 hlen1 hhead1 hlast1 hchain1

/-- Extract a simple path `dirs : Fin R → Fin d × Bool` from a `Nodup` `ActiveStep` chain of
length `≥ R + 1` starting at `x₀`. -/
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
    intro i
    obtain ⟨e, he_act, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hchain i.val (by omega)
    · refine ⟨(e.2, true), ?_, ?_⟩
      · simp [stepDir, h1, h2]
      · simp only [ite_true]; rw [h1, Prod.mk.eta]; exact he_act
    · refine ⟨(e.2, false), ?_, ?_⟩
      · simp only [stepDir, Bool.false_eq_true, ite_false]
        rw [h1, h2, prevZ_tipZ]
      · simp only [Bool.false_eq_true, ite_false]; rw [h2, Prod.mk.eta]; exact he_act
  let dirs : Fin R → Fin d × Bool := fun i => Classical.choose (hstep i)
  have hdirs_spec : ∀ i : Fin R,
      L[i.val + 1]'(by omega) = stepDir (L[i.val]'(by omega)) (dirs i) ∧
      active (if (dirs i).2 then (L[i.val]'(by omega), (dirs i).1) else (L[i.val + 1]'(by omega), (dirs i).1)) :=
    fun i => Classical.choose_spec (hstep i)
  have hpath_eq : ∀ k (hk : k < R + 1), pathOf x₀ dirs ⟨k, hk⟩ = L[k]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro hk
      cases L with
      | nil => simp at hhead
      | cons a tl =>
        simp at hhead; subst hhead; simp [pathOf, pathOfN]
    | succ k ih =>
      intro hk
      have hs : pathOf x₀ dirs ⟨k + 1, hk⟩ = stepDir (pathOf x₀ dirs ⟨k, by omega⟩) (dirs ⟨k, by omega⟩) := by
        simp [pathOf, pathOfN, show k < R by omega]
      rw [hs, ih (by omega)]
      exact (hdirs_spec ⟨k, by omega⟩).1.symm
  refine ⟨dirs, ?_, ?_⟩
  · intro a b hab
    rw [hpath_eq a.val a.isLt, hpath_eq b.val b.isLt] at hab
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have := hinj (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro i
    unfold pathEdge
    have h1 : pathOf x₀ dirs i.castSucc = L[i.val]'(by omega) := hpath_eq i.val (by omega)
    have h2 : pathOf x₀ dirs i.succ = L[i.val + 1]'(by omega) := hpath_eq (i.val + 1) (by omega)
    rw [h1, h2]
    exact (hdirs_spec i).2

/-- If a `Nodup` `ActiveStep` chain goes from `x` to `y` with `|y j - x j| ≥ R`, its length is
at least `R + 1`. -/
private lemma active_chain_length_ge {d : ℕ} {active : ((Fin d → ℤ) × Fin d) → Prop}
    {x y : Fin d → ℤ} (L : List (Fin d → ℤ))
    (hhead : L.head? = some x) (hlast : L.getLast? = some y)
    (hchain : L.IsChain (ActiveStep active)) (j : Fin d) :
    |y j - x j| ≤ (L.length - 1 : ℕ) := by
  induction L generalizing x with
  | nil => simp at hhead
  | cons a tl ih =>
    simp at hhead; subst hhead
    cases tl with
    | nil =>
      simp at hlast; subst hlast; simp
    | cons b tl' =>
      rw [List.isChain_cons_cons] at hchain
      have hlast' : (b :: tl').getLast? = some y := by simpa using hlast
      have hih := ih rfl hlast' hchain.2
      have hstep1 : |b j - a j| ≤ 1 := by
        obtain ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hchain.1
        · rw [h1, h2]; unfold tipZ; split_ifs <;> simp
        · rw [h1, h2]; unfold tipZ; split_ifs <;> simp
      have htri : |y j - a j| ≤ |y j - b j| + |b j - a j| := by
        have := abs_add_le (y j - b j) (b j - a j); simpa using this
      simp only [List.length_cons] at hih ⊢
      omega

/-! ## Section 4: Master Clock-Discretization Coupling Theorem -/

/-- Convert any `ReflTransGen` of continuous clock steps inside `(t0, t1]` into an `ActiveStep`
chain of vertices, where active edges are those with a bell in `(t0, t1]`. -/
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
    intro u v hr; induction hr with
    | refl => exact le_rfl
    | tail _ hs ihs => exact ihs.trans hs.1.le
  induction hrt with
  | refl => exact ⟨[p₁.2], rfl, rfl, List.isChain_singleton _⟩
  | @tail q r hrt_q hstep ih =>
    have hqt : q.1 ≤ t1 := by linarith [hstep.1, hp2t]
    obtain ⟨L, hhead, hlast, hch⟩ := ih hqt
    have hq_ge : t0 ≤ q.1 := hp1t.trans (hmono hrt_q)
    have hact : ActiveStep (fun e => 0 < ((bells e).filter (fun u => t0 < u ∧ u ≤ t1)).card) q.2 r.2 := by
      obtain ⟨e, hbell, hend⟩ := hstep.2.2
      exact ⟨e, Finset.card_pos.mpr ⟨r.1, Finset.mem_filter.mpr ⟨hbell, lt_of_le_of_lt hq_ge hstep.1, hp2t⟩⟩, hend⟩
    refine ⟨L ++ [r.2], ?_, by simp, ?_⟩
    · cases L with
      | nil => simp at hhead
      | cons a tl => simpa using hhead
    · obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
      rw [List.isChain_iff_getElem] at hch ⊢
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < (init ++ [q.2]).length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hch i hlt
      · have hi_eq : i = init.length := by simp at hlt; omega
        have h1 : ((init ++ [q.2]) ++ [r.2])[i]'(by simp; omega) = q.2 := by
          rw [List.getElem_append_left (by simp; omega)]; simp [hi_eq]
        have h2 : ((init ++ [q.2]) ++ [r.2])[i + 1]'(by simp; omega) = r.2 := by
          rw [List.getElem_append_right (by simp; omega)]; simp [hi_eq]
        rw [h1, h2]; exact hact

/-- Probability that `≥ 2` Poisson bells ring on the `2 * d` edges touching `x` in `(a, b]`
is at most `4 * d^2 * (b - a)^2`. -/
lemma badSlice_prob_le {d : ℕ} (hd : 0 < d) {β : ℝ}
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
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor <;> intro h <;> omega
    rw [heq]
    exact (hm (Set.Finite.measurableSet (by simp : ({0, 1} : Set ℕ).Finite))).compl
  refine ⟨hBad_m, ?_⟩
  set h : ℝ := b_r - a_r
  have hh_pos : 0 < h := sub_pos.mpr hab_r.2.1
  let S0 : Set Ω := {ω | ∀ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω = 0}
  let S1 : Fin (2 * d) → Set Ω := fun k₀ =>
    {ω | ∀ k : Fin (2 * d), count (incEdge hd x k) a_r b_r ω = if k = k₀ then 1 else 0}
  have hS0_m : MeasurableSet S0 := by
    have heq : S0 = ⋂ k : Fin (2 * d), (count (incEdge hd x k) a_r b_r) ⁻¹' {0} := by ext ω; simp [S0]
    rw [heq]; exact MeasurableSet.iInter (fun k => (hcount_m _ _ _) (MeasurableSet.singleton 0))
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
        obtain ⟨k₀, hk₀⟩ := hex
        refine ⟨k₀, fun k => ?_⟩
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
        (Nat.factorial (if k₀ = k₀ then 1 else 0) : ℝ) = h * Real.exp (-h) := by
      simp [h]; ring
    have hrest : ∏ k ∈ Finset.univ.erase k₀,
        (Real.exp (-(b_r - a_r)) * (b_r - a_r) ^ (if k = k₀ then 1 else 0) /
          (Nat.factorial (if k = k₀ then 1 else 0) : ℝ)) =
        (Real.exp (-h)) ^ (2 * d - 1) := by
      calc _ = ∏ _k ∈ Finset.univ.erase k₀, Real.exp (-h) := by
            apply Finset.prod_congr rfl; intro k hk
            simp [(Finset.mem_erase.mp hk).1, h]
        _ = _ := by simp [Finset.card_erase_of_mem]
    rw [hterm, hrest, mul_assoc, ← pow_succ', show 2 * d - 1 + 1 = 2 * d by omega, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hgood_val : (μ Badᶜ).toReal = (1 + 2 * (d : ℝ) * h) * Real.exp (-(2 * (d : ℝ) * h)) := by
    rw [hmu_good, hP0]; simp_rw [hP1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hsum1 : (μ Bad).toReal + (μ Badᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _),
      MeasureTheory.measure_add_measure_compl hBad_m, MeasureTheory.measure_univ]
    simp
  have hexp_lb : 1 - 2 * (d : ℝ) * h ≤ Real.exp (-(2 * (d : ℝ) * h)) := by
    have := Real.add_one_le_exp (-(2 * (d : ℝ) * h)); linarith
  have hprod_lb : 1 - 4 * (d : ℝ) ^ 2 * h ^ 2 ≤ (μ Badᶜ).toReal := by
    rw [hgood_val]
    have h1 := mul_le_mul_of_nonneg_left hexp_lb (show 0 ≤ 1 + 2 * (d : ℝ) * h by positivity)
    nlinarith [h1]
  linarith [hsum1, hprod_lb]

/-- Deterministic displacement bound on `BadDispᶜ`: if no injective path of length `R_sub`
starting inside `cubeZ 0 R_box` has all edges active in any sub-interval `(t * h_sub, (t+1) * h_sub]`,
then any continuous clock trajectory from `(0, x₀)` (`x₀ ∈ cubeZ 0 R`, `R + T_sub * R_sub ≤ R_box`)
to `(a, y)` with `a ≤ β` stays inside `cubeZ 0 (R + T_sub * R_sub)`. -/
lemma det_displacement_bound {d T_sub R_sub R_box : ℕ}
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
  have hhsub_pos : 0 < h_sub := div_pos hβ (Nat.cast_pos.mpr hTsub_pos)
  let stepRel : (ℝ × (Fin d → ℤ)) → (ℝ × (Fin d → ℤ)) → Prop := fun p r =>
    p.1 < r.1 ∧
    (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
    ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
  have hmono : ∀ {u v : ℝ × (Fin d → ℤ)}, Relation.ReflTransGen stepRel u v → u.1 ≤ v.1 := by
    intro u v hr; induction hr with
    | refl => exact le_rfl
    | tail _ hs ihs => exact ihs.trans hs.1.le
  have hsub_disp : ∀ (t : Fin T_sub) (z₀ : Fin d → ℤ), z₀ ∈ cubeZ (0 : Fin d → ℤ) R_box →
      ∀ (p₁ p₂ : ℝ × (Fin d → ℤ)), p₁.2 = z₀ → (t.val : ℝ) * h_sub ≤ p₁.1 → p₂.1 ≤ ((t.val + 1 : ℕ) : ℝ) * h_sub →
      Relation.ReflTransGen stepRel p₁ p₂ →
      ∀ j : Fin d, |p₂.2 j - z₀ j| < (R_sub : ℤ) := by
    intro t z₀ hz₀ p₁ p₂ hp1x hp1t hp2t hrt'
    obtain ⟨L, hhead, hlast, hch⟩ := step_reflTransGen_to_chain bells hp1t hp2t hrt'
    rw [hp1x] at hhead
    obtain ⟨L', hnd, hhead', hlast', hch'⟩ := active_chain_nodup L hhead hlast hch
    intro j
    by_contra hge; push Not at hge
    have hlen_ge := active_chain_length_ge L' hhead' hlast' hch' j
    have hlen : R_sub + 1 ≤ L'.length := by omega
    obtain ⟨dirs, hinj, hact_all⟩ := exists_simple_path_of_nodup_chain L' hnd hhead' hlen hch'
    exact hndisp t z₀ hz₀ dirs hinj hact_all
  have hchain_sub : ∀ k : ℕ, k ≤ T_sub →
      ∀ (p : ℝ × (Fin d → ℤ)), p.1 ≤ (k : ℝ) * h_sub → Relation.ReflTransGen stepRel (0, x₀) p →
      p.2 ∈ cubeZ (0 : Fin d → ℤ) (R + k * R_sub) := by
    intro k
    induction k with
    | zero =>
      intro _ p hp hr
      have hp0 : p = (0, x₀) := by
        rcases Relation.ReflTransGen.cases_head hr with h | ⟨q, hstep, hrest⟩
        · exact h.symm
        · have : (0 : ℝ) < p.1 := lt_of_lt_of_le hstep.1 (hmono hrest)
          simp at hp; linarith
      rw [hp0]; simpa using hx₀
    | succ k ih =>
      intro hk p hp hr
      have hsplit : ∃ q : ℝ × (Fin d → ℤ), q.1 ≤ (k : ℝ) * h_sub ∧
          Relation.ReflTransGen stepRel (0, x₀) q ∧
          (q = p ∨ ∃ q' : ℝ × (Fin d → ℤ), stepRel q q' ∧ (k : ℝ) * h_sub < q'.1 ∧ Relation.ReflTransGen stepRel q' p) := by
        clear hp
        induction hr with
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
          refine ⟨hq't, ?_, hqq'.2.2⟩
          intro e he u hu h1 h2
          exact hqq'.2.1 e he u hu (lt_of_le_of_lt hq_t h1) h2
        have hrt_sub : Relation.ReflTransGen stepRel ((k : ℝ) * h_sub, q.2) p :=
          Relation.ReflTransGen.head hstep_shift hq'p
        have hq_box : q.2 ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          rw [mem_cubeZ_zero_iff] at hq_mem ⊢; intro j; have ⟨h1, h2⟩ := hq_mem j
          have : R + k * R_sub ≤ R_box := by nlinarith
          omega
        have hbd := hsub_disp ⟨k, by omega⟩ q.2 hq_box ((k : ℝ) * h_sub, q.2) p rfl le_rfl
          (by simpa [Nat.cast_add, Nat.cast_one] using hp) hrt_sub
        rw [mem_cubeZ_zero_iff] at hq_mem ⊢; intro j
        have ⟨h1, h2⟩ := hq_mem j
        have h3 := abs_lt.mp (hbd j)
        have hmul : (k + 1) * R_sub = k * R_sub + R_sub := by ring
        omega
  have hTβ : (T_sub : ℝ) * h_sub = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hTsub_pos.ne')
  exact hchain_sub T_sub le_rfl (a, y) (hTβ.symm ▸ haβ) hrt

private lemma segPerm_succ_apply {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (s m : ℕ) (h : s + (m + 1) ≤ numLayers d N) (x : Tor d L) :
    segPerm hL hd ω s (m + 1) h x =
      layerPerm hL hd ω ⟨s + m, by omega⟩ (segPerm hL hd ω s m (by omega) x) := rfl

/-- Deterministic one-period exact agreement between the continuous clock trajectory `π_β` and
the discrete torus permutation `edgeTorusPerm hL hd ωe` on `cubeZ 0 R` when `R + Δ ≤ R_box`. -/
lemma det_period_agree {d L N R_box Δ : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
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
    {R : ℕ} (hRle : R + Δ ≤ R_box) {x₀ : Fin d → ℤ} (hx₀ : x₀ ∈ cubeZ (0 : Fin d → ℤ) R) :
    let stepRel : (ℝ × (Fin d → ℤ)) → (ℝ × (Fin d → ℤ)) → Prop := fun p r =>
      p.1 < r.1 ∧
      (∀ e, touchesZ e p.2 → ∀ u ∈ bells e, p.1 < u → u < r.1 → False) ∧
      ∃ e, r.1 ∈ bells e ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
    let ωe : EdgeCfg d L N hd := fun e =>
      decide (0 < ((bells (edgeOfSw e)).filter
        (fun u => (roundOf e.1.1 : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card)
    (∃ (a_N : ℝ) (x_N : Fin d → ℤ),
      a_N ≤ β ∧
      Relation.ReflTransGen stepRel (0, x₀) (a_N, x_N) ∧
      (∀ e, touchesZ e x_N → ∀ u ∈ bells e, u ≤ β → u ≤ a_N) ∧
      x_N ∈ cubeZ (0 : Fin d → ℤ) (R + Δ) ∧
      redT (L := L) x_N = edgeTorusPerm hL hd ωe (redT (L := L) x₀)) ∧
    ∀ (r : ℕ) (hr : r ≤ N),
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
  have hround : ∀ (r : ℕ) (hr : r ≤ N),
      ∃ (a : ℝ) (x : Fin d → ℤ),
        a ≤ (r : ℝ) * (β / (N : ℝ)) ∧
        Relation.ReflTransGen stepRel (0, x₀) (a, x) ∧
        (∀ e, touchesZ e x → ∀ u ∈ bells e, u ≤ (r : ℝ) * (β / (N : ℝ)) → u ≤ a) ∧
        x ∈ cubeZ (0 : Fin d → ℤ) (R + Δ) ∧
        redT (L := L) x = segPerm hL hd (mkSwCfg ωe (fun _ => false)) 0 (2 * d * r)
          (by unfold numLayers; nlinarith) (redT (L := L) x₀) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, x₀, by simp, Relation.ReflTransGen.refl, ?_, ?_, by simp [segPerm]⟩
      · intro e _ u hu hle; have := (hbells_ran e u hu).1; simp at hle; linarith
      · rw [mem_cubeZ_zero_iff] at hx₀ ⊢; intro j; have ⟨h1, h2⟩ := hx₀ j; omega
    | succ r ih =>
      intro hr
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
        simp only [Equiv.Perm.mul_apply, zero_add] at hfun
        simpa [h2] using hfun
      have hlay_act : ∀ (z : Fin d → ℤ) (hz : z ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1)) (k : Fin (2 * d)),
          let s : Fin (numLayers d N) := ⟨2 * d * r + k.val, by unfold numLayers; nlinarith [k.isLt]⟩
          let eSw := edgeSwOf hL hd s (redT (L := L) z)
          touchesZ (edgeOfSw eSw) z ∧
          sliceA eSw = t0 ∧ sliceB eSw = t1 ∧
          (count (edgeOfSw eSw) t0 t1 = 0 →
            layerPerm hL hd (mkSwCfg ωe (fun _ => false)) s (redT (L := L) z) = redT (L := L) z) ∧
          (0 < count (edgeOfSw eSw) t0 t1 →
            layerPerm hL hd (mkSwCfg ωe (fun _ => false)) s (redT (L := L) z) =
              mate (layerM hd s) (redT (L := L) z)) := by
        intro z hz k s eSw
        have hround_eq : roundOf eSw.1.1 = r := by
          have hs_eq : eSw.1.1 = s := by unfold eSw edgeSwOf; split_ifs <;> rfl
          rw [hs_eq]; unfold roundOf; dsimp only [s]
          have hk := k.isLt
          calc (2 * d * r + k.val) / (2 * d) = (k.val + 2 * d * r) / (2 * d) := by ring_nf
            _ = k.val / (2 * d) + r := Nat.add_mul_div_left k.val r (by omega)
            _ = r := by rw [Nat.div_eq_of_lt hk, zero_add]
        have hA_eq : sliceA eSw = t0 := by simp [sliceA, hround_eq, t0]
        have hB_eq : sliceB eSw = t1 := by simp [sliceB, hround_eq, t1]
        have htouch : touchesZ (edgeOfSw eSw) z := by
          have h := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd hRL_strict hz s
          dsimp only at h; split_ifs at h
          · rw [h.1]; exact Or.inl rfl
          · rw [h.1]; exact Or.inr (tipZ_prevZ z _).symm
        refine ⟨htouch, hA_eq, hB_eq, ?_, ?_⟩
        · intro hc0
          unfold layerPerm; dsimp only [Equiv.coe_fn_mk, mkSwCfg, Sum.elim_inl, ωe]
          change (if decide (0 < count (edgeOfSw eSw) (sliceA eSw) (sliceB eSw)) = true then _ else _) = _
          rw [hA_eq, hB_eq, hc0]; simp
        · intro hcpos
          unfold layerPerm; dsimp only [Equiv.coe_fn_mk, mkSwCfg, Sum.elim_inl, ωe]
          change (if decide (0 < count (edgeOfSw eSw) (sliceA eSw) (sliceB eSw)) = true then _ else _) = _
          rw [hA_eq, hB_eq]; simp [hcpos]
      have hsum_le1 : ∑ k : Fin (2 * d), count (incEdge hd x_r k) t0 t1 ≤ 1 := h1bell x_r hxr_box1 rFin
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum_le1 with hsum0 | hsum1
      · have hall0 : ∀ e, touchesZ e x_r → count e t0 t1 = 0 := by
          intro e he
          obtain ⟨k, rfl⟩ := (touchesZ_iff_incEdge hd x_r e).mp he
          exact (Finset.sum_eq_zero_iff.mp hsum0) k (Finset.mem_univ k)
        have hfix : ∀ m (hm : m ≤ 2 * d),
            segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * r) m
              (by unfold numLayers; nlinarith) (redT (L := L) x_r) = redT (L := L) x_r := by
          intro m; induction m with
          | zero => intro _; simp [segPerm]
          | succ m ihm =>
            intro hm
            rw [segPerm_succ_apply, ihm (by omega)]
            have hl := hlay_act x_r hxr_box1 ⟨m, by omega⟩
            exact hl.2.2.2.1 (hall0 _ hl.1)
        refine ⟨a_r, x_r, by dsimp only [t0, t1] at har_le ⊢; push_cast; nlinarith [div_pos hβ (Nat.cast_pos.mpr hN)],
          hrt_r, ?_, hxr_mem, ?_⟩
        · intro e he u hu hu_le
          by_cases hgt : t0 < u
          · exfalso
            have hpos : 0 < count e t0 t1 :=
              Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hgt, hu_le⟩⟩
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
          intro e he hne
          obtain ⟨k, rfl⟩ := (touchesZ_iff_incEdge hd x_r e).mp he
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
          have hcard1 : ((bells e_star).filter (fun v => t0 < v ∧ v ≤ t1)).card = 1 := hk₀1
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have hmem1 : u ∈ ({w} : Finset ℝ) := hw ▸ Finset.mem_filter.mpr ⟨hu, h1, h2⟩
          have hmem2 : u_star ∈ ({w} : Finset ℝ) := hw ▸ hu_mem
          rw [Finset.mem_singleton] at hmem1 hmem2; exact hmem1.trans hmem2.symm
        have he_star_touch : touchesZ e_star x_r := (touchesZ_iff_incEdge hd x_r e_star).mpr ⟨k₀, rfl⟩
        let x_next : Fin d → ℤ := if x_r = e_star.1 then tipZ e_star else e_star.1
        have hend_star : (x_r = e_star.1 ∧ x_next = tipZ e_star) ∨ (x_r = tipZ e_star ∧ x_next = e_star.1) := by
          rcases he_star_touch with h1 | h2
          · left; exact ⟨h1, by simp [x_next, h1]⟩
          · right
            have hne : x_r ≠ e_star.1 := by
              rw [h2]; intro h; have := congrFun h e_star.2; simp [tipZ] at this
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
            · have hpos : 0 < count e t0 t1 :=
                Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hle0, h2.le.trans hu_le⟩⟩
              have := he_other0 e he hee; omega
        have hrt_next : Relation.ReflTransGen stepRel (0, x₀) (u_star, x_next) := hrt_r.tail hstep_next
        have hxnext_mem : x_next ∈ cubeZ (0 : Fin d → ℤ) (R + Δ) :=
          hdisp R hRle x₀ hx₀ u_star x_next (hu_le.trans ht1_le_β) hrt_next
        have hxnext_other0 : ∀ e, touchesZ e x_next → e ≠ e_star → count e t0 t1 = 0 := by
          have hsum_next : ∑ k : Fin (2 * d), count (incEdge hd x_next k) t0 t1 ≤ 1 := h1bell x_next hxnext_box1 rFin
          obtain ⟨k₁, hk₁⟩ := (touchesZ_iff_incEdge hd x_next e_star).mp hxnext_touch
          intro e he hne
          obtain ⟨k, rfl⟩ := (touchesZ_iff_incEdge hd x_next e).mp he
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
              have hpos : 0 < count e t0 t1 :=
                Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hgt0, hule⟩⟩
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
          have hmpar : mpar (layerM hd s) = k.val % 2 := by
            simp [layerM, mpar, hmod]
          have hedge := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd hRL_strict hxr_box1 s
          dsimp only at hedge
          rcases hend_star with ⟨hx1, _⟩ | ⟨hx2, _⟩
          · have hanc_iff : isAnchor (layerM hd s) (redT (L := L) x_r) = true ↔
                ((redT (L := L) e_star.1) (mdir (layerM hd s))).val % 2 = k.val % 2 := by
              simp [isAnchor, hx1, hmpar]
            constructor
            · intro heq
              by_cases ha : isAnchor (layerM hd s) (redT (L := L) x_r) = true
              · simp only [ha, ite_true] at hedge
                rw [hedge.1] at heq
                have hdir_eq : mdir (layerM hd s) = dir_s := congrArg Prod.snd heq
                have hkdiv : k.val / 2 = dir_s.val := by rw [hmdir] at hdir_eq; exact congrArg Fin.val hdir_eq
                have hkmod : k.val % 2 = par_s := by
                  have := hanc_iff.mp ha; rw [hdir_eq] at this; exact this.symm
                omega
              · simp only [ha] at hedge
                rw [hedge.1] at heq
                have hfst := congrFun (congrArg Prod.fst heq) (mdir (layerM hd s))
                simp [prevZ, hx1] at hfst
            · intro hkm
              have hkdiv : k.val / 2 = dir_s.val := by omega
              have hkmod : k.val % 2 = par_s := by
                have : par_s < 2 := Nat.mod_lt _ (by norm_num); omega
              have hdir_eq : mdir (layerM hd s) = dir_s := Fin.ext (by rw [hmdir]; exact hkdiv)
              have ha : isAnchor (layerM hd s) (redT (L := L) x_r) = true :=
                hanc_iff.mpr (by rw [hdir_eq, hkmod])
              simp only [ha, ite_true] at hedge
              rw [hedge.1, hdir_eq, hx1]
          · have hpar_flip : ((redT (L := L) x_r) dir_s).val % 2 ≠ par_s := by
              rw [hx2, redT_tipZ]
              have h1 := zmod_add_one_val_mod_two hL ((redT (L := L) e_star.1) dir_s)
              have hstep : stepT (redT (L := L) e_star.1) dir_s dir_s = (redT (L := L) e_star.1) dir_s + 1 := by
                simp [stepT]
              rw [hstep, h1]; dsimp only [par_s]; omega
            constructor
            · intro heq
              by_cases ha : isAnchor (layerM hd s) (redT (L := L) x_r) = true
              · simp only [ha, ite_true] at hedge
                rw [hedge.1] at heq
                have hfst := congrFun (congrArg Prod.fst heq) dir_s
                rw [hx2] at hfst; simp [tipZ, dir_s] at hfst
              · simp only [ha] at hedge
                rw [hedge.1] at heq
                have hdir_eq : mdir (layerM hd s) = dir_s := congrArg Prod.snd heq
                have hkdiv : k.val / 2 = dir_s.val := by rw [hmdir] at hdir_eq; exact congrArg Fin.val hdir_eq
                have hnot : ((redT (L := L) x_r) dir_s).val % 2 ≠ k.val % 2 := by
                  intro he; apply ha; simp [isAnchor, hdir_eq, hmpar, he]
                have hkmod : k.val % 2 = par_s := by
                  have hlt1 : ((redT (L := L) x_r) dir_s).val % 2 < 2 := Nat.mod_lt _ (by norm_num)
                  have hlt2 : par_s < 2 := Nat.mod_lt _ (by norm_num)
                  have hlt3 : k.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
                  omega
                omega
            · intro hkm
              have hkdiv : k.val / 2 = dir_s.val := by omega
              have hkmod : k.val % 2 = par_s := by
                have : par_s < 2 := Nat.mod_lt _ (by norm_num); omega
              have hdir_eq : mdir (layerM hd s) = dir_s := Fin.ext (by rw [hmdir]; exact hkdiv)
              have ha : ¬ isAnchor (layerM hd s) (redT (L := L) x_r) = true := by
                intro h; simp [isAnchor, hdir_eq, hmpar, hkmod] at h; exact hpar_flip h
              simp only [ha] at hedge
              rw [hedge.1, hdir_eq, hx2, prevZ_tipZ]
        have htrace_r : ∀ m (hm : m ≤ 2 * d),
            segPerm hL hd (mkSwCfg ωe (fun _ => false)) (2 * d * r) m
              (by unfold numLayers; nlinarith) (redT (L := L) x_r) =
            if m ≤ m_star then redT (L := L) x_r else redT (L := L) x_next := by
          intro m; induction m with
          | zero => intro _; simp [segPerm]
          | succ m ihm =>
            intro hm
            rw [segPerm_succ_apply, ihm (by omega)]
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
                  · exfalso; have := congrFun (congrArg Prod.fst he_eq) e_star.2
                    rw [hx1] at this; simp [tipZ] at this
                · rw [hedge.2]; rw [hedge.1] at he_eq
                  rcases hend_star with ⟨hx1, _⟩ | ⟨hx1, hx2⟩
                  · exfalso; have := congrFun (congrArg Prod.fst he_eq) (mdir (layerM hd s_m))
                    simp [prevZ, hx1] at this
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
                        · exfalso; have := congrFun (congrArg Prod.fst h) e_star.2
                          rw [hx2] at this; simp [tipZ] at this
                        · have := hedge2.2; rw [← h] at hx1; rw [← hx1] at this
                          have hinv := congrArg (mate (layerM hd s_m)) this
                          rw [mate_invol hL] at hinv; exact hinv
                      · rw [hedge2.1] at h
                        rcases hend_star with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
                        · have := hedge2.2; have hfst := congrArg Prod.fst h
                          dsimp only at hfst; rw [hfst, ← hx1] at this
                          have hinv := congrArg (mate (layerM hd s_m)) this
                          rw [mate_invol hL] at hinv; exact hinv
                        · exfalso; have := congrFun (congrArg Prod.fst h) (mdir (layerM hd s_m))
                          simp [prevZ, hx2] at this
                    rw [hred, edgeSwOf_mate]
                  rw [hmat_eq] at h
                  have := (hlayer_edge ⟨m, by omega⟩).mp h; dsimp only at this; omega
                exact hl.2.2.2.1 (hxnext_other0 _ hl.1 hne_e)
        refine ⟨u_star, x_next, hu_le, hrt_next, hq_next, hxnext_mem, ?_⟩
        rw [hseg_split, htrace_r (2 * d) le_rfl]
        simp [show ¬ 2 * d ≤ m_star by omega]
  refine ⟨?_, hround⟩
  obtain ⟨a_N, x_N, haN, hrtN, hqN, hxN_mem, hxN_seg⟩ := hround N le_rfl
  have hNβ : (N : ℝ) * (β / (N : ℝ)) = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hN.ne')
  rw [hNβ] at haN hqN
  exact ⟨a_N, x_N, haN, hrtN, hqN, hxN_mem, by simpa [edgeTorusPerm, torusPerm, numLayers] using hxN_seg⟩

/-- Step 6–7 integral comparison: given orbit agreement up to `K₁` periods on `G_pi ∩ BadMeasᶜ`
with `μ G_piᶜ = 0`, `(μ BadMeas).toReal ≤ 2 * (δ / 5)`, and tail/killing bounds `δ / 5`,
concludes `|returnRate s₀ {0} - (1 - η)| ≤ δ`. -/
lemma clock_coupling_final_integral {d L N K₀ K₁ R_box T_sub R_sub : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hK0_le_K1 : K₀ ≤ K₁) (hRL_strict : 2 * (R_box + 2) < L) (hRbox_eq : R_box = K₁ * T_sub * R_sub)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (orbit : Ω → ℕ → (Fin d → ℤ) → (Fin d → ℤ))
    (disc : Ω → EdgeCfg d L N hd)
    (hdisc_law : ∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe)
    (hdisc_meas : ∀ ωe : EdgeCfg d L N hd, MeasurableSet {ω | disc ω = ωe})
    (Aset : ℕ → Set Ω)
    (hA_def : ∀ k ω, ω ∈ Aset k ↔ orbit ω (k + 1) 0 = 0 ∧ ∀ m, 0 < m → m < k + 1 → orbit ω m 0 ≠ 0)
    (hA_meas : ∀ k, MeasurableSet (Aset k))
    (hA_disj : Pairwise (Function.onFun Disjoint Aset))
    (free : Ω → (Fin d → ℤ) → Prop)
    (hfree_def : ∀ ω, free ω 0 ↔ ∀ k : ℕ, 0 < k → orbit ω k 0 ≠ 0)
    (hnotfree_eq : {ω | ¬ free ω 0} = ⋃ k : ℕ, Aset k)
    (hfree_meas : MeasurableSet {ω | free ω 0})
    (h1_sub_eta : 1 - (μ {ω | free ω 0}).toReal = (μ {ω | ¬ free ω 0}).toReal)
    (hK0_tail : (1 - (μ {ω | free ω 0}).toReal) - ∑ k ∈ Finset.range K₀, (μ (Aset k)).toReal ≤ δ / 5)
    (hK0q : (K₀ : ℝ) * q ≤ δ / 5)
    (hK1_pow : (1 - q) ^ K₁ ≤ δ / 5)
    (G_pi BadMeas : Set Ω)
    (hGpi_zero : μ G_piᶜ = 0)
    (hBadMeas_m : MeasurableSet BadMeas)
    (hBadMeas_prob : (μ BadMeas).toReal ≤ 2 * (δ / 5))
    (horb_agree : ∀ ω, ω ∈ G_pi → ω ∉ BadMeas → ∀ j : ℕ, j ≤ K₁ →
      orbit ω j 0 ∈ cubeZ (0 : Fin d → ℤ) (j * T_sub * R_sub) ∧
      redT (L := L) (orbit ω j 0) = ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[j]) 0) :
    |returnRate (L := L) (N := N) hL hd hN β q ⟨0, numLayers_pos hd hN⟩ {0} -
      (1 - (μ {ω | free ω 0}).toReal)| ≤ δ := by
  let η : ℝ := (μ {ω | free ω 0}).toReal
  let f_disc : Ω → ℝ := fun ω => (1 - q) ^ cycleLen (edgeTorusPerm hL hd (disc ω)) 0
  let g_ind : Ω → ℝ := fun ω => if ¬ free ω 0 then (1 : ℝ) else 0
  let TailA : Set Ω := {ω | ¬ free ω 0 ∧ ∀ k ∈ Finset.range K₀, ω ∉ Aset k}
  have hTailA_meas : MeasurableSet TailA := by
    have heq : TailA = {ω | ¬ free ω 0} \ ⋃ k ∈ Finset.range K₀, Aset k := by
      ext ω; simp [TailA]
    rw [heq]; exact hfree_meas.compl.diff (Finset.measurableSet_biUnion _ (fun k _ => hA_meas k))
  have hTailA_prob : (μ TailA).toReal ≤ δ / 5 := by
    have hdisj_sub : Disjoint TailA (⋃ k ∈ Finset.range K₀, Aset k) := by
      rw [Set.disjoint_left]; intro ω h1 h2
      rw [Set.mem_iUnion] at h2; obtain ⟨k, hk⟩ := h2
      rw [Set.mem_iUnion] at hk; obtain ⟨hkr, hka⟩ := hk
      exact h1.2 k hkr hka
    have hunion_eq : TailA ∪ (⋃ k ∈ Finset.range K₀, Aset k) = {ω | ¬ free ω 0} := by
      ext ω; simp only [Set.mem_union, TailA, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro (h | ⟨k, _, hka⟩)
        · exact h.1
        · have hmem : ω ∈ ({ω' | ¬ free ω' 0} : Set Ω) := hnotfree_eq.symm ▸ Set.mem_iUnion.mpr ⟨k, hka⟩
          exact hmem
      · intro hnf
        by_cases hex : ∃ k ∈ Finset.range K₀, ω ∈ Aset k
        · right; obtain ⟨k, hk, hka⟩ := hex; exact ⟨k, hk, hka⟩
        · left; push Not at hex; exact ⟨hnf, hex⟩
    have hsum_range : (μ (⋃ k ∈ Finset.range K₀, Aset k)).toReal =
        ∑ k ∈ Finset.range K₀, (μ (Aset k)).toReal := by
      rw [MeasureTheory.measure_biUnion_finset (fun a _ b _ h => hA_disj h) (fun k _ => hA_meas k),
        ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
    have hadd : (μ TailA).toReal + (μ (⋃ k ∈ Finset.range K₀, Aset k)).toReal = 1 - η := by
      dsimp only [η]
      rw [h1_sub_eta, ← hunion_eq, MeasureTheory.measure_union hdisj_sub
        (Finset.measurableSet_biUnion _ (fun k _ => hA_meas k)),
        ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)]
    linarith only [hadd, hsum_range, hK0_tail]
  have hpt_fg : ∀ ω : Ω, ω ∈ G_pi → |f_disc ω - g_ind ω| ≤
      (if ω ∈ BadMeas then (1 : ℝ) else 0) +
      (if ω ∈ TailA then (1 : ℝ) else 0) +
      (K₀ : ℝ) * q + (1 - q) ^ K₁ := by
    intro ω hωpi
    have h1q0 : 0 ≤ 1 - q := by linarith only [hq1]
    have h1q1 : 1 - q ≤ 1 := by linarith only [hq0]
    have hf01 : 0 ≤ f_disc ω ∧ f_disc ω ≤ 1 :=
      ⟨pow_nonneg h1q0 _, pow_le_one₀ h1q0 h1q1⟩
    have hg01 : 0 ≤ g_ind ω ∧ g_ind ω ≤ 1 := by
      unfold g_ind; split_ifs <;> constructor <;> norm_num
    have hdiff1 : |f_disc ω - g_ind ω| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hf01.1, hf01.2, hg01.1, hg01.2]
    have hnn1 : 0 ≤ (if ω ∈ BadMeas then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ (if ω ∈ TailA then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn3 : 0 ≤ (K₀ : ℝ) * q := by positivity
    have hnn4 : 0 ≤ (1 - q) ^ K₁ := pow_nonneg h1q0 _
    by_cases hbad : ω ∈ BadMeas
    · simp only [hbad, ite_true]; linarith only [hdiff1, hnn2, hnn3, hnn4]
    · by_cases htail : ω ∈ TailA
      · simp only [htail, ite_true]; linarith only [hdiff1, hnn1, hnn3, hnn4]
      · by_cases hnf : ¬ free ω 0
        · have hex : ∃ k ∈ Finset.range K₀, ω ∈ Aset k := by
            by_contra h; push Not at h; exact htail ⟨hnf, h⟩
          obtain ⟨k, hk_lt, hkA_mem⟩ := hex
          have hkA := (hA_def k ω).mp hkA_mem
          rw [Finset.mem_range] at hk_lt
          have hcyc_eq : cycleLen (edgeTorusPerm hL hd (disc ω)) 0 = k + 1 := by
            obtain ⟨hℓpos, _, hℓeq, hℓmin⟩ := cycleLen_spec (edgeTorusPerm hL hd (disc ω)) 0
            apply le_antisymm
            · apply hℓmin (k + 1) (by omega)
              have hag := (horb_agree ω hωpi hbad (k + 1) (by omega)).2
              rw [hkA.1] at hag; rw [← hag]; ext i; simp [redT]
            · by_contra hlt; push Not at hlt
              have hmem := (horb_agree ω hωpi hbad (cycleLen (edgeTorusPerm hL hd (disc ω)) 0) (by omega)).1
              have hag := (horb_agree ω hωpi hbad (cycleLen (edgeTorusPerm hL hd (disc ω)) 0) (by omega)).2
              rw [hℓeq] at hag
              have hbox_mem : orbit ω (cycleLen (edgeTorusPerm hL hd (disc ω)) 0) 0 ∈ cubeZ (0 : Fin d → ℤ) R_box := by
                rw [mem_cubeZ_zero_iff] at hmem ⊢; intro j; have ⟨h1, h2⟩ := hmem j
                have hle_box : cycleLen (edgeTorusPerm hL hd (disc ω)) 0 * T_sub * R_sub ≤ R_box := by
                  rw [hRbox_eq]; exact Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub (by omega))
                omega
              have h0_box : (0 : Fin d → ℤ) ∈ cubeZ (0 : Fin d → ℤ) R_box := by rw [mem_cubeZ_zero_iff]; intro _; simp
              have h0_red : redT (L := L) (0 : Fin d → ℤ) = 0 := by ext i; simp [redT]
              have heq0 := redT_inj_on_cubeZ (show 2 * R_box < L by omega) hbox_mem h0_box (hag.trans h0_red.symm)
              exact hkA.2 _ hℓpos hlt heq0
          have hg1 : g_ind ω = 1 := by simp [g_ind, hnf]
          have hf_eq : f_disc ω = (1 - q) ^ (k + 1) := by simp [f_disc, hcyc_eq]
          have hbern : 1 - (1 - q) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * q := by
            have aux : ∀ m : ℕ, 1 - (1 - q) ^ m ≤ (m : ℝ) * q := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                push_cast; rw [pow_succ]
                have hpm := pow_le_one₀ h1q0 h1q1 (n := m)
                nlinarith only [ihm, hpm, hq0]
            exact aux (k + 1)
          have hle_K0 : ((k + 1 : ℕ) : ℝ) * q ≤ (K₀ : ℝ) * q :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ K₀ by omega)) hq0.le
          rw [hf_eq, hg1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ h1q0 h1q1))]
          linarith only [hbern, hle_K0, hnn1, hnn2, hnn4]
        · have hfree : free ω 0 := not_not.mp hnf
          have hfree' := (hfree_def ω).mp hfree
          have hcyc_gt : K₁ ≤ cycleLen (edgeTorusPerm hL hd (disc ω)) 0 := by
            by_contra hlt; push Not at hlt
            obtain ⟨hℓpos, _, hℓeq, _⟩ := cycleLen_spec (edgeTorusPerm hL hd (disc ω)) 0
            have hmem := (horb_agree ω hωpi hbad (cycleLen (edgeTorusPerm hL hd (disc ω)) 0) (by omega)).1
            have hag := (horb_agree ω hωpi hbad (cycleLen (edgeTorusPerm hL hd (disc ω)) 0) (by omega)).2
            rw [hℓeq] at hag
            have hbox_mem : orbit ω (cycleLen (edgeTorusPerm hL hd (disc ω)) 0) 0 ∈ cubeZ (0 : Fin d → ℤ) R_box := by
              rw [mem_cubeZ_zero_iff] at hmem ⊢; intro j; have ⟨h1, h2⟩ := hmem j
              have hle_box : cycleLen (edgeTorusPerm hL hd (disc ω)) 0 * T_sub * R_sub ≤ R_box := by
                rw [hRbox_eq]; exact Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub (by omega))
              omega
            have h0_box : (0 : Fin d → ℤ) ∈ cubeZ (0 : Fin d → ℤ) R_box := by rw [mem_cubeZ_zero_iff]; intro _; simp
            have h0_red : redT (L := L) (0 : Fin d → ℤ) = 0 := by ext i; simp [redT]
            have heq0 := redT_inj_on_cubeZ (show 2 * R_box < L by omega) hbox_mem h0_box (hag.trans h0_red.symm)
            exact hfree' _ hℓpos heq0
          have hg0 : g_ind ω = 0 := by simp [g_ind, hfree]
          have hpow_le : f_disc ω ≤ (1 - q) ^ K₁ :=
            pow_le_pow_of_le_one h1q0 h1q1 hcyc_gt
          rw [hg0, sub_zero, abs_of_nonneg hf01.1]
          linarith only [hpow_le, hnn1, hnn2, hnn3]
  have hint_sum_aux : ∀ (s : Finset (EdgeCfg d L N hd)) (F : EdgeCfg d L N hd → Ω → ℝ),
      (∀ a ∈ s, MeasureTheory.Integrable (F a) μ) →
      MeasureTheory.Integrable (fun ω => ∑ a ∈ s, F a ω) μ ∧
      (∫ ω, (∑ a ∈ s, F a ω) ∂μ) = ∑ a ∈ s, ∫ ω, F a ω ∂μ := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      intro hF
      have ha_i : MeasureTheory.Integrable (F a) μ := hF a (Finset.mem_insert_self a s)
      have hs_i := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
      have heq : (fun ω => ∑ b ∈ insert a s, F b ω) = fun ω => F a ω + ∑ b ∈ s, F b ω := by
        funext ω; exact Finset.sum_insert ha
      rw [heq]
      refine ⟨ha_i.add hs_i.1, ?_⟩
      rw [MeasureTheory.integral_add ha_i hs_i.1, hs_i.2, Finset.sum_insert ha]
  have hret_int : returnRate (L := L) (N := N) hL hd hN β q ⟨0, numLayers_pos hd hN⟩ {0} =
      ∫ ω, f_disc ω ∂μ := by
    rw [returnRate_singleton_eq_cycle_exp]
    have hsplit_f : ∀ ω : Ω, f_disc ω =
        ∑ ωe : EdgeCfg d L N hd, Set.indicator {ω' | disc ω' = ωe}
          (fun _ => (1 - q) ^ cycleLen (edgeTorusPerm hL hd ωe) 0) ω := by
      intro ω
      rw [Finset.sum_eq_single (disc ω)]
      · simp [Set.indicator, f_disc]
      · intro ωe _ hne; simp [Set.indicator, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit_f]
    rw [(hint_sum_aux Finset.univ _ (fun ωe _ =>
      (MeasureTheory.integrable_const _).indicator (hdisc_meas ωe))).2]
    apply Finset.sum_congr rfl; intro ωe _
    rw [MeasureTheory.integral_indicator_const _ (hdisc_meas ωe), smul_eq_mul,
      MeasureTheory.Measure.real_def, hdisc_law ωe]
  have hnf_meas : MeasurableSet {ω | ¬ free ω 0} := hfree_meas.compl
  have hg_int : 1 - η = ∫ ω, g_ind ω ∂μ := by
    dsimp only [η]; rw [h1_sub_eta]
    have heq : g_ind = Set.indicator {ω | ¬ free ω 0} (fun _ => (1 : ℝ)) := by
      funext ω; simp [g_ind, Set.indicator]
    rw [heq, MeasureTheory.integral_indicator_const _ hnf_meas, smul_eq_mul, mul_one,
      MeasureTheory.Measure.real_def]
  have hf_intble : MeasureTheory.Integrable f_disc μ := by
    have hsplit_f : f_disc = fun ω => ∑ ωe : EdgeCfg d L N hd, Set.indicator {ω' | disc ω' = ωe}
        (fun _ => (1 - q) ^ cycleLen (edgeTorusPerm hL hd ωe) 0) ω := by
      funext ω; rw [Finset.sum_eq_single (disc ω)]
      · simp [Set.indicator, f_disc]
      · intro ωe _ hne; simp [Set.indicator, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit_f]
    exact (hint_sum_aux Finset.univ _ (fun ωe _ =>
      (MeasureTheory.integrable_const _).indicator (hdisc_meas ωe))).1
  have hg_intble : MeasureTheory.Integrable g_ind μ := by
    have heq : g_ind = Set.indicator {ω | ¬ free ω 0} (fun _ => (1 : ℝ)) := by
      funext ω; simp [g_ind, Set.indicator]
    rw [heq]; exact (MeasureTheory.integrable_const _).indicator hnf_meas
  let rhsFn : Ω → ℝ := fun ω =>
    Set.indicator BadMeas (fun _ => (1 : ℝ)) ω +
    Set.indicator TailA (fun _ => (1 : ℝ)) ω +
    ((K₀ : ℝ) * q + (1 - q) ^ K₁)
  have hf1_i : MeasureTheory.Integrable (Set.indicator BadMeas (fun _ => (1 : ℝ))) μ :=
    (MeasureTheory.integrable_const _).indicator hBadMeas_m
  have hf2_i : MeasureTheory.Integrable (Set.indicator TailA (fun _ => (1 : ℝ))) μ :=
    (MeasureTheory.integrable_const _).indicator hTailA_meas
  have hf3_i : MeasureTheory.Integrable (fun _ : Ω => (K₀ : ℝ) * q + (1 - q) ^ K₁) μ :=
    MeasureTheory.integrable_const _
  have hrhs_intble : MeasureTheory.Integrable rhsFn μ := (hf1_i.add hf2_i).add hf3_i
  have hae_le : (fun ω => |f_disc ω - g_ind ω|) ≤ᵐ[μ] rhsFn := by
    have hGpi_ae : ∀ᵐ ω ∂μ, ω ∈ G_pi := by
      rw [MeasureTheory.ae_iff]; exact hGpi_zero
    filter_upwards [hGpi_ae] with ω hωpi
    have h1 := hpt_fg ω hωpi
    have hind1 : (if ω ∈ BadMeas then (1 : ℝ) else 0) = Set.indicator BadMeas (fun _ => (1 : ℝ)) ω := by
      rw [Set.indicator_apply]
    have hind2 : (if ω ∈ TailA then (1 : ℝ) else 0) = Set.indicator TailA (fun _ => (1 : ℝ)) ω := by
      rw [Set.indicator_apply]
    dsimp only [rhsFn]
    rw [← hind1, ← hind2]; linarith only [h1]
  have hrhs_int : ∫ ω, rhsFn ω ∂μ = (μ BadMeas).toReal + (μ TailA).toReal + ((K₀ : ℝ) * q + (1 - q) ^ K₁) := by
    have h12 : MeasureTheory.Integrable
        (fun ω => Set.indicator BadMeas (fun _ => (1 : ℝ)) ω + Set.indicator TailA (fun _ => (1 : ℝ)) ω) μ :=
      hf1_i.add hf2_i
    dsimp only [rhsFn]
    rw [MeasureTheory.integral_add h12 hf3_i,
        MeasureTheory.integral_add hf1_i hf2_i,
        MeasureTheory.integral_indicator_const _ hBadMeas_m,
        MeasureTheory.integral_indicator_const _ hTailA_meas,
        MeasureTheory.integral_const]
    simp [MeasureTheory.Measure.real_def]
  change |returnRate (L := L) (N := N) hL hd hN β q ⟨0, numLayers_pos hd hN⟩ {0} - (1 - η)| ≤ δ
  rw [hret_int, hg_int, ← MeasureTheory.integral_sub hf_intble hg_intble]
  calc |∫ ω, (f_disc ω - g_ind ω) ∂μ|
      ≤ ∫ ω, |f_disc ω - g_ind ω| ∂μ := by
        simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (f_disc - g_ind)
    _ ≤ ∫ ω, rhsFn ω ∂μ :=
        MeasureTheory.integral_mono_ae (hf_intble.sub hg_intble).abs hrhs_intble hae_le
    _ = (μ BadMeas).toReal + (μ TailA).toReal + ((K₀ : ℝ) * q + (1 - q) ^ K₁) := hrhs_int
    _ ≤ 2 * (δ / 5) + δ / 5 + (δ / 5 + δ / 5) := by linarith only [hBadMeas_prob, hTailA_prob, hK0q, hK1_pow]
    _ = δ := by ring

/-- Exact clock discretization coupling between `(Ω, μ, bells, π)` and `returnRate hL hd hN β q ⟨0, _⟩ {0}`:
for any `δ > 0` and `q_max ∈ (0, 1)`, there exist `q ∈ (0, q_max]` and `L_coup ≥ 100` such that
for every even `L ≥ L_coup` there exists `N_coup ≥ 1` such that for all `N ≥ N_coup`,
`|returnRate hL hd hN β q ⟨0, _⟩ {0} - (1 - η)| ≤ δ`. -/
theorem exists_clock_coupling_params {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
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
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    {δ q_max : ℝ} (hδ : 0 < δ) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    let free := fun ω (x : Fin d → ℤ) => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
    let η := (μ {ω | free ω 0}).toReal
    ∃ (q L_coup : ℝ), 0 < q ∧ q ≤ q_max ∧ 100 ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            |returnRate (L := L) (N := N) hL hd hN β q ⟨0, numLayers_pos hd hN⟩ {0} - (1 - η)| ≤ δ := by
  intro orbit free η
  let X := Fin d → ℤ
  let E := X × Fin d
  let count : E → ℝ → ℝ → Ω → ℕ := fun e s t ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
  let step : Ω → (ℝ × X) → (ℝ × X) → Prop := fun ω p r =>
    p.1 < r.1 ∧
    (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
  -- Step 1: Measurability of `orbit ω k 0`, `A_k`, and `free ω 0`, plus `1 - η = ∑' k, μ.real (A_{k+1})`:
  have horb_m : ∀ k : ℕ, Measurable (fun ω => orbit ω k 0) := by
    intro k; induction k with
    | zero => exact measurable_const
    | succ k ih =>
      intro S hS
      have heq : (fun ω => orbit ω (k + 1) 0) ⁻¹' S =
          ⋃ x : X, ((fun ω => orbit ω k 0) ⁻¹' {x} ∩ (fun ω => π β ω x) ⁻¹' S) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · intro h; refine ⟨orbit ω k 0, rfl, ?_⟩
          simpa [orbit, Function.iterate_succ_apply'] using h
        · rintro ⟨x, hx, hπ⟩
          simpa [orbit, Function.iterate_succ_apply', hx] using hπ
      rw [heq]
      exact MeasurableSet.iUnion (fun x => (ih (MeasurableSet.singleton x)).inter (hπm β x hS))
  let Aset : ℕ → Set Ω := fun k => {ω | orbit ω (k + 1) 0 = 0 ∧ ∀ m, 0 < m → m < k + 1 → orbit ω m 0 ≠ 0}
  have hA_meas : ∀ k : ℕ, MeasurableSet (Aset k) := by
    intro k
    have heq : Aset k = ((fun ω => orbit ω (k + 1) 0) ⁻¹' {0}) ∩
        ⋂ m ∈ Finset.Icc 1 k, ((fun ω => orbit ω m 0) ⁻¹' {0})ᶜ := by
      ext ω; simp only [Aset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm => h2 m hm.1 (by omega)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm1 hm2 => h2 m ⟨hm1, by omega⟩⟩
    rw [heq]
    exact (horb_m (k + 1) (MeasurableSet.singleton 0)).inter
      (Finset.measurableSet_biInter _ (fun m _ => (horb_m m (MeasurableSet.singleton 0)).compl))
  have hA_disj : Pairwise (Function.onFun Disjoint Aset) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hb.2 (a + 1) (by omega) (by omega) ha.1
    · exact ha.2 (b + 1) (by omega) (by omega) hb.1
  have hnotfree_eq : {ω | ¬ free ω 0} = ⋃ k : ℕ, Aset k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, free, not_forall, not_not]
    constructor
    · intro hex
      have hex' : ∃ k : ℕ, orbit ω (k + 1) 0 = 0 := by
        obtain ⟨k, hk0, hkeq⟩ := hex; exact ⟨k - 1, by rwa [show k - 1 + 1 = k by omega]⟩
      let k₀ := Nat.find hex'
      refine ⟨k₀, Nat.find_spec hex', fun m hm1 hm2 => ?_⟩
      intro heq
      have := Nat.find_min hex' (show m - 1 < k₀ by omega)
      exact this (by rwa [show m - 1 + 1 = m by omega])
    · rintro ⟨k, h1, _⟩; exact ⟨k + 1, by omega, h1⟩
  have hfree_meas : MeasurableSet {ω | free ω 0} := by
    have heq : {ω | free ω 0} = (⋃ k : ℕ, Aset k)ᶜ := by rw [← hnotfree_eq]; ext ω; simp
    rw [heq]; exact (MeasurableSet.iUnion hA_meas).compl
  have h1_sub_eta : 1 - η = (μ {ω | ¬ free ω 0}).toReal := by
    have h1 : μ {ω | free ω 0} + μ {ω | ¬ free ω 0} = 1 := by
      have heq : {ω | ¬ free ω 0} = {ω | free ω 0}ᶜ := rfl
      rw [heq, MeasureTheory.measure_add_measure_compl hfree_meas, MeasureTheory.measure_univ]
    have h2 : (μ {ω | free ω 0}).toReal + (μ {ω | ¬ free ω 0}).toReal = 1 := by
      rw [← ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _), h1]
      simp
    linarith [h2]
  have htsum_A : HasSum (fun k : ℕ => (μ (Aset k)).toReal) (1 - η) := by
    rw [h1_sub_eta, hnotfree_eq, MeasureTheory.measure_iUnion hA_disj hA_meas]
    have hne : (∑' k : ℕ, μ (Aset k)) ≠ ⊤ := by
      rw [← MeasureTheory.measure_iUnion hA_disj hA_meas]; exact MeasureTheory.measure_ne_top μ _
    rw [ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top μ _)]
    exact ENNReal.hasSum_toReal hne
  -- Step 2: Choose `K₀`, then `q`, then `K₁`, then `R_sub`!
  have hK0_ex : ∃ K₀ : ℕ, (1 - η) - ∑ k ∈ Finset.range K₀, (μ (Aset k)).toReal ≤ δ / 5 := by
    have htend := htsum_A.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨K₀, hK₀⟩ := htend (δ / 5) (by linarith)
    refine ⟨K₀, ?_⟩
    have h := hK₀ K₀ le_rfl
    rw [Real.dist_eq, abs_lt] at h
    linarith
  obtain ⟨K₀, hK0_tail⟩ := hK0_ex
  let q : ℝ := min q_max (δ / (5 * ((K₀ : ℝ) + 1)))
  have hq0 : 0 < q := lt_min hq_max0 (by positivity)
  have hq_le_max : q ≤ q_max := min_le_left _ _
  have hq1 : q < 1 := lt_of_le_of_lt hq_le_max hq_max1
  have hK0q : (K₀ : ℝ) * q ≤ δ / 5 := by
    have hq_le2 : q ≤ δ / (5 * ((K₀ : ℝ) + 1)) := min_le_right _ _
    have hden : (0 : ℝ) < 5 * ((K₀ : ℝ) + 1) := by positivity
    have hmul := (le_div_iff₀ hden).mp hq_le2
    nlinarith [hq0]
  have hK1_ex : ∃ K₁ : ℕ, K₀ ≤ K₁ ∧ (1 - q) ^ K₁ ≤ δ / 5 := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - q by linarith) (show 1 - q < 1 by linarith)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M, hM⟩ := htend (δ / 5) (by linarith)
    refine ⟨max K₀ M, le_max_left _ _, ?_⟩
    have h := hM (max K₀ M) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h
    exact h.le
  obtain ⟨K₁, hK0_le_K1, hK1_pow⟩ := hK1_ex
  let T_sub : ℕ := max 1 (Nat.ceil (8 * (d : ℝ) * β))
  have hTsub_pos : 0 < T_sub := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h_sub : ℝ := β / (T_sub : ℝ)
  have hhsub_pos : 0 < h_sub := div_pos hβ (Nat.cast_pos.mpr hTsub_pos)
  have hhsub_le : h_sub ≤ 1 / (8 * (d : ℝ)) := by
    have hTge : 8 * (d : ℝ) * β ≤ (T_sub : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [T_sub]; exact_mod_cast le_max_right 1 (Nat.ceil (8 * (d : ℝ) * β)))
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hTsub_pos) (by positivity)]
    nlinarith
  -- Choose `R_sub ≥ 1` so `T_sub * (2 * (K₁ * T_sub * R_sub) + 1)^d * (1/4)^R_sub ≤ δ / 5`:
  have hRsub_ex : ∃ R_sub : ℕ, 1 ≤ R_sub ∧
      (T_sub : ℝ) * ((2 * (K₁ * T_sub * R_sub) + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub ≤ δ / 5 := by
    -- Elementary bound: `(1/4)^R = (1/2)^R * (1/2)^R`, and `(a * R + 1)^d ≤ (a + 1)^d * R^d`,
    -- while `R^d / 2^R → 0` (since `2^R = (1+1)^R ≥ ...` or `tendsto_pow_const_div_const_pow_of_one_lt`)!
    have htend : Filter.Tendsto (fun R : ℕ => ((R : ℝ) ^ d) / (4 : ℝ) ^ R) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 4)
    let C_rad : ℝ := (T_sub : ℝ) * (2 * (K₁ : ℝ) * (T_sub : ℝ) + 1) ^ d
    have hCrad_pos : 0 < C_rad := by positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨R₀, hR₀⟩ := htend ((δ / 5) / C_rad) (by positivity)
    let R_sub := max 1 R₀
    refine ⟨R_sub, le_max_left _ _, ?_⟩
    have hR1 : (1 : ℝ) ≤ (R_sub : ℝ) := by exact_mod_cast le_max_left 1 R₀
    have hrad : ((2 * (K₁ * T_sub * R_sub) + 1 : ℕ) : ℝ) ≤ (2 * (K₁ : ℝ) * (T_sub : ℝ) + 1) * (R_sub : ℝ) := by
      push_cast; nlinarith
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad d
    rw [mul_pow] at hpow
    have hR_t := hR₀ R_sub (le_max_right 1 R₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR_t
    have hdiv_eq : ((R_sub : ℝ) ^ d) * (1 / 4 : ℝ) ^ R_sub = ((R_sub : ℝ) ^ d) / (4 : ℝ) ^ R_sub := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    calc (T_sub : ℝ) * ((2 * (K₁ * T_sub * R_sub) + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub
        ≤ (T_sub : ℝ) * ((2 * (K₁ : ℝ) * (T_sub : ℝ) + 1) ^ d * (R_sub : ℝ) ^ d) * (1 / 4 : ℝ) ^ R_sub :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (by positivity)
      _ = C_rad * (((R_sub : ℝ) ^ d) / (4 : ℝ) ^ R_sub) := by rw [← hdiv_eq]; unfold C_rad; ring
      _ ≤ C_rad * ((δ / 5) / C_rad) := mul_le_mul_of_nonneg_left hR_t.le hCrad_pos.le
      _ = δ / 5 := mul_div_cancel₀ _ hCrad_pos.ne'
  obtain ⟨R_sub, hRsub1, hDisp_err⟩ := hRsub_ex
  let R_box : ℕ := K₁ * T_sub * R_sub
  let L_coup : ℝ := max 100 ((2 * (R_box + 3) : ℕ) : ℝ)
  refine ⟨q, L_coup, hq0, hq_le_max, le_max_left _ _, ?_⟩
  intro L _ hL hL_ge
  have hRL_strict : 2 * (R_box + 2) < L := by
    have h1 : ((2 * (R_box + 3) : ℕ) : ℝ) ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge
    have h2 : 2 * (R_box + 3) ≤ L := by exact_mod_cast h1
    omega
  let N_coup : ℝ := max 1 (5 * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / δ)
  refine ⟨N_coup, le_max_left _ _, ?_⟩
  intro N hN hN_ge
  have h1bell_err : ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / (N : ℝ) ≤ δ / 5 := by
    have hN1 : 5 * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / δ ≤ (N : ℝ) :=
      (le_max_right _ _).trans hN_ge
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have hmul := (div_le_iff₀ hδ).mp hN1
    linarith
  -- Step 3: Define discretization map `disc : Ω → EdgeCfg d L N hd` and verify its exact law `edgeMass β`!
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  let disc : Ω → EdgeCfg d L N hd := fun ω e => decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω)
  have hdisc_law : ∀ ωe : EdgeCfg d L N hd, (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe := by
    intro ωe
    have hset : {ω | disc ω = ωe} =
        {ω | ∀ e ∈ (Finset.univ : Finset (EdgeSw d L N hd)),
          (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) ↔ ωe e = true} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_implies, disc]
      constructor
      · intro h e; rw [← h]; simp
      · intro h; funext e; have he := h e; cases hω : ωe e <;> simp_all
    rw [hset]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hstep_pos : 0 < β / (N : ℝ) := div_pos hβ hNpos
    have hlaw := prob_count_bool_eq_prod μ bells hcount_m hcount_law
      (Finset.univ : Finset (EdgeSw d L N hd)) edgeOfSw sliceA sliceB (β / (N : ℝ))
      (fun e _ => by
        have hr_lt := roundOf_lt hd e.1.1
        refine ⟨by dsimp only [sliceA]; positivity, ?_, ?_, ?_⟩
        · dsimp only [sliceA, sliceB]; push_cast; nlinarith
        · dsimp only [sliceB]
          have hr1 : ((roundOf e.1.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr_lt
          calc ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
              ≤ (N : ℝ) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hr1 hstep_pos.le
            _ = β := mul_div_cancel₀ β hNpos.ne'
        · dsimp only [sliceA, sliceB]; push_cast; ring)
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
  have hdisc_meas : ∀ ωe : EdgeCfg d L N hd, MeasurableSet {ω | disc ω = ωe} := by
    intro ωe
    have hset : {ω | disc ω = ωe} =
        ⋂ e : EdgeSw d L N hd, {ω | decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) = ωe e} := by
      ext ω; simp [disc, funext_iff]
    rw [hset]
    refine MeasurableSet.iInter (fun e => ?_)
    cases h : ωe e
    · have heq : {ω | decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) = false} =
          (count (edgeOfSw e) (sliceA e) (sliceB e)) ⁻¹' {0} := by ext ω; simp
      rw [heq]; exact (hcount_m _ _ _) (MeasurableSet.singleton 0)
    · have heq : {ω | decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) = true} =
          ((count (edgeOfSw e) (sliceA e) (sliceB e)) ⁻¹' {0})ᶜ := by ext ω; simp [Nat.pos_iff_ne_zero]
      rw [heq]; exact ((hcount_m _ _ _) (MeasurableSet.singleton 0)).compl
  -- Step 4: Define the three good events `G_π`, `G_disp`, `G_1bell` and bound their complement measures!
  let G_pi : Set Ω := {ω | ∀ x y, π β ω x = y ↔
    (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (step ω) (0, x) (a, y) ∧
      ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a)}
  have hGpi_zero : μ G_piᶜ = 0 := hπdef β hβ.le le_rfl
  let BadPath : Fin T_sub → X → (Fin R_sub → Fin d × Bool) → Set Ω := fun t x₀ dirs =>
    if Function.Injective (pathOf x₀ dirs) then
      {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x₀ dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
    else ∅
  let BadDisp : Set Ω := ⋃ t : Fin T_sub, ⋃ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
    ⋃ dirs : Fin R_sub → Fin d × Bool, BadPath t x₀ dirs
  have hBadDisp_meas : MeasurableSet BadDisp := by
    refine MeasurableSet.iUnion (fun t => Finset.measurableSet_biUnion _ (fun x₀ _ =>
      MeasurableSet.iUnion (fun dirs => ?_)))
    dsimp only [BadPath]; split_ifs
    · have heq : {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x₀ dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω} =
          ⋂ i : Fin R_sub, ((count (pathEdge x₀ dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub)) ⁻¹' {0})ᶜ := by
        ext ω; simp [Nat.pos_iff_ne_zero]
      rw [heq]; exact MeasurableSet.iInter (fun i => ((hcount_m _ _ _) (MeasurableSet.singleton 0)).compl)
    · exact MeasurableSet.empty
  have hBadDisp_prob : (μ BadDisp).toReal ≤ δ / 5 := by
    have hBadPath_le : ∀ (t : Fin T_sub) (x₀ : X) (dirs : Fin R_sub → Fin d × Bool),
        (μ (BadPath t x₀ dirs)).toReal ≤ (1 / (8 * (d : ℝ))) ^ R_sub := by
      intro t x₀ dirs
      dsimp only [BadPath]
      split_ifs with hinj
      · have hset : {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x₀ dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω} =
            {ω | ∀ i ∈ (Finset.univ : Finset (Fin R_sub)),
              (0 < count (pathEdge x₀ dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω) ↔ (fun _ => true) i = true} := by
          ext ω; simp
        rw [hset]
        have hlaw := prob_count_bool_eq_prod μ bells hcount_m hcount_law
          (Finset.univ : Finset (Fin R_sub)) (pathEdge x₀ dirs)
          (fun _ => (t.val : ℝ) * h_sub) (fun _ => ((t.val + 1 : ℕ) : ℝ) * h_sub) h_sub
          (fun _ _ => by
            refine ⟨by positivity, ?_, ?_, ?_⟩
            · push_cast; nlinarith
            · have ht1 : ((t.val + 1 : ℕ) : ℝ) ≤ (T_sub : ℝ) := by exact_mod_cast t.isLt
              calc ((t.val + 1 : ℕ) : ℝ) * h_sub ≤ (T_sub : ℝ) * h_sub := mul_le_mul_of_nonneg_right ht1 hhsub_pos.le
                _ = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hTsub_pos.ne')
            · push_cast; ring)
          (fun i _ j _ hne heq => False.elim (hne (pathEdge_injective_of_pathOf_injective x₀ dirs hinj heq)))
          (fun _ => true)
        rw [hlaw]; simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h1 : 1 - Real.exp (-h_sub) ≤ h_sub := by
          have := Real.add_one_le_exp (-h_sub); linarith
        have h0 : 0 ≤ 1 - Real.exp (-h_sub) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        exact pow_le_pow_left₀ h0 (h1.trans hhsub_le) R_sub
      · simp
    -- Union bound via ENNReal → toReal:
    have hmu_le : μ BadDisp ≤ ∑ t : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
        ∑ dirs : Fin R_sub → Fin d × Bool, μ (BadPath t x₀ dirs) := by
      refine (MeasureTheory.measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum (fun t _ => ?_))
      refine (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun x₀ _ => ?_))
      exact MeasureTheory.measure_iUnion_fintype_le μ _
    have htoReal : (μ BadDisp).toReal ≤ ∑ t : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
        ∑ dirs : Fin R_sub → Fin d × Bool, (μ (BadPath t x₀ dirs)).toReal := by
      have hfin : (∑ t : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
          ∑ dirs : Fin R_sub → Fin d × Bool, μ (BadPath t x₀ dirs)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ =>
          ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _)))
      have h1 := ENNReal.toReal_mono hfin hmu_le
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ =>
        ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _)))] at h1
      refine h1.trans (Finset.sum_le_sum (fun t _ => ?_))
      rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top μ _))]
      refine Finset.sum_le_sum (fun x₀ _ => ?_)
      rw [ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _)]
    refine htoReal.trans ?_
    calc ∑ t : Fin T_sub, ∑ x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
            ∑ dirs : Fin R_sub → Fin d × Bool, (μ (BadPath t x₀ dirs)).toReal
        ≤ ∑ _t : Fin T_sub, ∑ _x₀ ∈ cubeZ (0 : Fin d → ℤ) R_box,
            ∑ _dirs : Fin R_sub → Fin d × Bool, (1 / (8 * (d : ℝ))) ^ R_sub :=
          Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun x₀ _ =>
            Finset.sum_le_sum (fun dirs _ => hBadPath_le t x₀ dirs)))
      _ = (T_sub : ℝ) * ((2 * R_box + 1 : ℕ) : ℝ) ^ d *
            (((2 * d : ℕ) : ℝ) ^ R_sub * (1 / (8 * (d : ℝ))) ^ R_sub) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_bool, card_cubeZ, nsmul_eq_mul]
          push_cast; ring
      _ = (T_sub : ℝ) * ((2 * R_box + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub := by
          congr 1; rw [← mul_pow]; congr 1
          have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
          push_cast; field_simp; ring
      _ ≤ δ / 5 := hDisp_err
  -- Now `Bad1Bell`:
  let BadSlice : X → Fin N → Set Ω := fun x r =>
    {ω | ¬ ((∑ k : Fin (2 * d), count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ)))
      (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω) ≤ 1)}
  let Bad1Bell : Set Ω := ⋃ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ⋃ r : Fin N, BadSlice x r
  have hSlice_all : ∀ x r, MeasurableSet (BadSlice x r) ∧
      (μ (BadSlice x r)).toReal ≤ 4 * (d : ℝ) ^ 2 * (β / (N : ℝ)) ^ 2 := by
    intro x r
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hstep_pos : 0 < β / (N : ℝ) := div_pos hβ hNpos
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
    have h := badSlice_prob_le hd Ω μ bells hcount_m hcount_law x hab_r
    rw [hba] at h; exact h
  have hBadSlice_meas : ∀ x r, MeasurableSet (BadSlice x r) := fun x r => (hSlice_all x r).1
  have hBad1Bell_meas : MeasurableSet Bad1Bell :=
    Finset.measurableSet_biUnion _ (fun x _ => MeasurableSet.iUnion (fun r => hBadSlice_meas x r))
  have hBad1Bell_prob : (μ Bad1Bell).toReal ≤ δ / 5 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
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
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun r _ => (hSlice_all x r).2))
      _ = ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_cubeZ, nsmul_eq_mul]
          have h23 : 2 * (R_box + 1) + 1 = 2 * R_box + 3 := by omega
          rw [h23]; have hNne := hNpos.ne'; push_cast; field_simp
      _ ≤ δ / 5 := h1bell_err
  -- Step 5: Deterministic displacement + exact period agreement on `G_all := G_pi ∩ BadDispᶜ ∩ Bad1Bellᶜ`!
  let G_all : Set Ω := G_pi ∩ BadDispᶜ ∩ Bad1Bellᶜ
  have hdisp_det : ∀ ω ∈ BadDispᶜ, ∀ (R : ℕ), R + T_sub * R_sub ≤ R_box →
      ∀ x₀ ∈ cubeZ (0 : Fin d → ℤ) R, ∀ (a : ℝ) (y : X),
        a ≤ β → Relation.ReflTransGen (step ω) (0, x₀) (a, y) →
        y ∈ cubeZ (0 : Fin d → ℤ) (R + T_sub * R_sub) := by
    intro ω hω R hRle x₀ hx₀ a y haβ hrt
    refine det_displacement_bound hβ hTsub_pos hRsub1 (fun e => bells e ω) ?_ hRle hx₀ haβ hrt
    intro t z₀ hz₀ dirs hinj hact
    apply hω
    refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨z₀, Set.mem_iUnion.mpr ⟨hz₀,
      Set.mem_iUnion.mpr ⟨dirs, ?_⟩⟩⟩⟩
    simp only [BadPath, hinj, ite_true]; exact hact
  have hstep_agree : ∀ ω ∈ G_all, ∀ (R : ℕ), R + T_sub * R_sub ≤ R_box →
      ∀ x₀ ∈ cubeZ (0 : Fin d → ℤ) R,
        π β ω x₀ ∈ cubeZ (0 : Fin d → ℤ) (R + T_sub * R_sub) ∧
        redT (L := L) (π β ω x₀) = edgeTorusPerm hL hd (disc ω) (redT (L := L) x₀) := by
    intro ω hω R hRle x₀ hx₀
    have hGpi : ω ∈ G_pi := hω.1.1
    have hndisp : ω ∈ BadDispᶜ := hω.1.2
    have hn1b : ω ∈ Bad1Bellᶜ := hω.2
    have h1bell : ∀ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∀ r : Fin N,
        (∑ k : Fin (2 * d), ((bells (incEdge hd x k) ω).filter
          (fun u => (r.val : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card) ≤ 1 := by
      intro x hx r
      by_contra hnot
      exact hn1b (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, Set.mem_iUnion.mpr ⟨r, hnot⟩⟩⟩)
    obtain ⟨⟨a_N, x_N, haN, hrtN, hqN, hxN_mem, hxN_seg⟩, _⟩ :=
      det_period_agree hL hd hN hRL_strict hβ (fun e => bells e ω) (fun e => hbells_ran e ω)
        (hdisp_det ω hndisp) h1bell hRle hx₀
    have hπ_eq : π β ω x₀ = x_N := (hGpi x₀ x_N).mpr ⟨a_N, haN, hrtN, hqN⟩
    rw [hπ_eq]; exact ⟨hxN_mem, hxN_seg⟩
  -- (5c) Iterate `hstep_agree` for `j ≤ K₁` periods starting from `0`:
  have horb_agree : ∀ ω ∈ G_all, ∀ j : ℕ, j ≤ K₁ →
      orbit ω j 0 ∈ cubeZ (0 : Fin d → ℤ) (j * T_sub * R_sub) ∧
      redT (L := L) (orbit ω j 0) = ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[j]) 0 := by
    intro ω hω j
    induction j with
    | zero =>
      intro _
      refine ⟨by rw [mem_cubeZ_zero_iff]; intro _; simp [orbit], ?_⟩
      ext i; simp [orbit, redT]
    | succ j ih =>
      intro hj
      obtain ⟨hmem, hred⟩ := ih (by omega)
      have hle : j * T_sub * R_sub + T_sub * R_sub ≤ R_box := by
        dsimp only [R_box]
        calc j * T_sub * R_sub + T_sub * R_sub = (j + 1) * T_sub * R_sub := by ring
          _ ≤ K₁ * T_sub * R_sub := Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hj)
      obtain ⟨hmem', hred'⟩ := hstep_agree ω hω (j * T_sub * R_sub) hle (orbit ω j 0) hmem
      have hmul : (j + 1) * T_sub * R_sub = j * T_sub * R_sub + T_sub * R_sub := by ring
      have horb_succ : orbit ω (j + 1) 0 = π β ω (orbit ω j 0) :=
        Function.iterate_succ_apply' (π β ω : X → X) j 0
      rw [hmul, horb_succ]
      refine ⟨hmem', ?_⟩
      rw [hred', Function.iterate_succ_apply', hred]
  -- Step 6–7: Apply `clock_coupling_final_integral`!
  let BadMeas : Set Ω := BadDisp ∪ Bad1Bell
  have hBadMeas_m : MeasurableSet BadMeas := hBadDisp_meas.union hBad1Bell_meas
  have hBadMeas_prob : (μ BadMeas).toReal ≤ 2 * (δ / 5) := by
    have hle : μ BadMeas ≤ μ BadDisp + μ Bad1Bell := MeasureTheory.measure_union_le _ _
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩) hle
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)] at hto
    linarith only [hto, hBadDisp_prob, hBad1Bell_prob]
  exact clock_coupling_final_integral hL hd hN hq0 hq1 hK0_le_K1 hRL_strict rfl Ω μ orbit disc
    hdisc_law hdisc_meas Aset (fun _ _ => Iff.rfl) hA_meas hA_disj free (fun _ => Iff.rfl)
    hnotfree_eq hfree_meas h1_sub_eta hK0_tail hK0q hK1_pow G_pi BadMeas hGpi_zero hBadMeas_m
    hBadMeas_prob (fun ω hpi hnb => horb_agree ω ⟨⟨hpi, fun h => hnb (Or.inl h)⟩, fun h => hnb (Or.inr h)⟩)

end
end TothOCW
