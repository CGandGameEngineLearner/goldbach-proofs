import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.HeatKernel

open scoped BigOperators Real ComplexConjugate Matrix
open Filter Topology

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### Labeled `p`-particle interchange, direct lumping to `Kdiff`, and Physical `(Qa3)` -/

abbrev InjTuple (l p : ℕ) := {x : Tuple l p // Function.Injective x}

def swapTuple {l p : ℕ} (e : E (torus l)) (x : InjTuple l p) : InjTuple l p :=
  ⟨fun i => Equiv.swap e.1 (tip e) (x.1 i), (Equiv.swap e.1 (tip e)).injective.comp x.2⟩

lemma swapTuple_invol {l p : ℕ} (e : E (torus l)) (x : InjTuple l p) :
    swapTuple e (swapTuple e x) = x := by
  apply Subtype.ext; funext i
  have h : ∀ a : X (torus l), Equiv.swap e.1 (tip e) (Equiv.swap e.1 (tip e) a) = a := by
    intro a
    by_cases h1 : a = e.1
    · simp [h1]
    · by_cases h2 : a = tip e
      · simp [h2]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact h (x.1 i)

def AL (l p : ℕ) : Matrix (InjTuple l p) (InjTuple l p) ℝ :=
  fun x y => (1 / 2 : ℝ) * ∑ e : E (torus l), if swapTuple e y = x then 1 else 0

def HL (l p : ℕ) : Matrix (InjTuple l p) (InjTuple l p) ℝ :=
  (3 * (V (torus l) : ℝ) / 2) • (1 : Matrix (InjTuple l p) (InjTuple l p) ℝ) - AL l p

lemma AL_symm (l p : ℕ) (x y : InjTuple l p) : AL l p x y = AL l p y x := by
  unfold AL; congr 1; refine Finset.sum_congr rfl fun e _ => ?_
  have h : swapTuple e y = x ↔ swapTuple e x = y := by
    constructor <;> intro h <;> rw [← h, swapTuple_invol]
  simp [h]

lemma HL_isHermitian (l p : ℕ) : (HL l p).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, HL, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, eq_comm (a := y) (b := x), AL_symm]

lemma AL_nonneg (l p : ℕ) (x y : InjTuple l p) : 0 ≤ AL l p x y :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma AL_row_sum (l p : ℕ) (x : InjTuple l p) :
    ∑ y : InjTuple l p, AL l p x y = 3 * (V (torus l) : ℝ) / 2 := by
  simp_rw [AL, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ e : E (torus l), ∑ y : InjTuple l p, (if swapTuple e y = x then (1 : ℝ) else 0) = 1 := by
    intro e
    rw [Finset.sum_eq_single (swapTuple e x)]
    · simp [swapTuple_invol]
    · intro y _ hy
      have : swapTuple e y ≠ x := fun h => hy (by rw [← h, swapTuple_invol])
      simp [this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [h1, Finset.sum_const, Finset.card_univ, card_E, nsmul_eq_mul, mul_one]
  push_cast; ring

def pairDiff {l p : ℕ} (i j : Fin p) (hij : i ≠ j) (x : InjTuple l p) : NonzeroX l :=
  ⟨x.1 i - x.1 j, sub_ne_zero.mpr (fun h => hij (x.2 h))⟩

lemma AL_lump_pairDiff (l p : ℕ) (i j : Fin p) (hij : i ≠ j) (z : NonzeroX l) (y : InjTuple l p) :
    ∑ x ∈ Finset.univ.filter (fun x : InjTuple l p => pairDiff i j hij x = z), AL l p x y =
      Adiff l z (pairDiff i j hij y) := by
  -- First evaluate LHS by swapping sums over x and e: each e gives x = swapTuple e y!
  have hLHS : (∑ x ∈ Finset.univ.filter (fun x : InjTuple l p => pairDiff i j hij x = z), AL l p x y) =
      (1 / 2 : ℝ) * ∑ e : E (torus l), if pairDiff i j hij (swapTuple e y) = z then 1 else 0 := by
    simp_rw [AL, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : pairDiff i j hij (swapTuple e y) = z
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single (swapTuple e y)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : swapTuple e y ≠ x := fun hEq => h (hEq ▸ (Finset.mem_filter.mp hx).2)
      simp [hne]
  rw [hLHS]
  set w : NonzeroX l := pairDiff i j hij y
  set u : TorX l := y.1 i
  set v : TorX l := y.1 j
  have huv : u ≠ v := fun h => hij (y.2 h)
  have hw_eq : w.1 = u - v := rfl
  -- Prove for z ≠ w directly; then z = w follows from row sums = 3V/2!
  have hoff : ∀ z' : NonzeroX l, z' ≠ w →
      (1 / 2 : ℝ) * (∑ e : E (torus l), if pairDiff i j hij (swapTuple e y) = z' then (1 : ℝ) else 0) =
        Adiff l z' w := by
    intro z' hz'w
    have hAd : Adiff l z' w = Adiff l w z' := by
      have h := congr_fun (congr_fun (Kdiff_isHermitian l).eq w) z'
      simp only [Matrix.conjTranspose_apply, star_trivial, Kdiff, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, hz'w, hz'w.symm, ↓reduceIte, mul_zero, zero_sub, neg_inj] at h
      exact h
    rw [hAd]
    simp only [Adiff, hz'w.symm, ↓reduceIte]
    -- Split E (torus l) = TorX l × Fin 3, pull sum over r : Fin 3 outside!
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (1 / 2 : ℝ) * ∑ a : TorX l, (if pairDiff i j hij (swapTuple (a, r) y) = z' then (1 : ℝ) else 0) = _
    set er := unitStep l r
    have htip : ∀ a : TorX l, tip (l := torus l) (a, r) = a + er := fun a => by
      funext d; simp [tip, torus, er, unitStep]
    -- Classify a ∈ TorX l into the at most 4 sites where swap (a, a+er) moves u or v!
    -- Specifically, `swap a (a + er)` fixes both u and v unless a ∈ {u, u - er, v, v - er}!
    have hfix : ∀ a : TorX l, a ≠ u → a ≠ u - er → a ≠ v → a ≠ v - er →
        pairDiff i j hij (swapTuple (a, r) y) = w := by
      intro a h1 h2 h3 h4
      apply Subtype.ext
      change Equiv.swap a (a + er) u - Equiv.swap a (a + er) v = u - v
      have hu2 : u ≠ a + er := fun h => h2 (eq_sub_of_add_eq h.symm)
      have hv2 : v ≠ a + er := fun h => h4 (eq_sub_of_add_eq h.symm)
      rw [Equiv.swap_apply_of_ne_of_ne h1.symm hu2, Equiv.swap_apply_of_ne_of_ne h3.symm hv2]
    -- Evaluate each of the 4 cases explicitly by splitting on whether u + er = v or u - er = v!
    have her_ne_neg : er ≠ -er := by
      intro h
      have hr := congr_fun h r
      simp only [er, unitStep, ↓reduceIte, Pi.neg_apply] at hr
      have h2 : (2 : ZMod (l + 3)) = 0 := by linear_combination hr
      have hv := congr_arg ZMod.val h2
      have hlt : 2 < l + 3 := by omega
      rw [show (2 : ZMod (l + 3)) = ((2 : ℕ) : ZMod (l + 3)) by rfl,
        ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    have hsupp : ∀ a : TorX l, (if pairDiff i j hij (swapTuple (a, r) y) = z' then (1 : ℝ) else 0) =
        if a ∈ ({u, u - er, v, v - er} : Finset (TorX l)) then
          (if pairDiff i j hij (swapTuple (a, r) y) = z' then 1 else 0) else 0 := by
      intro a
      by_cases hm : a ∈ ({u, u - er, v, v - er} : Finset (TorX l))
      · simp only [hm, ↓reduceIte]
      · simp only [hm, ↓reduceIte]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [hfix a hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
        simp [hz'w.symm]
    rw [Finset.sum_congr rfl fun a _ => hsupp a]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hval_a : ∀ a : TorX l, (pairDiff i j hij (swapTuple (a, r) y) = z') ↔
        (Equiv.swap a (a + er) u - Equiv.swap a (a + er) v = z'.1) := fun a => by
      simp only [pairDiff, swapTuple, htip, Subtype.ext_iff, u, v]; rfl
    simp_rw [hval_a]
    -- Case split on whether v = u + er (w = -er), u = v + er (w = er), or neither!
    by_cases h_neg : w.1 = -er
    · have hv_eq : v = u + er := by rw [hw_eq] at h_neg; linear_combination -h_neg
      have hne1 : u ≠ u - er := fun h => unitStep_ne_zero l r (by linear_combination h)
      have hne2 : u ≠ u + er := fun h => unitStep_ne_zero l r (by linear_combination -h)
      have hne3' : u - er ≠ u + er := fun h => her_ne_neg (by linear_combination -h)
      have hset : ({u, u - er, v, v - er} : Finset (TorX l)) = {u, u - er, u + er} := by
        ext a; simp [hv_eq]; tauto
      rw [hset, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3']), Finset.sum_singleton]
      have h3_1 : Equiv.swap u (u + er) u - Equiv.swap u (u + er) v = er := by
        rw [hv_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]; abel
      have h3_2 : Equiv.swap (u - er) (u - er + er) u - Equiv.swap (u - er) (u - er + er) v = w.1 - er := by
        rw [sub_add_cancel, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hv_eq ▸ hne3'.symm) (hv_eq ▸ hne2.symm)]
        rw [hv_eq, h_neg]; abel
      have h3_3 : Equiv.swap (u + er) (u + er + er) u - Equiv.swap (u + er) (u + er + er) v = w.1 - er := by
        have hu_ne2 : u ≠ u + er + er := fun h => her_ne_neg (by linear_combination -h)
        rw [hv_eq, Equiv.swap_apply_of_ne_of_ne hne2 hu_ne2, Equiv.swap_apply_left, h_neg]; abel
      rw [h3_1, h3_2, h3_3]
      have hz_ne_0 : z'.1 ≠ w.1 + er := by rw [h_neg, neg_add_cancel]; exact z'.2
      have h_ne_er : w.1 ≠ er := fun h => her_ne_neg (by rw [h_neg] at h; exact h.symm)
      have hcond3 : ((w.1 = er ∧ z'.1 = -er) ∨ (w.1 = -er ∧ z'.1 = er)) ↔ z'.1 = er := by
        simp [h_neg, her_ne_neg.symm]
      have he1 : (er = z'.1) ↔ (z'.1 = er) := eq_comm
      have he2 : (w.1 - er = z'.1) ↔ (z'.1 = w.1 - er) := eq_comm
      simp only [hz_ne_0, hcond3, he1, he2, ↓reduceIte, zero_add]
      by_cases h1 : z'.1 = er <;> by_cases h2 : z'.1 = w.1 - er <;> simp [h1, h2] <;> split_ifs <;> ring
    · by_cases h_pos : w.1 = er
      · have hu_eq : u = v + er := by rw [hw_eq] at h_pos; linear_combination h_pos
        have hne1 : v ≠ v + er := fun h => unitStep_ne_zero l r (by linear_combination -h)
        have hne2 : v ≠ v - er := fun h => unitStep_ne_zero l r (by linear_combination h)
        have hne3' : v + er ≠ v - er := fun h => her_ne_neg (by linear_combination h)
        have hset : ({u, u - er, v, v - er} : Finset (TorX l)) = {v, v + er, v - er} := by
          ext a; simp [hu_eq]; tauto
        rw [hset, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3']), Finset.sum_singleton]
        have h3_1 : Equiv.swap v (v + er) u - Equiv.swap v (v + er) v = -er := by
          rw [hu_eq, Equiv.swap_apply_right, Equiv.swap_apply_left]; abel
        have h3_2 : Equiv.swap (v + er) (v + er + er) u - Equiv.swap (v + er) (v + er + er) v = w.1 + er := by
          have hv_ne2 : v ≠ v + er + er := fun h => her_ne_neg (by linear_combination -h)
          rw [hu_eq, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hv_ne2, h_pos]; abel
        have h3_3 : Equiv.swap (v - er) (v - er + er) u - Equiv.swap (v - er) (v - er + er) v = w.1 + er := by
          rw [sub_add_cancel, hu_eq, Equiv.swap_apply_of_ne_of_ne hne3' hne1.symm, Equiv.swap_apply_right, h_pos]; abel
        rw [h3_1, h3_2, h3_3]
        have hz_ne_0 : z'.1 ≠ w.1 - er := by rw [h_pos, sub_self]; exact z'.2
        have hcond3 : ((w.1 = er ∧ z'.1 = -er) ∨ (w.1 = -er ∧ z'.1 = er)) ↔ z'.1 = -er := by
          simp [h_pos, her_ne_neg]
        have he1 : (-er = z'.1) ↔ (z'.1 = -er) := eq_comm
        have he2 : (w.1 + er = z'.1) ↔ (z'.1 = w.1 + er) := eq_comm
        simp only [hz_ne_0, hcond3, he1, he2, ↓reduceIte, add_zero]
        by_cases h1 : z'.1 = -er <;> by_cases h2 : z'.1 = w.1 + er <;> simp [h1, h2] <;> split_ifs <;> ring
      · have hne_u_uer : u ≠ u - er := fun h => unitStep_ne_zero l r (by linear_combination h)
        have hne_u_ver : u ≠ v - er := fun h => h_neg (by rw [hw_eq, h]; abel)
        have hne_uer_v : u - er ≠ v := fun h => h_pos (by rw [hw_eq, ← h]; abel)
        have hne_uer_ver : u - er ≠ v - er := fun h => huv (by linear_combination h)
        have hne_v_ver : v ≠ v - er := fun h => unitStep_ne_zero l r (by linear_combination h)
        rw [Finset.sum_insert (by simp [hne_u_uer, huv, hne_u_ver]),
            Finset.sum_insert (by simp [hne_uer_v, hne_uer_ver]),
            Finset.sum_insert (by simp [hne_v_ver]), Finset.sum_singleton]
        have h4_1 : Equiv.swap u (u + er) u - Equiv.swap u (u + er) v = w.1 + er := by
          have hv2 : v ≠ u + er := fun h => h_neg (by rw [hw_eq, h]; abel)
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv.symm hv2, hw_eq]; abel
        have h4_2 : Equiv.swap (u - er) (u - er + er) u - Equiv.swap (u - er) (u - er + er) v = w.1 - er := by
          rw [sub_add_cancel, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_uer_v.symm huv.symm, hw_eq]; abel
        have h4_3 : Equiv.swap v (v + er) u - Equiv.swap v (v + er) v = w.1 - er := by
          have hu2 : u ≠ v + er := fun h => h_pos (by rw [hw_eq, h]; abel)
          rw [Equiv.swap_apply_of_ne_of_ne huv hu2, Equiv.swap_apply_left, hw_eq]; abel
        have h4_4 : Equiv.swap (v - er) (v - er + er) u - Equiv.swap (v - er) (v - er + er) v = w.1 + er := by
          rw [sub_add_cancel, Equiv.swap_apply_of_ne_of_ne hne_u_ver huv, Equiv.swap_apply_right, hw_eq]; abel
        rw [h4_1, h4_2, h4_3, h4_4]
        simp only [h_pos, h_neg, false_and, or_self, ↓reduceIte, add_zero, eq_comm (a := w.1 + er), eq_comm (a := w.1 - er)]
        by_cases h1 : z'.1 = w.1 + er <;> by_cases h2 : z'.1 = w.1 - er <;> simp [h1, h2] <;> ring
  by_cases hzw : z = w
  · subst hzw
    -- Deduce diagonal z = w by subtracting all off-diagonal terms from total row sum 3V/2!
    have hsum_all_lhs : ∑ z' : NonzeroX l,
        (1 / 2 : ℝ) * (∑ e : E (torus l), if pairDiff i j hij (swapTuple e y) = z' then (1 : ℝ) else 0) =
        3 * (V (torus l) : ℝ) / 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ e : E (torus l), ∑ z' : NonzeroX l, (if pairDiff i j hij (swapTuple e y) = z' then (1 : ℝ) else 0) = 1 :=
        fun e => by
          rw [Finset.sum_eq_single (pairDiff i j hij (swapTuple e y))]
          · simp
          · intro z' _ hz'; simp [Ne.symm hz']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [h1, Finset.sum_const, Finset.card_univ, card_E, nsmul_eq_mul, mul_one]; push_cast; ring
    have hsum_all_rhs : ∑ z' : NonzeroX l, Adiff l z' w = 3 * (V (torus l) : ℝ) / 2 := by
      have hsym : ∀ z', Adiff l z' w = Adiff l w z' := fun z' => by
        by_cases h : z' = w
        · subst h; rfl
        · have hne : z' ≠ w := h
          have hK := congr_fun (congr_fun (Kdiff_isHermitian l).eq w) z'
          simp only [Matrix.conjTranspose_apply, star_trivial, Kdiff, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, hne, hne.symm, ↓reduceIte, mul_zero, zero_sub] at hK
          linarith
      simp_rw [hsym]; exact Adiff_row_sum l w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at hsum_all_lhs hsum_all_rhs
    have hoff_eq : (∑ z' ∈ Finset.univ.erase w,
        (1 / 2 : ℝ) * (∑ e : E (torus l), if pairDiff i j hij (swapTuple e y) = z' then (1 : ℝ) else 0)) =
        ∑ z' ∈ Finset.univ.erase w, Adiff l z' w :=
      Finset.sum_congr rfl fun z' hz' => hoff z' (Finset.ne_of_mem_erase hz')
    linarith
  · exact hoff z hzw

/-- Exact adjacency count `adjCount l A = #{e = (u, r) ∈ E (torus l) : u ∈ A ∧ u + e_r ∈ A}`. -/
def adjCount {l p : ℕ} (A : HSec (torus l) p) : ℕ :=
  (Finset.univ.filter fun e : E (torus l) => e.1 ∈ A.1 ∧ tip e ∈ A.1).card

/-- Coerce an injective tuple to a function into `X (torus l)`. -/
def injFun {l p : ℕ} (x : InjTuple l p) : Fin p → X (torus l) := fun i => x.1 i

lemma injFun_injective {l p : ℕ} (x : InjTuple l p) : Function.Injective (injFun x) := x.2

/-- Image of an injective tuple as a `p`-element subset of `X (torus l)`. -/
def injImg {l p : ℕ} (x : InjTuple l p) : HSec (torus l) p :=
  ⟨Finset.univ.image (injFun x), by
    rw [Finset.card_image_of_injective _ (injFun_injective x), Finset.card_univ, Fintype.card_fin]⟩

/-- Isometric embedding of `HSec (torus l) p → ℝ` into symmetric functions on `InjTuple l p`. -/
def embInj {l p : ℕ} (ψ : HSec (torus l) p → ℝ) (x : InjTuple l p) : ℝ :=
  (Real.sqrt (p.factorial : ℝ))⁻¹ * ψ (injImg x)

lemma card_injTuple_fiber (l p : ℕ) (A : HSec (torus l) p) :
    (Finset.univ.filter fun x : InjTuple l p => (injImg x).1 = A.1).card = p.factorial := by
  have heq : Finset.univ.card (α := A.1 ≃ Fin p) = p.factorial := by
    have hcard : Fintype.card A.1 = p := by rw [Fintype.card_coe, A.2]
    have e0 : A.1 ≃ Fin p := Fintype.equivFinOfCardEq hcard
    rw [Finset.card_univ, Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin p))),
      Fintype.card_perm, Fintype.card_fin]
  rw [← heq]
  refine Finset.card_bij
    (fun (x : InjTuple l p) (hx : x ∈ Finset.univ.filter fun x : InjTuple l p => (injImg x).1 = A.1) =>
      (Equiv.ofBijective (fun i : Fin p => (⟨injFun x i, by
        rw [← (Finset.mem_filter.mp hx).2]
        exact Finset.mem_image_of_mem (injFun x) (Finset.mem_univ i)⟩ : A.1))
        ⟨fun i j h => injFun_injective x (congr_arg Subtype.val h), fun ⟨a, ha⟩ => by
          rw [← (Finset.mem_filter.mp hx).2] at ha
          rcases Finset.mem_image.mp ha with ⟨i, _, hi⟩
          exact ⟨i, Subtype.ext hi⟩⟩).symm)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hsym : ∀ i : Fin p, x₁.1 i = x₂.1 i := by
      intro i
      have h1 : injFun x₁ i = injFun x₂ i := by
        have := congr_arg (fun e : A.1 ≃ Fin p => (e.symm i).1) hEq
        simpa [injFun] using this
      exact h1
    exact Subtype.ext (funext hsym)
  · intro e _
    let x0 : InjTuple l p := ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h)⟩
    refine ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext a
      simp only [injImg, injFun, Finset.mem_image, Finset.mem_univ, true_and, x0]
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro ha; exact ⟨e ⟨a, ha⟩, by simp⟩
    · apply Equiv.ext; rintro ⟨a, ha⟩
      apply e.symm.injective
      apply Subtype.ext
      simp [x0, injFun]

lemma embInj_isometry {l p : ℕ} (ψ : HSec (torus l) p → ℝ) :
    dotProduct (embInj ψ) (embInj ψ) = dotProduct ψ ψ := by
  unfold dotProduct
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : InjTuple l p => injImg x)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hval : ∀ x ∈ Finset.univ.filter (fun x : InjTuple l p => injImg x = A),
      embInj ψ x * embInj ψ x = (p.factorial : ℝ)⁻¹ * (ψ A * ψ A) := by
    intro x hx
    have hA := (Finset.mem_filter.mp hx).2
    unfold embInj
    rw [hA]
    have hfac : (Real.sqrt (p.factorial : ℝ))⁻¹ * (Real.sqrt (p.factorial : ℝ))⁻¹ = (p.factorial : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc _ = ((Real.sqrt (p.factorial : ℝ))⁻¹ * (Real.sqrt (p.factorial : ℝ))⁻¹) * (ψ A * ψ A) := by ring
      _ = _ := by rw [hfac]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq : Finset.univ.filter (fun x : InjTuple l p => injImg x = A) =
      Finset.univ.filter (fun x : InjTuple l p => (injImg x).1 = A.1) := by
    ext x; simp [Subtype.ext_iff]
  rw [hfilt_eq, card_injTuple_fiber]
  have hpos : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  field_simp [hpos]

lemma HL_embInj {l p : ℕ} (ψ : HSec (torus l) p → ℝ) :
    HL l p *ᵥ embInj ψ = embInj (HMat (torus l) p *ᵥ ψ) := by
  ext x
  simp only [HL, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, HMat, sumP, Matrix.sum_mulVec, embInj]
  have hAL : (AL l p *ᵥ embInj ψ) x =
      (1 / 2 : ℝ) * (Real.sqrt (p.factorial : ℝ))⁻¹ *
        ∑ e : E (torus l), ψ (permAction (Equiv.swap e.1 (tip e)) (injImg x)) := by
    simp only [Matrix.mulVec, dotProduct, AL, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ e : E (torus l),
        ∑ y : InjTuple l p, (1 / 2 : ℝ) * (if swapTuple e y = x then 1 else 0) * embInj ψ y =
        (1 / 2 : ℝ) * embInj ψ (swapTuple e x) := by
      intro e
      rw [Finset.sum_eq_single (swapTuple e x)]
      · simp [swapTuple_invol]
      · intro y _ hy
        have : swapTuple e y ≠ x := fun h => hy (by rw [← h, swapTuple_invol])
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold embInj
    have himg : injImg (swapTuple e x) = permAction (Equiv.swap e.1 (tip e)) (injImg x) := by
      apply Subtype.ext; ext a
      simp only [injImg, injFun, Finset.mem_image, Finset.mem_univ, true_and, swapTuple, permAction_val]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨x.1 i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [himg]; ring
  rw [hAL]
  simp only [Finset.sum_apply, permMat_swap_mulVec]
  ring

lemma symExp_HL_embInj {l p : ℕ} (t : ℝ) (ψ : HSec (torus l) p → ℝ) :
    symExp (HL l p) (HL_isHermitian l p) t *ᵥ embInj ψ =
      embInj (symExp (HMat (torus l) p) (HMat_isHermitian (torus l) p) t *ᵥ ψ) := by
  have hpow : ∀ n : ℕ, (AL l p) ^ n *ᵥ embInj ψ =
      embInj (((1 / 2 : ℝ) • sumP (torus l) p) ^ n *ᵥ ψ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
      have hstep : ∀ φ : HSec (torus l) p → ℝ,
          AL l p *ᵥ embInj φ = embInj (((1 / 2 : ℝ) • sumP (torus l) p) *ᵥ φ) := by
        intro φ
        have h := HL_embInj φ
        ext x
        have hx := congr_fun h x
        simp only [HL, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, HMat, embInj] at hx ⊢
        linarith
      exact hstep _
  have hHMA : HMat (torus l) p = (3 * (V (torus l) : ℝ) / 2) • 1 - (1 / 2 : ℝ) • sumP (torus l) p := by
    unfold HMat; ext A B; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> ring
  ext x
  have h1 : HasSum (fun n : ℕ => Real.exp (-t * (3 * (V (torus l) : ℝ) / 2)) * (t ^ n / (n.factorial : ℝ)) *
      ((AL l p) ^ n *ᵥ embInj ψ) x) ((symExp (HL l p) (HL_isHermitian l p) t *ᵥ embInj ψ) x) := by
    have hsum := hasSum_sum (fun y (_ : y ∈ Finset.univ) =>
      (symExp_eq_tsum_pow (HL l p) (AL l p) (HL_isHermitian l p) (3 * (V (torus l) : ℝ) / 2) t rfl x y).mul_right (embInj ψ y))
    refine hsum.congr_fun fun n => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have h2 : HasSum (fun n : ℕ => Real.exp (-t * (3 * (V (torus l) : ℝ) / 2)) * (t ^ n / (n.factorial : ℝ)) *
      (embInj (((1 / 2 : ℝ) • sumP (torus l) p) ^ n *ᵥ ψ)) x)
      ((embInj (symExp (HMat (torus l) p) (HMat_isHermitian (torus l) p) t *ᵥ ψ)) x) := by
    set A0 : HSec (torus l) p := injImg x
    have hsum := hasSum_sum (fun B (_ : B ∈ Finset.univ) =>
      ((symExp_eq_tsum_pow (HMat (torus l) p) ((1 / 2 : ℝ) • sumP (torus l) p)
        (HMat_isHermitian (torus l) p) (3 * (V (torus l) : ℝ) / 2) t hHMA A0 B).mul_right (ψ B)).mul_left
        (Real.sqrt (p.factorial : ℝ))⁻¹)
    have hsum' : HasSum (fun n : ℕ => ∑ B : HSec (torus l) p,
        (Real.sqrt (p.factorial : ℝ))⁻¹ * (Real.exp (-t * (3 * (V (torus l) : ℝ) / 2)) *
          (t ^ n / (n.factorial : ℝ)) * (((1 / 2 : ℝ) • sumP (torus l) p) ^ n) A0 B * ψ B))
        ((embInj (symExp (HMat (torus l) p) (HMat_isHermitian (torus l) p) t *ᵥ ψ)) x) := by
      simpa only [embInj, Matrix.mulVec, dotProduct, Finset.mul_sum] using hsum
    refine hsum'.congr_fun fun n => ?_
    simp only [embInj, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => by ring
  simp_rw [hpow] at h1
  exact h1.unique h2

/-- Physical `(Qa3)` near-density bound:
    For any `ψ : HSec (torus l) p → ℝ` supported on the `[0, L]` spectral subspace of `R² HMat (torus l) p`
    (`L ≥ 1`), the adjacent-pair interaction satisfies
    `∑ A, adjCount A * (ψ A)² ≤ C_phys * p² * L^{3/2} / V * ∑ A, (ψ A)²`. -/
theorem phys_near_density (l p : ℕ) {L : ℝ} (hL : 1 ≤ L) (ψ : HSec (torus l) p → ℝ)
    (hspec : ∀ i : HSec (torus l) p,
      L < R l ^ 2 * (HMat_isHermitian (torus l) p).eigenvalues i →
      dotProduct ((HMat_isHermitian (torus l) p).eigenvectorBasis i).ofLp ψ = 0) :
    (∑ A : HSec (torus l) p, (adjCount A : ℝ) * (ψ A) ^ 2) ≤
      (10 ^ 12 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ := by
  have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hRpos : 0 < R l := R_pos l
  have hLpos : 0 < L := by linarith
  -- Write ψ = symExp (HMat) τ *ᵥ ζ with τ = R^2 / L and ‖ζ‖² ≤ e² ‖ψ‖²!
  set τ : ℝ := R l ^ 2 / L
  have hτ : 0 < τ := div_pos (pow_pos hRpos 2) hLpos
  let hH := HMat_isHermitian (torus l) p
  let b := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  let c : HSec (torus l) p → ℝ := fun i => dotProduct (b i).ofLp ψ
  let ζ : HSec (torus l) p → ℝ := fun A =>
    ∑ i : HSec (torus l) p, (if R l ^ 2 * μ i ≤ L then Real.exp (τ * μ i) * c i else 0) * (b i).ofLp A
  have hψ_eq : symExp (HMat (torus l) p) hH τ *ᵥ ζ = ψ := by
    have hζ_vec : ζ = ∑ i : HSec (torus l) p,
        (if R l ^ 2 * μ i ≤ L then Real.exp (τ * μ i) * c i else 0) • (hH.eigenvectorBasis i).ofLp := by
      ext A; simp only [ζ, b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hζ_vec, Matrix.mulVec_sum]
    ext A
    simp only [Finset.sum_apply, Matrix.mulVec_smul, symExp_mulVec_eigen, smul_smul, Pi.smul_apply, smul_eq_mul]
    rw [← eigenvectorBasis_expand (HMat (torus l) p) hH ψ A]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hle : R l ^ 2 * μ i ≤ L
    · simp only [hle, ↓reduceIte]
      have hexp : Real.exp (τ * μ i) * Real.exp (-τ * μ i) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      change (Real.exp (τ * μ i) * c i * Real.exp (-τ * μ i)) * (hH.eigenvectorBasis i).ofLp A =
        c i * (hH.eigenvectorBasis i).ofLp A
      calc (Real.exp (τ * μ i) * c i * Real.exp (-τ * μ i)) * (hH.eigenvectorBasis i).ofLp A
          = (Real.exp (τ * μ i) * Real.exp (-τ * μ i)) * c i * (hH.eigenvectorBasis i).ofLp A := by ring
        _ = c i * (hH.eigenvectorBasis i).ofLp A := by rw [hexp, one_mul]
    · simp only [hle, ↓reduceIte, zero_mul]
      rw [hspec i (lt_of_not_ge hle), zero_mul]
  have hζ_norm : dotProduct ζ ζ ≤ Real.exp 2 * dotProduct ψ ψ := by
    have hζ_vec : ζ = ∑ i : HSec (torus l) p,
        (if R l ^ 2 * μ i ≤ L then Real.exp (τ * μ i) * c i else 0) • (b i).ofLp := by
      ext A; simp only [ζ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hψ_vec : ψ = ∑ i : HSec (torus l) p, c i • (b i).ofLp := by
      ext A; simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (eigenvectorBasis_expand (HMat (torus l) p) hH ψ A).symm
    have horth_sum : ∀ a : HSec (torus l) p → ℝ,
        dotProduct (∑ i, a i • (b i).ofLp) (∑ i, a i • (b i).ofLp) = ∑ i, (a i) ^ 2 := by
      intro a
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_sum]
      have hi : ∀ j, dotProduct (a i • (b i).ofLp) (a j • (b j).ofLp) = if i = j then (a i) ^ 2 else 0 := by
        intro j
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h := orthonormal_iff_ite.mp b.orthonormal i j
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        have hd : dotProduct (b i).ofLp (b j).ofLp = if i = j then 1 else 0 := by
          simpa [dotProduct, mul_comm] using h
        rw [hd]; split_ifs with hEq <;> [subst hEq; simp]; ring
      simp_rw [hi]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hζ_vec, horth_sum, hψ_vec, horth_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hle : R l ^ 2 * μ i ≤ L
    · simp only [hle, ↓reduceIte, mul_pow]
      have hτμ : τ * μ i ≤ 1 := by
        dsimp [τ]; rw [div_mul_eq_mul_div, div_le_one hLpos]; exact hle
      have hexp2 : Real.exp (τ * μ i) ^ 2 ≤ Real.exp 2 := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num; linarith
      exact mul_le_mul_of_nonneg_right hexp2 (sq_nonneg _)
    · simp only [hle, ↓reduceIte, zero_pow (by decide : 2 ≠ 0)]; positivity
  -- Relate `∑ A, adjCount A * (ψ A)²` to pair displacements `x.1 i - x.1 j = -unitStep l r` on `InjTuple l p`!
  have hadj_eq : (∑ A : HSec (torus l) p, (adjCount A : ℝ) * (ψ A) ^ 2) =
      ∑ r : Fin 3, ∑ i : Fin p, ∑ j : Fin p,
        if i = j then 0 else ∑ x : InjTuple l p,
          if x.1 i - x.1 j = -unitStep l r then (embInj ψ x) ^ 2 else 0 := by
    have hcount : ∀ x : InjTuple l p,
        (∑ r : Fin 3, ∑ i : Fin p, ∑ j : Fin p,
          if i ≠ j ∧ x.1 i - x.1 j = -unitStep l r then (1 : ℝ) else 0) =
        (adjCount (injImg x) : ℝ) := by
      intro x
      set A : HSec (torus l) p := injImg x
      unfold adjCount
      rw [← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type_right]
      have htip_eq : ∀ (r : Fin 3) (a : TorX l),
          (tip (l := torus l) (a, r) : TorX l) = a + unitStep l r := fun r a => by
        funext d; simp [tip, torus, unitStep]
      have hinner : ∀ r : Fin 3, ∀ i : Fin p,
          (∑ j : Fin p, if i ≠ j ∧ x.1 i - x.1 j = -unitStep l r then (1 : ℝ) else 0) =
          if tip (l := torus l) (injFun x i, r) ∈ A.1 then 1 else 0 := by
        intro r i
        by_cases hmem : tip (l := torus l) (injFun x i, r) ∈ A.1
        · simp only [hmem, ↓reduceIte]
          rcases Finset.mem_image.mp hmem with ⟨j0, _, hj0⟩
          have hj0' : x.1 j0 = x.1 i + unitStep l r := by
            have h1 : x.1 j0 = (tip (l := torus l) (x.1 i, r) : TorX l) := hj0
            rw [htip_eq r (x.1 i)] at h1
            exact h1
          have hij0 : i ≠ j0 := fun h => by
            subst h; exact unitStep_ne_zero l r (by linear_combination hj0'.symm)
          rw [Finset.sum_eq_single j0]
          · have hsub : x.1 i - x.1 j0 = -unitStep l r := by rw [hj0']; abel
            simp [hij0, hsub]
          · intro j _ hj
            have hne : x.1 i - x.1 j ≠ -unitStep l r := fun h => by
              have : x.1 j = x.1 j0 := by rw [hj0']; linear_combination -h
              exact hj (x.2 this)
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [hmem, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : x.1 i - x.1 j ≠ -unitStep l r := fun h => by
            have h2 : x.1 i + unitStep l r = x.1 j := by linear_combination h
            have heq : tip (l := torus l) (injFun x i, r) = injFun x j := (htip_eq r (x.1 i)).trans h2
            exact hmem (heq ▸ Finset.mem_image_of_mem (injFun x) (Finset.mem_univ j))
          simp [hne]
      simp_rw [hinner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (i : Fin p) _ => injFun x i)
        (fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_image_of_mem (injFun x) (Finset.mem_univ i), this⟩)
        (fun _ _ _ _ h => injFun_injective x h)
        (fun a ha => by
          have hmem := (Finset.mem_filter.mp ha).2
          rcases Finset.mem_image.mp hmem.1 with ⟨i, _, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem.2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hRHS_eq : (∑ r : Fin 3, ∑ i : Fin p, ∑ j : Fin p,
        if i = j then 0 else ∑ x : InjTuple l p,
          if x.1 i - x.1 j = -unitStep l r then (embInj ψ x) ^ 2 else 0) =
        ∑ x : InjTuple l p, (adjCount (injImg x) : ℝ) * (embInj ψ x) ^ 2 := by
      have h1 : ∀ r : Fin 3, ∀ i j : Fin p,
          (if i = j then (0 : ℝ) else ∑ x : InjTuple l p, if x.1 i - x.1 j = -unitStep l r then (embInj ψ x) ^ 2 else 0) =
          ∑ x : InjTuple l p, (if i ≠ j ∧ x.1 i - x.1 j = -unitStep l r then (1 : ℝ) else 0) * (embInj ψ x) ^ 2 := by
        intro r i j
        by_cases h : i = j
        · simp [h]
        · simp only [h, ↓reduceIte]; refine Finset.sum_congr rfl fun x _ => by simp [h]
      simp_rw [h1]
      conv_lhs =>
        arg 2; ext r
        arg 2; ext i
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [← Finset.sum_mul, hcount x]
    rw [hRHS_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : InjTuple l p => injImg x)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hval : ∀ x ∈ Finset.univ.filter (fun x : InjTuple l p => injImg x = A),
        (adjCount (injImg x) : ℝ) * (embInj ψ x) ^ 2 = (p.factorial : ℝ)⁻¹ * ((adjCount A : ℝ) * (ψ A) ^ 2) := by
      intro x hx
      have hA := (Finset.mem_filter.mp hx).2
      unfold embInj
      rw [hA, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : Finset.univ.filter (fun x : InjTuple l p => injImg x = A) =
        Finset.univ.filter (fun x : InjTuple l p => (injImg x).1 = A.1) := by
      ext x; simp [Subtype.ext_iff]
    rw [hfilt_eq, card_injTuple_fiber]
    have hpos : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    field_simp [hpos]
  -- Bound each `(r, i, j)` term using `symExp_HL_embInj`, `symExp_mulVec_sq_le`, `symExp_lump`, and `Kdiff_heat_bound`!
  have hpair_bd : ∀ (r : Fin 3) (i j : Fin p) (hij : i ≠ j),
      (∑ x : InjTuple l p, if x.1 i - x.1 j = -unitStep l r then (embInj ψ x) ^ 2 else 0) ≤
        (2 * 10 ^ 10 * Real.exp 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ := by
    intro r i j hij
    have hemb_eq : embInj ψ = symExp (HL l p) (HL_isHermitian l p) τ *ᵥ embInj ζ := by
      rw [symExp_HL_embInj, hψ_eq]
    let z0 : NonzeroX l := ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩
    have hfilt : (∑ x : InjTuple l p, if x.1 i - x.1 j = -unitStep l r then (embInj ψ x) ^ 2 else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : InjTuple l p => pairDiff i j hij x = z0), (embInj ψ x) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by simp [pairDiff, z0, Subtype.ext_iff]
    rw [hfilt]
    have h1 : (∑ x ∈ Finset.univ.filter (fun x : InjTuple l p => pairDiff i j hij x = z0), (embInj ψ x) ^ 2) ≤
        ∑ x ∈ Finset.univ.filter (fun x : InjTuple l p => pairDiff i j hij x = z0),
          (symExp (HL l p) (HL_isHermitian l p) τ *ᵥ (fun y => (embInj ζ y) ^ 2)) x := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hemb_eq]
      exact symExp_mulVec_sq_le (HL l p) (AL l p) (HL_isHermitian l p) hτ.le rfl
        (AL_nonneg l p) (AL_row_sum l p) (embInj ζ) x
    have h2 : (∑ x ∈ Finset.univ.filter (fun x : InjTuple l p => pairDiff i j hij x = z0),
          (symExp (HL l p) (HL_isHermitian l p) τ *ᵥ (fun y => (embInj ζ y) ^ 2)) x) =
        ∑ y : InjTuple l p, symExp (Kdiff l) (Kdiff_isHermitian l) τ z0 (pairDiff i j hij y) * (embInj ζ y) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact symExp_lump (HL l p) (AL l p) (HL_isHermitian l p) (Kdiff l) (Adiff l) (Kdiff_isHermitian l)
        (3 * (V (torus l) : ℝ) / 2) τ rfl rfl (pairDiff i j hij) (AL_lump_pairDiff l p i j hij) z0 y
    have hK_bd : ∀ w : NonzeroX l,
        symExp (Kdiff l) (Kdiff_isHermitian l) τ z0 w ≤
          2 * 10 ^ 10 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) := by
      intro w
      have hK := Kdiff_heat_bound l hτ.le z0 w
      have h1_le : 1 / (V (torus l) : ℝ) ≤ L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) := by
        gcongr; exact Real.one_le_rpow hL (by norm_num)
      have hτ_le : (1 + τ) ^ (-(3 : ℝ) / 2) ≤ L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) := by
        have hlt : τ ≤ 1 + τ := by linarith
        have hfl := Real.rpow_le_rpow_of_nonpos hτ hlt (by norm_num : (-(3 : ℝ) / 2) ≤ 0)
        have hτeq : τ ^ (-(3 : ℝ) / 2) = L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) := by
          dsimp [τ]
          rw [neg_div, Real.rpow_neg hτ.le, ← Real.inv_rpow hτ.le, inv_div,
            Real.div_rpow hLpos.le (sq_nonneg (R l)), ← Real.rpow_natCast (R l) 2,
            ← Real.rpow_mul hRpos.le, V_eq_R_pow]
          norm_num
        rwa [hτeq] at hfl
      calc symExp (Kdiff l) (Kdiff_isHermitian l) τ z0 w
          ≤ 10000000000 * (1 / (V (torus l) : ℝ) + (1 + τ) ^ (-(3 : ℝ) / 2)) := hK
        _ ≤ 10000000000 * (L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) + L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) := by
            linarith
        _ = 2 * 10 ^ 10 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) := by ring
    have h3 : (∑ y : InjTuple l p, symExp (Kdiff l) (Kdiff_isHermitian l) τ z0 (pairDiff i j hij y) * (embInj ζ y) ^ 2) ≤
        (2 * 10 ^ 10 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct (embInj ζ) (embInj ζ) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (hK_bd (pairDiff i j hij y)) (sq_nonneg _)
    calc _ ≤ _ := h1.trans_eq h2
      _ ≤ (2 * 10 ^ 10 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct (embInj ζ) (embInj ζ) := h3
      _ = (2 * 10 ^ 10 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ζ ζ := by rw [embInj_isometry]
      _ ≤ (2 * 10 ^ 10 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * (Real.exp 2 * dotProduct ψ ψ) :=
          mul_le_mul_of_nonneg_left hζ_norm (by positivity)
      _ = (2 * 10 ^ 10 * Real.exp 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ := by ring
  rw [hadj_eq]
  have hsum_all : (∑ r : Fin 3, ∑ i : Fin p, ∑ j : Fin p,
      if i = j then 0 else ∑ x : InjTuple l p,
        if x.1 i - x.1 j = -unitStep l r then (embInj ψ x) ^ 2 else 0) ≤
      ∑ _r : Fin 3, ∑ _i : Fin p, ∑ _j : Fin p,
        (2 * 10 ^ 10 * Real.exp 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ := by
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · simp only [h, ↓reduceIte]
      have hnn : 0 ≤ dotProduct ψ ψ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      positivity
    · simp only [h, ↓reduceIte]; exact hpair_bd r i j h
  have hconst : (∑ _r : Fin 3, ∑ _i : Fin p, ∑ _j : Fin p,
      (2 * 10 ^ 10 * Real.exp 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ) =
      (6 * 10 ^ 10 * Real.exp 2 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hexp2 : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h6 : 6 * 10 ^ 10 * Real.exp 2 ≤ (10 : ℝ) ^ 12 := by linarith
  have hnn_rest : 0 ≤ (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) * dotProduct ψ ψ := by
    have hnn : 0 ≤ dotProduct ψ ψ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    positivity
  refine hsum_all.trans (hconst.le.trans ?_)
  calc (6 * 10 ^ 10 * Real.exp 2 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ
      = (6 * 10 ^ 10 * Real.exp 2) * ((p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) * dotProduct ψ ψ) := by ring
    _ ≤ (10 : ℝ) ^ 12 * ((p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ) * dotProduct ψ ψ) :=
        mul_le_mul_of_nonneg_right h6 hnn_rest
    _ = (10 ^ 12 * (p : ℝ) ^ 2 * L ^ ((3 : ℝ) / 2) / (V (torus l) : ℝ)) * dotProduct ψ ψ := by ring

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
