import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U08MxRiCoreA2

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Joint.lean -/
/-!
# Local joint nonsingularity

Over a nonarchimedean valuation ring, given two surjective integral
matrices `A`, `B` of the same shape, find a right inverse `Z` of `A`
such that `B * Z` has unit determinant.

To do this we find common columns `W` giving unit determinants for
both matrices and normalize. Two proper subspaces do not cover the
residue space; we implement this idea directly with column updates.
-/

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI

open OAI.NumberTheory.RankCircuits  Matrix

variable {ι κ : Type} {w : World} [Ultra w.v]

lemma lt_add {x y : ℂ} (hx : w.v x < 1) (hy : w.v y < 1) : w.v (x + y) < 1 :=
  (Ultra.na _ _).trans_lt (max_lt hx hy)

lemma le_sub {x y : ℂ} (hx : w.v x ≤ 1) (hy : w.v y ≤ 1) : w.v (x - y) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (Ultra.na _ _).trans (max_le hx (by simpa using hy))

namespace IntAt

omit [Ultra w.v] in
private lemma update [DecidableEq ι] {W : Matrix κ ι ℂ} (hW : IntAt w W)
    (i : ι) {c : κ → ℂ} (hc : ∀ k, w.v (c k) ≤ 1) :
    IntAt w (W.updateCol i c) := by
  intro k j
  rw [updateCol_apply]
  split
  · exact hc k
  · exact hW k j

variable [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℂ}

lemma det (h : IntAt w M) : w.v M.det ≤ 1 := by
  rw [det_apply']
  apply le_trans (W.v_sum w _ _ zero_le_one ?_)
  · rw [show World.loss w _ = 1 by cases w with | inf g => exfalso; have := Ultra.na (v := (World.inf g).v) 1 1; simp [W.v_inf] at this; norm_num at this | fin _ => rfl, one_mul]
  intro σ _
  have hp : w.v (∏ i, M (σ i) i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ w.v.nonneg _) (fun i _ ↦ h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simpa [hs] using hp

private lemma adjugate (h : IntAt w M) : IntAt w M.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply det
  intro k l
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  · simp
  · simp
  · exact h _ _

private lemma inv (h : IntAt w M) (hd : w.v M.det = 1) : IntAt w M⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adjugate.smul (by rw [map_inv₀, hd, inv_one])

end IntAt

private lemma avoid {f g : (κ → ℂ) → ℂ} {x y : κ → ℂ}
    (hx : ∀ k, w.v (x k) ≤ 1) (hy : ∀ k, w.v (y k) ≤ 1)
    (hfx : 1 ≤ w.v (f x)) (hgy : 1 ≤ w.v (g y))
    (hf : f (x+y) = f x + f y) (hg : g (x+y) = g x + g y) :
    ∃ c, (∀ k, w.v (c k) ≤ 1) ∧ 1 ≤ w.v (f c) ∧ 1 ≤ w.v (g c) := by
  rcases le_or_gt 1 (w.v (g x)) with hgx|hgx
  · exact ⟨x,hx,hfx,hgx⟩
  rcases le_or_gt 1 (w.v (f y)) with hfy|hfy
  · exact ⟨y,hy,hfy,hgy⟩
  have aux {a b : ℂ} (ha : 1 ≤ w.v a) (hb : w.v b < 1) : 1 ≤ w.v (a+b) := by
    by_contra! hh
    have : w.v (a+b + -b) < 1 := lt_add hh (by simpa using hb)
    simp only [add_neg_cancel_right] at this
    exact ha.not_gt this
  refine ⟨x+y,fun k ↦ (Ultra.na _ _).trans (max_le (hx k) (hy k)),?_,?_⟩
  · rw [hf]; exact aux hfx hfy
  · rw [hg, add_comm]; exact aux hgy hgx

variable [DecidableEq ι] [Fintype ι] [Fintype κ] {A B : Matrix ι κ ℂ}

private def Pass (w : World) (A : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) : Prop :=
  IntAt w W ∧ 1 ≤ w.v (A * W).det

omit [Ultra w.v] in
private lemma start (h : HasRI (fun x ↦ w.v x ≤ 1) A) : ∃ W, Pass w A W := by
  obtain ⟨W,hW,h⟩ := h
  exact ⟨W,h,by rw [hW, det_one, map_one]⟩

private lemma joint_aux
    (ha : HasRI (fun x ↦ w.v x ≤ 1) A) (hb : HasRI (fun x ↦ w.v x ≤ 1) B)
    (s : Finset ι) :
    ∃ X Y, Pass w A X ∧ Pass w B Y ∧ ∀ i ∈ s, ∀ k, X k i = Y k i := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X,hX⟩ := start ha
    obtain ⟨Y,hY⟩ := start hb
    exact ⟨X,Y,hX,hY,by simp⟩
  | insert i s _ ih =>
    obtain ⟨X,Y,⟨hX,hx⟩,⟨hY,hy⟩,he⟩ := ih
    let f c := (A * X.updateCol i c).det
    let g c := (B * Y.updateCol i c).det
    have hfx : 1 ≤ w.v (f (X · i)) := by unfold f; rwa [updateCol_eq_self]
    have hgy : 1 ≤ w.v (g (Y · i)) := by unfold g; rwa [updateCol_eq_self]
    have lin (A : Matrix ι κ ℂ) (X : Matrix κ ι ℂ) (x y) :
        (A * X.updateCol i (x+y)).det =
          (A * X.updateCol i x).det + (A * X.updateCol i y).det := by
      simp only [mul_updateCol, mulVec_add, det_updateCol_add]
    obtain ⟨c,hc,hf,hg⟩ := avoid (f := f) (g := g)
      (fun k ↦ hX k i) (fun k ↦ hY k i) hfx hgy (lin ..) (lin ..)
    refine ⟨X.updateCol i c, Y.updateCol i c, ⟨hX.update i hc,hf⟩, ⟨hY.update i hc,hg⟩,?_⟩
    intro j hj k
    by_cases h : j = i
    · simp [h]
    · rw [updateCol_ne h, updateCol_ne h]
      exact he j ((Finset.mem_insert.mp hj).resolve_left h) k

lemma joint_local (ha : HasRI (fun x ↦ w.v x ≤ 1) A) (hi : IntAt w A)
    (hb : HasRI (fun x ↦ w.v x ≤ 1) B) :
    ∃ Z, IntAt w Z ∧ A * Z = 1 ∧ 1 ≤ w.v (B * Z).det := by
  obtain ⟨X,Y,⟨hX,hx⟩,⟨_,hy⟩,he⟩ := joint_aux ha hb Finset.univ
  have : X = Y := Matrix.ext fun k i ↦ he i (Finset.mem_univ _) k
  subst Y
  have hd := (hi.mul hX).det.antisymm hx
  refine ⟨X * (A * X)⁻¹,hX.mul ((hi.mul hX).inv hd),?_,?_⟩
  · rw [← Matrix.mul_assoc, mul_nonsing_inv]
    refine isUnit_iff_ne_zero.mpr fun h ↦ ?_
    rw [h, map_zero] at hd
    exact zero_ne_one hd
  · suffices w.v (det ((B * X) * (A * X)⁻¹)) ≥ 1 by rwa [Matrix.mul_assoc] at this
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv, map_mul, map_inv₀, hd, inv_one, mul_one]
    exact hy

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Specialize.lean -/
/-!
# Specialize one entry while keeping determinants nonzero locally

We have many determinants, affine-linear in each entry of a
variable matrix, and a separate local witness for each. Prescribe
a value for one entry so that specializing all the witnesses in
that entry to that value (or anything in its residue class)
preserves all the successes. This works because there is at most
one forbidden residue per determinant.
-/

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI

open OAI.NumberTheory.RankCircuits  Matrix

variable {w : World} [Ultra w.v]

private lemma lt_diff {x y : ℂ} (hx : w.v x < 1) (hy : w.v y < 1) : w.v (x-y) < 1 := by
  rw [sub_eq_add_neg]
  exact lt_add hx (by simpa using hy)

private lemma affine_bad {D : ℂ → ℂ} {z : ℂ}
    (hz : w.v z ≤ 1) (hd : 1 ≤ w.v (D z))
    (ha : ∃ a, ∀ x, D x = D z + (x-z)*a)
    {x y : ℂ} (hx : w.v x ≤ 1) (hx' : w.v (D x) < 1) (hy' : w.v (D y) < 1) :
    w.v (x-y) < 1 := by
  obtain ⟨a,h⟩ := ha
  have h1 : 1 ≤ w.v a := by
    by_contra! hs
    have hm : w.v ((x-z)*a) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.v.nonneg _) (le_sub hx hz)).trans_lt hs
    have hlt := lt_diff hx' hm
    rw [h x, add_sub_cancel_right] at hlt
    exact hd.not_gt hlt
  have hxy : D x - D y = (x-y)*a := by rw [h x, h y]; ring
  have hlt := lt_diff hx' hy'
  rw [hxy, map_mul] at hlt
  exact (le_mul_of_one_le_right (w.v.nonneg _) h1).trans_lt hlt

private lemma many {τ : Type} [Fintype τ] (s : Finset ℂ)
    (hcard : Fintype.card τ < s.card)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w.v (x-y) = 1)
    (D : τ → ℂ → ℂ)
    (hw : ∀ t, ∃ z, w.v z ≤ 1 ∧ 1 ≤ w.v (D t z) ∧
      ∃ a, ∀ x, D t x = D t z + (x-z)*a) :
    ∃ r ∈ s, ∀ t x, w.v x ≤ 1 → w.v (x-r) < 1 → 1 ≤ w.v (D t x) := by
  by_contra! h
  choose t x hx hm hd using fun r : s ↦ h r r.property
  have inj : Function.Injective t := by
    intro r u e
    obtain ⟨z,hz,hg,ha⟩ := hw (t r)
    have hh := affine_bad hz hg ha (hx r) (hd r) (show w.v (D (t r) (x u)) < 1 by rw [e]; exact hd u)
    have he : (r:ℂ) - u = (x r - x u) - ((x r - r) - (x u - u)) := by ring
    have hlt : w.v ((r:ℂ) - u) < 1 := he ▸ lt_diff hh (lt_diff (hm r) (hm u))
    exact Subtype.ext (by_contra fun hne ↦ hlt.ne (hs _ r.property _ u.property hne))
  exact hcard.not_ge (by simpa using Fintype.card_le_of_injective t inj)

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- Change one entry. -/
public def put (Z : Matrix κ ι ℂ) (k : κ) (i : ι) (x : ℂ) : Matrix κ ι ℂ :=
  Matrix.of fun k' i' ↦ if k' = k ∧ i' = i then x else Z k' i'

variable [Fintype ι] [Fintype κ]

private lemma det_put (T : Matrix ι ι ℂ) (H : Matrix ι κ ℂ) (Z : Matrix κ ι ℂ)
    (k : κ) (i : ι) :
    ∃ a, ∀ x, (T + H * put Z k i x).det =
      (T + H * Z).det + (x-Z k i) * a := by
  let M := T + H * Z
  refine ⟨(M.updateCol i (H · k)).det, fun x ↦ ?_⟩
  let d := x - Z k i
  have he : T + H * put Z k i x = M.updateCol i ((M · i) + d • (H · k)) := by
    ext r c
    rw [Matrix.add_apply, Matrix.mul_apply]
    by_cases h : c = i
    · subst c
      rw [updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hu j : H r j * put Z k i x j i = H r j * Z j i + if j = k then d * H r k else 0 := by
        by_cases hj : j = k
        · subst j
          simp [put, d]
          ring
        · simp [put, hj]
      simp_rw [hu]
      simp [Finset.sum_add_distrib, M, Matrix.mul_apply, add_assoc]
    · rw [updateCol_ne h]
      simp [M, Matrix.mul_apply, put, h]
  rw [he, det_updateCol_add, updateCol_eq_self, det_updateCol_smul]

lemma specialize_entry {τ : Type} [Fintype τ] (s : Finset ℂ)
    (hcard : Fintype.card τ < s.card)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w.v (x-y) = 1)
    (T : τ → Matrix ι ι ℂ) (H : τ → Matrix ι κ ℂ) (Z : τ → Matrix κ ι ℂ)
    (h : ∀ t, IntAt w (Z t) ∧ 1 ≤ w.v (T t + H t * Z t).det)
    (k : κ) (i : ι) :
    ∃ r ∈ s, ∀ t x, w.v x ≤ 1 → w.v (x-r) < 1 →
      1 ≤ w.v (T t + H t * put (Z t) k i x).det := by
  apply many s hcard hs (fun t x ↦ (T t + H t * put (Z t) k i x).det)
  intro t
  have he : put (Z t) k i (Z t k i) = Z t := by
    ext l j
    simp +contextual [put]
  refine ⟨Z t k i,(h t).1 k i,?_⟩
  rw [he]
  exact ⟨(h t).2,det_put ..⟩

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Tile.lean -/
/-!
# Scaling up from the template

Write `H = R*e`. Besides the slack `q` already in the degree
`R+q`, allow `H` slack at the large scale. Then arbitrary jets can
be lifted if

  (R+q) * m ≤ H * (n-H),

with `m` the weight cutoff and `n` the degree.

To lift the monomial of index `d`:
* If its axial exponent is small (< H), the slack pays for
  representing the monomial directly.
* Otherwise, peel off `H` from that exponent, use the template, and
  recurse for the residual exponents at smaller scale. Correct the
  tail terms from the template by recursion at larger weights.

Use potential `n + m - weight d`. Each unit consumed gives budget
`stepCost`. This pays for peeling; a tail term with weight gain `Δ`
can use `Δ` times the budget. This is enough for coefficient
growth *and* a degree-dependent summation penalty (`charge`).
-/

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI.Alphabet

noncomputable section

open MvPowerSeries Finsupp Taylor

variable {R e q n m : ℕ}

public def Fits (R e q n m : ℕ) : Prop :=
  (R+q) * m + (R*e)^2 ≤ (R*e) * n

variable [NeZero e]

private lemma fits_peel (hr : 0 < R) (h : Fits R e q n (m + R*e)) :
    ∃ n', n = n' + (R+q) ∧ Fits R e q n' m := by
  unfold Fits at *
  rw [mul_add, add_right_comm, mul_comm (R+q) (R*e)] at h
  have hlo : R+q ≤ n :=
    Nat.le_of_mul_le_mul_left (show R*e*(R+q) ≤ R*e*n by omega) (mul_pos hr (NeZero.pos e))
  obtain ⟨n',hn'⟩ := Nat.exists_eq_add_of_le hlo
  rw [hn', add_comm _ n', mul_add (R*e) n'] at h
  exact ⟨n', by omega, Nat.le_of_add_le_add_right h⟩

variable {σ : Type} {z : σ}

private lemma fits_small (hr : 0 < R) (h : Fits R e q n m)
    {d : σ →₀ ℕ} (hd : weight (weights z e) d ≤ m) (hs : d z < R*e) :
    d.degree ≤ n := by
  apply Nat.le_of_mul_le_mul_left (c := R*e) _ (mul_pos hr (NeZero.pos e))
  rw [degree_decomp z d, mul_add]
  rw [wt_decomp] at hd
  refine le_trans (Nat.add_le_add ?_ ?_) h
  · rw [mul_assoc, mul_comm e]
    exact Nat.mul_le_mul (Nat.le_add_right ..) ((Nat.le_add_right ..).trans hd)
  · rw [sq]
    exact Nat.mul_le_mul_left _ hs.le

public def stepCost (σ : Type) [Fintype σ] (C L q e R : ℝ) : ℝ :=
  charge σ C (R+q) (setupCost σ C L q e R) (R*e + 1)

variable {ι : Type} [Fintype ι] [Fintype σ]
    {A : Alphabet ι σ} {C L : ℝ}

omit [NeZero e] in
lemma Axis.stepCost_nonneg (h : A.Axis z e q C L) (R : ℕ) :
    0 ≤ stepCost σ C L q e R :=
  charge_nonneg h.nonneg (by positivity) (h.setupCost_nonneg R) (by positivity)

omit [NeZero e] in
private lemma base_le (h : A.Axis z e q C L) (R : ℕ) :
    C ≤ stepCost σ C L q e R := by
  have hC := h.nonneg
  have h0 : C ≤ C * (R+q+(R*e + 1 : ℝ)) := by
    apply le_mul_of_one_le_right hC
    rw [← add_assoc, add_comm _ 1]
    exact le_add_of_nonneg_right (by positivity)
  unfold stepCost charge
  apply le_trans h0
  linarith only [h.setupCost_nonneg R, show 0 ≤ R*(e : ℝ) + 1 + Fintype.card σ by positivity]

private lemma tail_cost (h : A.Axis z e q C L)
    {d : σ →₀ ℕ} {k : ℕ} (hk : 0 < k)
    (hd : weight (weights z e) d = R*e + k) :
    charge σ C (R+q) (setupCost σ C L q e R) d.degree ≤ stepCost σ C L q e R * k := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  apply charge_scale hk' h.nonneg
  · exact le_mul_of_one_le_right (by positivity) hk'
  · exact le_mul_of_one_le_right (h.setupCost_nonneg R) hk'
  · have h1 := degree_le_weight (weights_pos z (NeZero.pos e)) d
    rw [hd] at h1
    exact_mod_cast h1.trans (show R*e+k ≤ (R*e+1)*k by
      rw [add_mul, one_mul]
      apply Nat.add_le_add_right
      exact Nat.le_mul_of_pos_right _ hk)

private lemma tile_aux (h : A.Axis z e q C L) (hr : 0 < R)
    (b : ℕ) (hfit : Fits R e q n m)
    {d : σ →₀ ℕ} (hd : weight (weights z e) d ≤ m)
    (hfuel : n + m ≤ b + weight (weights z e) d) :
    A.Jet n (stepCost σ C L q e R * b) (weights z e) m (monomial d 1) := by
  classical
  induction b using Nat.strong_induction_on generalizing n m d with
  | ind b ih =>
    rcases lt_or_ge (d z) (R*e) with hs | hs
    · have hp := h.toBasis.monomial (fits_small hr hfit hd hs)
      exact (hp.jet _ _).mono (mul_le_mul (base_le h R)
        (by exact_mod_cast (show n ≤ b by omega)) (by positivity) (h.stepCost_nonneg R))
    -- Peel the distinguished power and lift the template product.
    obtain ⟨μ,hμ⟩ := exists_add_of_le (single_le_iff.mpr hs)
    rw [add_comm] at hμ
    rw [hμ, map_add, wt_axis] at hd hfuel
    obtain ⟨g,hg,hgi⟩ := h.template R
    rw [Taylor.cut_eq_cut_iff] at hgi
    simp only [MvPowerSeries.coeff_monomial] at hgi
    rw [hμ]
    apply h.toGrowth.repair hg μ _ (by rw [hgi _ (wt_axis _ _ _).le, ite_eq_left rfl])
    · obtain ⟨m',hm⟩ : ∃ m', m = m' + R*e := ⟨m - R*e, by omega⟩
      subst m
      obtain ⟨n',hn,hfit'⟩ := fits_peel hr hfit
      subst n
      have hp := ih (b-1) (by omega) hfit' (d := μ) (by omega) (by omega)
      have hz (u : σ →₀ ℕ) (hu : weight (weights z e) u < R*e) : coeff u g = 0 := by
        rw [hgi _ hu.le, ite_eq_right]
        rintro rfl
        rw [wt_axis] at hu
        omega
      refine (hp.mul hg hz).mono ?_
      have hl : setupCost σ C L q e R ≤ stepCost σ C L q e R - 1 :=
        charge_lower h.nonneg (by positivity) (by positivity)
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      linarith only [hl]
    -- Correct higher-weight errors.
    · intro u hu hne hgu
      have hgain : R*e < weight (weights z e) u := by
        by_contra! hbad
        exact hgu ((hgi u hbad).trans (ite_eq_right hne))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hgain.le
      have hwt := map_add (weight (weights z e)) μ u
      have hp := ih (b-k) (by omega) hfit hu (by omega)
      refine hp.mono ?_
      rw [Nat.cast_sub (by omega : k ≤ b), Nat.cast_add]
      linarith only [tail_cost h (by omega) hk]

lemma Axis.tile (h : A.Axis z e q C L) (hr : 0 < R) (hfit : Fits R e q n m)
    {d : σ →₀ ℕ} (hd : weight (weights z e) d ≤ m) :
    A.Jet n (stepCost σ C L q e R * (n + m : ℝ)) (weights z e) m (monomial d 1) := by
  rw [← Nat.cast_add]
  exact tile_aux h hr _ hfit hd (Nat.le_add_right ..)

end

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI.Alphabet

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/RI/Dense.lean -/
/-!
# Dense packets with short representatives

Set the template degree parameter to `R = (q+1)*T`. The condition
`Fits` holds asymptotically at any fractional target `1 - 1/T`.
The per-step cost is `O(T³)` (we allow `T⁴` in the conclusion).
We insert the pole power as well to get interpolation for normalized
words.
-/

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI.Alphabet

open MvPowerSeries Taylor Filter

variable {e q T : ℕ}

private lemma eventually_fits (q m : ℕ) (he : 0 < e) (ht : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ N, T * N ≤ (T-1) * e * (m+n) →
      Fits ((q+1)*T) e q n N := by
  let R := (q+1)*T
  have hgap : (R+q)*(T-1)+1 ≤ T*R := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    dsimp [R]
    nlinarith
  filter_upwards [eventually_ge_atTop ((R+q)*((T-1)*e*m) + T*(R*e)^2)]
    with n hn N hN
  have h₁ := Nat.mul_le_mul_left (R+q) hN
  have h₂ := Nat.mul_le_mul_right (e*n) hgap
  change Fits R e q n N
  unfold Fits
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith only [h₁, h₂, hn.trans (Nat.le_mul_of_pos_left n he)]

private lemma fits_bound {R n N : ℕ} (hr : 0 < R) (h : Fits R e q n N) :
    N ≤ e*n := by
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [← mul_assoc]
  refine le_trans ?_ h
  exact le_trans (Nat.mul_le_mul_right N (Nat.le_add_right R q)) (Nat.le_add_right ..)

variable {σ : Type} [Fintype σ]

private lemma stepCost_scale {C L q e x t : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hq : 0 ≤ q) (he : 0 ≤ e) (hx : 0 ≤ x) (ht : 1 ≤ t) :
    stepCost σ C L q e (x*t) ≤ stepCost σ C L q e x * t^4 := by
  have ha : x*t + q ≤ (x+q)*t := by nlinarith
  have hb : x*t + 1 ≤ (x+1)*t := by linarith
  have hc : x*t*e + 1 ≤ (x*e+1)*t := by linarith
  have ht2 : t ≤ t^2 := le_self_pow₀ ht (by decide)
  have ht4 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have htax : tax σ C L q e (x*t) ≤ tax σ C L q e x * t^2 := by
    apply charge_scale (ht.trans ht2) hC
    · exact ha.trans (by gcongr)
    · rw [mul_assoc, ← mul_pow]
      gcongr
    · rw [mul_right_comm]
      gcongr ?_ * ?_
  apply charge_scale (ht.trans ht4) hC
  · exact ha.trans (by gcongr)
  · unfold setupCost
    have hb' : x*t + 1 ≤ (x+1)*t^2 := hb.trans (by gcongr)
    have hp : 0 ≤ tax σ C L q e x := by unfold tax charge; positivity
    exact (mul_le_mul htax hb' (by positivity) (by positivity)).trans (le_of_eq (by ring))
  · exact hc.trans (by gcongr)

variable {ι : Type} [Fintype ι] {A : Alphabet ι σ} {C L B : ℝ} {z : σ} [NeZero e]

/-- Short representatives for a dense packet multiplied by
a short word power (allowing for normalization). -/
lemma Axis.dense (h : A.Axis z e q C L) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) (f : MvPowerSeries σ ℂ), A.K ≤ K → (A.enlarge K).Spells 1 B f →
      ∀ m T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
      ∀ N, T * N ≤ (T-1) * e * (m+n) →
      ∀ d, (A.enlarge K).Jet n (c * T^4 * n) (weights z e) N (MvPowerSeries.monomial d 1 * f^n) := by
  let c₁ := stepCost σ C L q e ((q+1 : ℕ) : ℝ)
  let c₂ := charge σ C 1 B e
  have hc₁ : 0 ≤ c₁ := h.stepCost_nonneg _
  have hc₂ : 0 ≤ c₂ := charge_nonneg h.nonneg zero_le_one hB (by positivity)
  refine ⟨c₁*(1+e) + c₂, by positivity, ?_⟩
  intro K f hK hf m T ht
  filter_upwards [eventually_fits q m (NeZero.pos e) ht, eventually_ge_atTop 1]
    with n hfit hn N hN d
  have hr : 0 < (q+1)*T := by positivity
  apply (h.toGrowth.enlarge hK).lift (hf.pow n)
  intro u hu
  refine ((h.tile hr (hfit N hN) hu).enlarge hK).mono ?_
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hb := fits_bound hr (hfit N hN)
  have hd : u.degree ≤ N := by
    rw [map_add] at hu
    exact (degree_le_weight (weights_pos z (NeZero.pos e)) u).trans (by omega)
  rw [le_sub_iff_add_le]
  conv_rhs => rw [add_mul, add_mul]
  apply add_le_add
  · have hs : stepCost σ C L q e (((q+1)*T : ℕ) : ℝ) ≤ c₁ * T^4 := by
      rw [Nat.cast_mul]
      exact stepCost_scale h.nonneg h.nn (by positivity) (by positivity) (by positivity) ht'
    have hn' : (n : ℝ) + N ≤ (1+e : ℝ) * n := by
      rw [add_mul, one_mul]
      gcongr
      exact_mod_cast hb
    exact (mul_le_mul hs hn' (by positivity) (by positivity)).trans (le_of_eq (by ring))
  · refine le_trans (b := c₂*n) (charge_scale (by exact_mod_cast hn) h.nonneg
      (by rw [one_mul]) le_rfl (by exact_mod_cast hd.trans hb)) ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc₂ (one_le_pow₀ ht')) (by positivity)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI.Alphabet
