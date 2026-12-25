import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.RamifiedEstimate

-- BlockIndices

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open NumberField Height Real Finset
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {K : Type} [Field K]
    {α : Type} [Fintype α] {s n ν : ℕ} {V B F R : ℝ} {Δ : ℤ}
    {u : ι → K} {t : ι → ℤ} {w : κ → K} {b : κ → ℤ}
    {a : Fin ν → ι → ℤ} {c : Fin ν → ℤ}

lemma reindex (hi : Independent u) (e : κ ≃ ι) : Independent (u ∘ e) := by
  intro y hy
  have he : ∏ i, u i ^ (y ∘ e.symm) i = 1 := by
    rw [← e.prod_comp]
    simpa [Function.comp] using hy
  funext i
  simpa using congrFun (hi _ he) (e i)

lemma split_index (j : κ ↪ ι) :
    ∃ e : κ ⊕ Fin (Fintype.card ι - Fintype.card κ) ≃ ι, ∀ i, e (.inl i) = j i := by
  classical
  let A := {i // i ∈ Set.range j}
  let D := {i // i ∉ Set.range j}
  let f : κ ≃ A := Equiv.ofInjective j j.injective
  let e : κ ⊕ D ≃ ι := (Equiv.sumCongr f (Equiv.refl _)).trans
    (Equiv.sumCompl (fun i ↦ i ∈ Set.range j))
  have hh : Fintype.card D = Fintype.card ι - Fintype.card κ := by
    have he := Fintype.card_congr e
    rw [Fintype.card_sum] at he
    omega
  exact ⟨(Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hh).symm).trans e,
    fun i ↦ rfl⟩

lemma left_indep (hi : Independent (Sum.elim u w)) : Independent u := by
  intro y hy
  have he : ∏ i, Sum.elim u w i ^ Sum.elim y (fun _ ↦ (0:ℤ)) i = 1 := by
    rw [Fintype.prod_sum_type]
    simp [hy]
  exact funext fun i ↦ congrFun (hi _ he) (.inl i)

lemma left_powers (hu : ∀ i, u i ≠ 0) (hi : Independent (Sum.elim u w))
    (ha : Independent (powers u a)) : Independent (Sum.elim (powers u a) w) := by
  intro y hy
  let l := fun i ↦ y (.inl i)
  let r := fun i ↦ y (.inr i)
  let z := ∑ i, l i • a i
  rw [Fintype.prod_sum_type] at hy
  change (∏ i, powers u a i ^ l i) * (∏ i, w i ^ r i) = 1 at hy
  rw [composite hu] at hy
  have hz : ∏ i, Sum.elim u w i ^ Sum.elim z r i = 1 := by
    rw [Fintype.prod_sum_type]
    exact hy
  have h0 : z = 0 := funext fun i ↦ congrFun (hi _ hz) (.inl i)
  have h1 : l = 0 := by
    apply ha
    rw [composite hu]
    change ∏ i, u i ^ z i = 1
    simp [h0]
  funext i
  cases i with
  | inl i => exact congrFun h1 i
  | inr i => exact congrFun (hi _ hz) (.inr i)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- BlockLift

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open NumberField Height Real Finset
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {K : Type} [Field K]
    {α : Type} [Fintype α] {s n ν : ℕ} {V B F R : ℝ} {Δ : ℤ}
    {u : ι → K} {t : ι → ℤ} {w : κ → K} {b : κ → ℤ}
    {a : Fin ν → ι → ℤ} {c : Fin ν → ℤ}

variable [NumberField K] {B' : ℝ}

lemma extend {v : α → K} {y : α → ℤ} (e : ι ⊕ κ ≃ α)
    (eu : ∀ i, v (e (.inl i)) = u i) (et : ∀ i, y (e (.inl i)) = t i)
    (hu : ∀ i, v i ≠ 0) (hi : Independent v) (hy : ∀ i, |(y i:ℝ)| ≤ B)
    (hr : Reduced u t ν (F * ∏ i, ht u i) B' (powers u a) c Δ)
    (hb : B * |(Δ:ℝ)| ≤ B') (hn : ν + Fintype.card κ = n) :
    ∃ w b, Reduced v y n (F * ∏ i, ht v i) B' w b Δ := by
  let f : Fin n ≃ Fin ν ⊕ κ := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,hn])).symm
  let x := fun i : κ ↦ v (e (.inr i))
  let z := fun i : κ ↦ y (e (.inr i))
  have h0 : ∀ i, u i ≠ 0 := fun i ↦ eu i ▸ hu _
  have h1 : Independent (Sum.elim u x) := by
    have he : Sum.elim u x = v ∘ e := by
      funext i
      cases i with
      | inl i => exact (eu i).symm
      | inr i => rfl
    rw [he]
    exact reindex hi _
  let g := Sum.elim (powers u a) x
  let d := Sum.elim c (fun i ↦ z i * Δ)
  refine ⟨g ∘ f,d ∘ f,hr.ne,?_,reindex (left_powers h0 h1 hr.indep) f,?_,?_,?_⟩
  · intro i
    change g (f i) ≠ 0
    cases f i with
    | inl i => exact hr.nonzero _
    | inr i => exact hu _
  · change ∏ i, g (f i) ^ d (f i) = _
    rw [f.prod_comp (fun i ↦ g i ^ d i),Fintype.prod_sum_type,← e.prod_comp,Fintype.prod_sum_type]
    simp only [g,d,Sum.elim_inl,Sum.elim_inr,hr.identity,eu,et,mul_zpow]
    congr 1
    exact prod_factor x (c := fun i ↦ z i * Δ) (t := z) (fun i ↦ rfl)
  · change ∏ i, logHeight₁ (g (f i)) ≤ _
    rw [f.prod_comp (fun i ↦ logHeight₁ (g i)),Fintype.prod_sum_type,← e.prod_comp,
      Fintype.prod_sum_type,← mul_assoc]
    simp only [g,Sum.elim_inl,Sum.elim_inr,ht,eu]
    exact mul_le_mul_of_nonneg_right hr.height (prod_nonneg fun _ _ ↦ zero_le_logHeight₁ _)
  · intro i
    change |(d (f i):ℝ)| ≤ B'
    cases f i with
    | inl i => exact hr.coeff _
    | inr i =>
      change |((z i * Δ:ℤ):ℝ)| ≤ B'
      rw [Int.cast_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_right (hy _) (abs_nonneg _)).trans hb
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- BlockDet

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset NumberField Height Real
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {l a : Fin ν → ι → ℤ} {f : Fin ν → ι}
  {K : Type} [Field K] {u : ι → K} {t : ι → ℤ}

variable [NumberField K]

lemma det_bound {H : ι → ℝ} (hH : ∀ j, 0 < H j)
    (hp : ∏ i, ‖proj H f (a i)‖ ≤ |(mat l H f).det|) :
    |((square a f).det:ℝ)| ≤ ν.factorial * minor l f := by
  have hh := abs_det_mul_prod_le ((square a f).map (fun z : ℤ ↦ (z:ℝ)))
    (H ∘ f) (fun i ↦ ‖proj H f (a i)‖) (fun j ↦ (hH _).le) (by
      intro j i
      simpa [square,proj,Real.norm_eq_abs,abs_mul,abs_of_pos (hH _)] using
        norm_le_pi_norm (proj H f (a i)) j)
  rw [← Int.cast_det,Fintype.card_fin] at hh
  have h1 : ∏ i, ‖proj H f (a i)‖ ≤ minor l f * ∏ i, H (f i) := by
    rw [minor_eq]
    rw [det_mat,abs_mul,abs_of_pos (prod_pos (fun i _ ↦ hH _))] at hp
    simpa using hp
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) (f := H ∘ f) fun _ _ ↦ hH _)
  rw [mul_assoc (ν.factorial:ℝ)]
  exact hh.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem reduce_det [NeZero ν] (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hl : LinearIndependent ℤ l) (htl : t ∈ Submodule.span ℤ (Set.range l))
    {X : ℝ} (htX : ∀ j, |(t j:ℝ)| * ht u j ≤ X) :
    ∃ (f : Fin ν ↪ ι) (a : Fin ν → ι → ℤ) (b : Fin ν → ℤ) (Δ : ℤ),
      (∀ i, a i ∈ Submodule.span ℤ (Set.range l)) ∧
      |(Δ:ℝ)| ≤ ν.factorial * minor l f ∧
      Reduced u t ν (((Fintype.card ι:ℝ)*ν)^ν * (minor l f * ∏ k, ht u (f k)))
        (ν.factorial * X * minor l f * (36 * Module.finrank ℚ K)) (powers u a) b Δ := by
  obtain ⟨f,hf⟩ := exists_maximal hl (ht_pos hu hi)
  obtain ⟨a,hs,ha,hp⟩ := hf.short
  refine ⟨f,a,_,_,hs,det_bound (ht_pos hu hi) hp,nonsingular ha,fun i ↦ prod_ne_zero_iff.mpr (fun j _ ↦ zpow_ne_zero _ (hu j)),
    independent_powers hu hi (independent ha),lift_powers hu (hf.lift (ht_pos hu hi) htl hs),?_,?_⟩
  · have hp' : ∏ i, ‖proj (ht u) f (a i)‖ ≤ minor l f * ∏ k, ht u (f k) := by
      rw [minor_eq]
      rw [det_mat,abs_mul,abs_of_pos (prod_pos (fun i _ ↦ ht_pos hu hi _))] at hp
      simpa using hp
    refine le_trans (prod_le_prod₀ (fun i _ ↦ zero_le_logHeight₁ _) (fun i _ ↦ hf.height hs i)) ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hp' (by positivity)
  · intro i
    have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hh := coeff_bound (ht_pos hu hi) htX hp i
    have hl := proj_floor hu hi (ha.ne_zero i)
    have h := (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans hh
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
    exact h
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- BlockNonunit

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open Finset NumberField Height Real
noncomputable section
variable {ι : Type} [Fintype ι] {ν : ℕ} {l a : Fin ν → ι → ℤ} {f : Fin ν → ι}
  {K : Type} [Field K] {u : ι → K} {t : ι → ℤ}

variable [NumberField K] (v : FinitePlace K)

theorem nonunit_det [NeZero ν] (hn : Fintype.card ι = ν+1)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : v (∏ i, u i ^ t i) = 1) (hnv : ¬ ∀ i, v (u i) = 1)
    {B R : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |(t i:ℝ)| ≤ B) (hR : ∀ i, ht u i ≤ R) :
    ∃ (a : Fin ν → ι → ℤ) (b : Fin ν → ℤ) (Δ : ℤ), |(Δ:ℝ)| ≤ ν.factorial * (2*R) ∧
      Reduced u t ν (((Fintype.card ι:ℝ)*ν)^ν * (2 * ∏ i, ht u i))
        (ν.factorial * (B * R) * (2*R) * (36 * Module.finrank ℚ K)) (powers u a) b Δ := by
  classical
  let c := fun i ↦ ord v (u i)
  obtain ⟨j,hj⟩ := not_forall.mp hnv
  have hc : c j ≠ 0 := fun he ↦ hj (by rw [place_zpow v (hu j),show ord v (u j) = 0 from he,neg_zero,zpow_zero])
  obtain ⟨l,z,hl,hs,hz,hw⟩ := basis_kernel ⟨j,hc⟩ hn
  have hk : t ∈ Submodule.span ℤ (Set.range l) := by
    rw [hs]
    exact LinearMap.mem_ker.mpr (ord_relation v hu hv)
  have hR' := (ht_pos hu hi j).trans_le (hR j)
  obtain ⟨f,a,b,Δ,ha,hΔ,hr⟩ := reduce_det hu hi hl hk (X := B * R)
    (fun i ↦ mul_le_mul (hb i) (hR i) (ht_pos hu hi i).le hB)
  obtain ⟨e,he⟩ := complete hn f
  have hm : minor l f ≤ 2 * ht u (e 0) := by
    have hm := kernel_minor hs hz hw e
    rw [show (fun i ↦ e i.succ) = ⇑f from funext he] at hm
    exact hm.trans (ord_le_height v (hu _))
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (hR _) (by norm_num))
  refine ⟨a,b,Δ,hΔ.trans (mul_le_mul_of_nonneg_left hm' (by positivity)),hr.mono ?_ ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right hm (prod_nonneg fun _ _ ↦ (ht_pos hu hi _).le)).trans_eq ?_
    rw [← e.prod_comp (ht u),Fin.prod_univ_succ,mul_assoc]
    simp_rw [he]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity)) (by positivity)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- BlockBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


noncomputable def blockFactor (s d : ℕ) (V : ℝ) :=
  9216 * (d:ℝ)^3 * (N s d * P s d V)^2

lemma blockFactor_bounds {s d q : ℕ} {V : ℝ} (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q)
    (hV : 0 < V) (hr : 1 ≤ N (s+1) d * P (s+1) d V) :
    1 ≤ blockFactor (s+1) d V ∧
    256 * (d:ℝ)^3 * blockFactor (s+1) d V ≤ (M (s+1) d q * P (s+1) d V)^2 := by
  unfold blockFactor
  constructor
  · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd')) (one_le_pow₀ hr)
  have hp : 0 < P (s+1) d V := by unfold P;positivity
  have hn := N_pos (s+1) hd
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (M_large hs hd hq) hp.le) 2)
  linarith only [show 0 ≤ (d:ℝ)^6 * (N (s+1) d * P (s+1) d V)^2 by positivity]

theorem Violation.block_smaller {ι : Type} [Fintype ι] {ν : ℕ}
    (h : Violation v s u b z B δ) (j : ι ↪ Fin (s-1)) (hn : Fintype.card ι = ν+1)
    {a : Fin ν → ι → ℤ} {c : Fin ν → ℤ} {Δ : ℤ}
    (hΔ : |(Δ:ℝ)| ≤ blockFactor s (Module.finrank ℚ K) (∏ i, ht u i))
    (hr : Reduced (u ∘ j) (b ∘ j) ν
      (256*(Module.finrank ℚ K:ℝ)^2 * ∏ i, ht (u ∘ j) i)
      (blockFactor s (Module.finrank ℚ K) (∏ i, ht u i)*B) (powers (u ∘ j) a) c Δ) :
    Counter v (s-1) := by
  let d := Module.finrank ℚ K
  let V := ∏ i, ht u i
  let F := blockFactor s d V
  have hd : 0 < d := Module.finrank_pos
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have h4 := h.four
  have hs : 2 ≤ s-1 := by omega
  have hs' : s-1+1 = s := by omega
  have hh := blockFactor_bounds (V := V) hs hd (normQ_gt v) hV
  rw [hs'] at hh
  obtain ⟨hf,hf'⟩ := hh (prod_control h.nonzero h.indep).1
  have hF : 0 < F := zero_lt_one.trans_le hf
  obtain ⟨e,he⟩ := split_index j
  have hk := Fintype.card_le_of_injective _ j.injective
  rw [Fintype.card_fin] at hk
  obtain ⟨w,y,hw⟩ := Short.extend (n := s-1-1) e
    (fun i ↦ congrArg u (he i)) (fun i ↦ congrArg b (he i)) h.nonzero h.indep h.bounded hr
    ((mul_le_mul_of_nonneg_left hΔ (zero_le_one.trans h.large)).trans_eq (mul_comm ..))
    (by simp only [Fintype.card_fin];omega)
  have hW : 0 < ∏ i, logHeight₁ (w i) := prod_pos (fun i _ ↦ ht_pos hw.nonzero hw.indep i)
  have hb := dimension_budget hs hd (normQ_gt v) h.pos h.small hV hW hw.height h.large hf
  rw [hs'] at hb
  have he' := h.transfer (ν := s-1-1) (by omega) hw (one_le_mul_of_one_le_of_one_le hf h.large)
    (div_pos h.pos hF) ((div_le_self h.pos.le hf).trans h.small)
    (by rw [Nat.sub_add_cancel (show 1 ≤ s-1 by omega)];exact hb hf')
  have ht : Counter v (s-1-1+1) := ⟨w,y,z^Δ,F*B,δ/F,he'⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ s-1 by omega)] at ht
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- SparseDescent

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

variable {ι : Type} [Fintype ι] {ν : ℕ}

theorem Violation.sparse_nonunit (h : Violation v s u b z B δ)
    (j : ι ↪ Fin (s-1)) (hn : Fintype.card ι = ν+1) (hν : 0 < ν)
    (hp : permits (Fintype.card ι) (Module.finrank ℚ K))
    (hv : v (∏ i, u (j i) ^ b (j i)) = 1) (hnv : ¬ ∀ i, v (u (j i)) = 1) :
    Counter v (s-1) := by
  let d := Module.finrank ℚ K
  let V := ∏ i, ht u i
  let R := N s d * P s d V
  have hd : 0 < d := Module.finrank_pos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hB := h.large
  have h0 : ∀ i, (u ∘ j) i ≠ 0 := fun i ↦ h.nonzero _
  have hi : Independent (u ∘ j) := by
    obtain ⟨e,he⟩ := split_index j
    let w := fun i ↦ u (e (.inr i))
    have h1 : Sum.elim (u ∘ j) w = u ∘ e := by
      funext i
      cases i with
      | inl i => exact congrArg u (he i).symm
      | inr i => rfl
    apply left_indep (w := w)
    rw [h1]
    exact reindex h.indep _
  have : NeZero ν := ⟨hν.ne'⟩
  obtain ⟨hR,hR',_⟩ := prod_control (s := s) h.nonzero h.indep
  change 1 ≤ R at hR
  obtain ⟨a,c,Δ,hΔ,hr⟩ := nonunit_det (t := b ∘ j) (R := R) v hn h0 hi hv hnv
    (zero_le_one.trans hB) (fun i ↦ h.bounded _) (fun i ↦ hR' _)
  unfold permits at hp
  rw [show Fintype.card ι - 1 = ν by omega] at hp
  have hp' : ((Fintype.card ι:ℝ)*ν)^ν ≤ 128*(d:ℝ)^2 := by exact_mod_cast hp
  have hf : (ν.factorial:ℝ) ≤ 128*(d:ℝ)^2 := by
    exact_mod_cast (Nat.factorial_le_pow ν).trans ((Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (show 0 < Fintype.card ι by omega)) _).trans hp)
  apply h.block_smaller j hn (a := a) (c := c) (Δ := Δ)
  · change _ ≤ 9216*(d:ℝ)^3 * R^2
    refine hΔ.trans ?_
    have hh : (d:ℝ)^2 * R ≤ d^3*R^2 := mul_le_mul (pow_le_pow_right₀ hd' (by decide))
      (le_self_pow₀ hR (by decide)) (by positivity) (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hf (show 0 ≤ R by positivity),
      show 0 ≤ (d:ℝ)^3*R^2 by positivity]
  refine hr.mono ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right hp' (show 0 ≤ ∏ i, ht (u ∘ j) i from
      prod_nonneg (fun _ _ ↦ zero_le_logHeight₁ _))]
  · change (ν.factorial:ℝ)*(B*R)*(2*R)*(36*d) ≤ 9216*(d:ℝ)^3*R^2*B
    linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ B*R^2*d by positivity)]

theorem Violation.support_descent (h : Violation v s u b z B δ)
    (j : ι ↪ Fin (s-1)) (hn : Fintype.card ι = ν+1) (hν : 0 < ν)
    (hp : permits (Fintype.card ι) (Module.finrank ℚ K))
    (hout : ∀ i ∉ Set.range j, v (u i) = 1) (hnv : ¬ ∀ i, v (u i) = 1) :
    Counter v (s-1) := by
  obtain ⟨e,he⟩ := split_index j
  apply h.sparse_nonunit j hn hν hp
  · have hv := h.data.2.2
    rw [← e.prod_comp,Fintype.prod_sum_type] at hv
    have h1 (i) : v (u (e (.inr i))) = 1 := by
      apply hout
      rintro ⟨k,hk⟩
      exact Sum.inl_ne_inr (e.injective ((he k).trans hk))
    simp only [he,map_mul,map_prod,map_zpow₀,h1,one_zpow,prod_const_one,mul_one] at hv
    simpa only [map_prod,map_zpow₀] using hv
  · intro ha
    apply hnv
    intro i
    by_cases hi : i ∈ Set.range j
    · obtain ⟨k,rfl⟩ := hi
      exact ha k
    exact hout i hi
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- DropZero

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


theorem Violation.drop_zero (h : Violation v s u b z B δ)
    {i : Fin (s-1)} (hi : b i = 0) : Counter v (s-1) := by
  let j : Fin 1 ↪ Fin (s-1) := ⟨fun _ ↦ i,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let a : Fin 0 → Fin 1 → ℤ := 0
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hV : 0 < ∏ i, ht u i := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have hs := h.four
  have hh := blockFactor_bounds (V := ∏ i, ht u i) (show 2 ≤ s-1 by omega) hd (normQ_gt v) hV
  rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at hh
  have hf := (hh (prod_control h.nonzero h.indep).1).1
  refine h.block_smaller (ν := 0) j (Fintype.card_fin _) (a := a) (c := 0) (Δ := 1)
    (by simpa) ⟨one_ne_zero,fun i ↦ Fin.elim0 i,?_,?_,?_,fun i ↦ Fin.elim0 i⟩
  · exact fun _ _ ↦ funext (fun i ↦ Fin.elim0 i)
  · simp only [Fintype.prod_empty,Fin.prod_univ_one]
    change 1 = (u i ^ b i) ^ (1:ℤ)
    simp [hi]
  · rw [Fin.prod_univ_one]
    simp only [Fintype.prod_empty,Function.comp_apply,ht]
    have hh := (div_le_iff₀ (by positivity)).mp
      (height_floor _ (h.nonzero i) (h.indep.not_root i))
    have hd1 : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hd
    change 1 ≤ _ * logHeight₁ (u i)
    linarith only [hh, mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 (by decide : (2:ℕ) ≠ 0))
      (zero_le_logHeight₁ (u i)),mul_nonneg (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))
        (zero_le_logHeight₁ (u i))]

theorem MinimalFailure.active (h : MinimalFailure v s u b z B δ) (i : Fin (s-1)) : b i ≠ 0 := by
  have hs := h.size
  exact fun hi ↦ h.minimal _ (by omega : s-1 < s) (h.toViolation.drop_zero hi)

theorem estimate_triple_zero {u : Fin 3 → K} {b : Fin 3 → ℤ}
    (v : FinitePlace K) (hn : ∃ i, b i = 0)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U 4 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  have h : Violation v 4 u b z B δ := ⟨by decide,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩
  obtain ⟨i,hi⟩ := hn
  obtain ⟨_,_,_,_,_,hh⟩ := h.drop_zero hi
  exact hh.pair rfl
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- SupportCount

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


def nonunitCount (v : FinitePlace K) {ι : Type} (u : ι → K) :=
  Nat.card {i // v (u i) ≠ 1}

lemma MinimalFailure.many (h : MinimalFailure v s u b z B δ) (hn : ¬ ∀ i, v (u i) = 1) :
    4 ≤ nonunitCount v u ∧ ¬ permits (nonunitCount v u) (Module.finrank ℚ K) := by
  classical
  let A := {i // v (u i) ≠ 1}
  let j : A ↪ Fin (s-1) := ⟨Subtype.val,Subtype.val_injective⟩
  have hs := h.size
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hx : ∃ k, k ≠ i ∧ v (u k) ≠ 1 := by
    by_contra! hh
    have hr := ord_relation v h.nonzero h.toViolation.data.2.2
    rw [sum_eq_single i] at hr
    · have ho := (mul_eq_zero.mp hr).resolve_left (h.active i)
      exact hi (by rw [place_zpow v (h.nonzero i),ho,neg_zero,zpow_zero])
    · intro k _ hk
      have he := neg_log_eq v (h.nonzero k)
      rw [hh k hk,log_one,neg_zero] at he
      have ho : ord v (u k) = 0 := by
        exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (logQ_pos v).ne'
      rw [ho,mul_zero]
    · simp
  obtain ⟨k,hki,hk⟩ := hx
  let x : A := ⟨i,hi⟩
  let y : A := ⟨k,hk⟩
  have h2 : 1 < Fintype.card A :=
    Fintype.one_lt_card_iff.mpr ⟨y,x,fun he ↦ hki (congrArg Subtype.val he)⟩
  have hnp : ¬ permits (Fintype.card A) (Module.finrank ℚ K) := by
    intro hp
    apply h.minimal (s-1) (by omega)
    refine h.toViolation.support_descent (ν := Fintype.card A-1) j (by omega) (by omega) hp ?_ hn
    intro i hi
    by_contra hv
    exact hi ⟨⟨i,hv⟩,rfl⟩
  have hc : nonunitCount v u = Fintype.card A := Nat.card_eq_fintype_card
  rw [hc]
  refine ⟨?_,hnp⟩
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_contra! hlt
  apply hnp
  rcases show Fintype.card A = 2 ∨ Fintype.card A = 3 by omega with he|he
  · rw [he]
    unfold permits
    norm_num
    have := Nat.one_le_pow 2 (Module.finrank ℚ K) hd
    omega
  · rw [he]
    exact three_permits hd
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- FusePair

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


theorem Violation.fuse (h : Violation v s u b z B δ) (j : Fin 2 ↪ Fin (s-1))
    (t : Fin 2 → ℤ) (g : ℤ) (ht : t ≠ 0) (hg : |(g:ℝ)| ≤ B)
    (he : ∀ i, b (j i) = t i * g)
    (hc : logHeight₁ (∏ i, u (j i) ^ t i) ≤
      256*(Module.finrank ℚ K:ℝ)^2 * ∏ i, logHeight₁ (u (j i))) :
    Counter v (s-1) := by
  let a : Fin 1 → Fin 2 → ℤ := fun _ ↦ t
  have hV : 0 < ∏ i, Short.ht u i := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hs := h.four
  have hh := blockFactor_bounds (V := ∏ i, Short.ht u i) (show 2 ≤ s-1 by omega) hd (normQ_gt v) hV
  rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at hh
  have hf := (hh (prod_control h.nonzero h.indep).1).1
  have hi : Independent (u ∘ j) := by
    obtain ⟨e,he⟩ := split_index j
    let w := fun i ↦ u (e (.inr i))
    have h1 : Sum.elim (u ∘ j) w = u ∘ e := by
      funext i
      cases i with
      | inl i => exact congrArg u (he i).symm
      | inr i => rfl
    apply left_indep (w := w)
    rw [h1]
    exact reindex h.indep _
  have ha : LinearIndependent ℤ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    rw [Fin.sum_univ_one] at hx
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ht
    have he' : x 0 * t k = 0 := congrFun hx k
    rw [show i = 0 from Subsingleton.elim ..]
    exact (mul_eq_zero.mp he').resolve_right hk
  refine h.block_smaller (ν := 1) j (Fintype.card_fin _) (a := a) (c := fun _ ↦ g) (Δ := 1)
    (by simpa) ⟨one_ne_zero,fun i ↦ prod_ne_zero_iff.mpr (fun _ _ ↦ zpow_ne_zero _ (h.nonzero _)),
      independent_powers (fun _ ↦ h.nonzero _) hi ha,?_,?_,?_⟩
  · rw [Fin.prod_univ_one,zpow_one]
    exact (prod_factor (u ∘ j) (c := b ∘ j) he).symm
  · rw [Fin.prod_univ_one]
    exact hc
  · intro i
    exact hg.trans (le_mul_of_one_le_left (zero_le_one.trans h.large) hf)

lemma Violation.fuse_short (h : Violation v s u b z B δ) (j : Fin 2 ↪ Fin (s-1))
    (t : Fin 2 → ℤ) (g : ℤ) (ht : t ≠ 0) (hg : |(g:ℝ)| ≤ B)
    (he : ∀ i, b (j i) = t i * g)
    (hc : (t 0).natAbs + (t 1).natAbs ≤ 7*Module.finrank ℚ K) :
    Counter v (s-1) := by
  apply h.fuse j t g ht hg he
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  let d := Module.finrank ℚ K
  have H (i : Fin 2) : 1 ≤ logHeight₁ (u (j i)) * (36*(d:ℝ)) :=
    (div_le_iff₀ (by positivity)).mp (height_floor _ (h.nonzero _) (h.indep.not_root _))
  have hn : ((t 0).natAbs:ℝ) + (t 1).natAbs ≤ 7*(d:ℝ) := by exact_mod_cast hc
  have h0 := zero_le_logHeight₁ (u (j 0))
  have h1 := zero_le_logHeight₁ (u (j 1))
  refine (logHeight₁_prod_le _ _).trans ?_
  rw [Fin.sum_univ_two,Fin.prod_univ_two,logHeight₁_zpow,logHeight₁_zpow]
  change _ ≤ 256*(d:ℝ)^2*_
  linarith only [mul_le_mul_of_nonneg_left (H 0)
      (show 0 ≤ ((t 1).natAbs:ℝ)*logHeight₁ (u (j 1)) by positivity),
    mul_le_mul_of_nonneg_left (H 1)
      (show 0 ≤ ((t 0).natAbs:ℝ)*logHeight₁ (u (j 0)) by positivity),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ (d:ℝ)*logHeight₁ (u (j 0))*logHeight₁ (u (j 1)) by positivity),
    show 0 ≤ (d:ℝ)^2 * logHeight₁ (u (j 0)) * logHeight₁ (u (j 1)) by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Separated

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


theorem MinimalFailure.separated (h : MinimalFailure v s u b z B δ)
    (j : Fin 2 ↪ Fin (s-1)) (t : Fin 2 → ℤ) (g : ℤ)
    (he : ∀ i, b (j i) = t i * g) :
    7*Module.finrank ℚ K < (t 0).natAbs + (t 1).natAbs ∧
    256*(Module.finrank ℚ K:ℝ)^2 * (∏ i, logHeight₁ (u (j i))) <
      logHeight₁ (∏ i, u (j i) ^ t i) := by
  have ht : t 0 ≠ 0 := fun hz ↦ h.active (j 0) (by rw [he,hz,zero_mul])
  have ht' : t ≠ 0 := fun hz ↦ ht (by simp [hz])
  have hg : |(g:ℝ)| ≤ B := by
    have hh := h.bounded (j 0)
    rw [he,Int.cast_mul,abs_mul] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |(t 0:ℝ)| by
      exact_mod_cast Int.one_le_abs ht)).trans hh
  have hs := h.size
  have hm := h.minimal (s-1) (by omega)
  exact ⟨lt_of_not_ge (fun hc ↦ hm (h.toViolation.fuse_short j t g ht' hg he hc)),
    lt_of_not_ge (fun hc ↦ hm (h.toViolation.fuse j t g ht' hg he hc))⟩

theorem estimate_triple_short_pair {u : Fin 3 → K} {b : Fin 3 → ℤ}
    (v : FinitePlace K) (j : Fin 2 ↪ Fin 3) (t : Fin 2 → ℤ) (g : ℤ)
    (he : ∀ i, b (j i) = t i * g)
    (hc : (t 0).natAbs + (t 1).natAbs ≤ 7*Module.finrank ℚ K)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U 4 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! hh
  have h : Violation v 4 u b z B δ := ⟨by decide,hu,hi,hz,hB,hb,hy,hδ,hδ',hh⟩
  have hm : MinimalFailure v 4 u b z B δ := by
    refine ⟨h,?_⟩
    rintro n hn ⟨_,_,_,_,_,h'⟩
    exact hn.not_ge h'.four
  exact hc.not_gt (hm.separated j t g he).1
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- SupportJump

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


lemma Violation.jump {ν : ℕ} {w : Fin ν → K} {c : Fin ν → ℤ} {Δ : ℤ}
    (h : Violation v s u b z B δ) (hν : 1 ≤ ν) (hn : ν < s-1)
    (hr : Reduced u b ν (allowance s (Module.finrank ℚ K) ν (∏ i, ht u i))
      B w c Δ) : Counter v (ν+1) := by
  let d := Module.finrank ℚ K
  let V := ∏ i, ht u i
  let F := growth s d V
  have hd : 0 < d := Module.finrank_pos
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have hR := (prod_control (s := s) h.nonzero h.indep).1
  have hF : 1 ≤ F := growth_ge _ hd hR
  have hF' : 0 < F := by linarith
  have hr' := hr.mono le_rfl (le_mul_of_one_le_left (zero_le_one.trans h.large) hF)
  have hw : 0 < ∏ i, logHeight₁ (w i) := prod_pos (fun i _ ↦ ht_pos hr.nonzero hr.indep i)
  have he := jump_budget (m := ν+1) (k := s-1-ν) (by omega) (by omega) (by omega : ν+1+(s-1-ν) = s)
    hd (normQ_gt v) h.pos h.small hV hw hr.height h.large hR
  exact ⟨_,_,_,_,_,h.transfer hν hr' (one_le_mul_of_one_le_of_one_le hF h.large)
    (div_pos h.pos hF') ((div_le_self h.pos.le hF).trans h.small) he⟩

theorem Violation.support (h : Violation v s u b z B δ)
    {ν : ℕ} (j : Fin ν ↪ Fin (s-1)) (hν : 1 ≤ ν) (hn : ν < s-1)
    (hz : ∀ i ∉ Set.range j, b i = 0) : Counter v (ν+1) := by
  obtain ⟨e,he⟩ := split_index j
  let w := fun i ↦ u (e (.inr i))
  have hi : Independent (u ∘ j) := by
    have h1 : Sum.elim (u ∘ j) w = u ∘ e := by
      funext i
      cases i with
      | inl i => exact congrArg u (he i).symm
      | inr i => rfl
    apply left_indep (w := w)
    rw [h1]
    exact reindex h.indep _
  refine h.jump (w := u ∘ j) (c := b ∘ j) (Δ := 1) hν hn
    ⟨one_ne_zero,fun _ ↦ h.nonzero _,hi,?_,?_,fun _ ↦ h.bounded _⟩
  · have h1 (i) : b (e (.inr i)) = 0 := by
      apply hz
      rintro ⟨k,hk⟩
      exact Sum.inl_ne_inr (e.injective ((he k).trans hk))
    rw [zpow_one,← e.prod_comp,Fintype.prod_sum_type]
    simp [he,h1]
  · let d := Module.finrank ℚ K
    have hd : 0 < d := Module.finrank_pos
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have h1 (i) : 1 ≤ 128*(d:ℝ)^2 * ht u (e (.inr i)) := by
      have hf := (div_le_iff₀ (by positivity)).mp
        (height_floor _ (h.nonzero (e (.inr i))) (h.indep.not_root _))
      rw [mul_comm] at hf
      exact hf.trans (mul_le_mul_of_nonneg_right (show 36*(d:ℝ) ≤ 128*d^2 by nlinarith)
        (ht_pos h.nonzero h.indep _).le)
    have h2 := one_le_prod₀ (s := univ) (fun i _ ↦ h1 i)
    rw [prod_mul_distrib,prod_const,card_univ] at h2
    simp only [Fintype.card_fin] at h2
    rw [allowance,← e.prod_comp,Fintype.prod_sum_type,mul_left_comm]
    simp only [he]
    exact le_mul_of_one_le_right (prod_nonneg (fun _ _ ↦ zero_le_logHeight₁ _)) h2
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- SparseComplete

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


theorem Violation.three_active (h : Violation v s u b z B δ) :
    3 ≤ Nat.card {i // b i ≠ 0} := by
  classical
  let A := {i // b i ≠ 0}
  let n := Fintype.card A
  have hn : Nat.card {i // b i ≠ 0} = n := Nat.card_eq_fintype_card
  rw [hn]
  have hpos : 1 ≤ n := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h.data.2.1
    have : Nonempty A := ⟨⟨i,hi⟩⟩
    exact Fintype.card_pos
  by_contra! hsmall
  let e : Fin n ≃ A := (Fintype.equivFin A).symm
  let j : Fin n ↪ Fin (s-1) := ⟨fun i ↦ (e i).val,Subtype.val_injective.comp e.injective⟩
  have h4 := h.four
  have h1 : ∀ i ∉ Set.range j, b i = 0 := by
    intro i hi
    by_contra hn
    let hmem : A := ⟨i,hn⟩
    exact hi ⟨e.symm hmem,congrArg Subtype.val (e.apply_symm_apply hmem)⟩
  obtain ⟨_,_,_,_,_,hh⟩ := h.support j hpos (by omega) h1
  have := hh.four
  omega

theorem estimate_sparse (v : FinitePlace K) (hs : 2 ≤ s)
    (hn : Nat.card {i // b i ≠ 0} ≤ 2)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  have h : Violation v s u b z B δ := ⟨hs,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩
  exact hn.not_gt h.three_active
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
