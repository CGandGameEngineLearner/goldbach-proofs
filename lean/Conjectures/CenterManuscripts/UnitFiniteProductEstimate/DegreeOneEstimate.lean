import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.MinimalCounterexample
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LinearSchedules

-- ResidueKernel

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open NumberField Height Real Finset Module
noncomputable section
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    {n : ℕ} {u : Fin n → K} {t : Fin n → ℤ}

def mon (u : Fin n → K) (x : Fin n → ℤ) := ∏ i, u i ^ x i

lemma mon_unit (hv : ∀ i, v (u i) = 1) (x : Fin n → ℤ) : v (mon u x) = 1 := by
  simp [mon,map_prod,map_zpow₀,hv]

lemma close_mul {a b : K} (ha : v (1-a) < 1) (hb : v (1-b) < 1) : v (1-a*b) < 1 := by
  rw [show 1-a*b = (1-a)+a*(1-b) by ring]
  refine (FinitePlace.add_le v _ _).trans_lt (max_lt ha ?_)
  rw [map_mul,unit_of_close v ha,one_mul]
  exact hb

lemma mon_add (hu : ∀ i, u i ≠ 0) (x y : Fin n → ℤ) : mon u (x+y) = mon u x * mon u y := by
  simp [mon,zpow_add₀ (hu _),prod_mul_distrib]

def kernel (hu : ∀ i, u i ≠ 0) : Submodule ℤ (Fin n → ℤ) where
  toAddSubmonoid := ⟨⟨{x | v (1 - mon u x) < 1}, fun {x y} hx hy ↦ by
    change v (1 - mon u (x+y)) < 1
    rw [mon_add hu]
    exact close_mul v hx hy⟩,
    by simp [mon]⟩
  smul_mem' z x hx := by
    change v (1 - mon u (z • x)) < 1
    rw [mon,prod_factor u (c := z • x) (t := x) (g := z) (fun i ↦ mul_comm _ _)]
    exact (close_int v (unit_of_close v hx) z).trans_lt hx

lemma kernel_index (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v (u i) = 1) :
    0 < (kernel v hu).toAddSubgroup.index ∧ (kernel v hu).toAddSubgroup.index ≤ normQ v - 1 := by
  classical
  let L := (kernel v hu).toAddSubgroup
  let Q := (Fin n → ℤ) ⧸ L
  let r : Q → Fin n → ℤ := Function.surjInv (QuotientAddGroup.mk_surjective (s := L))
  have hr (x : Q) : (r x : Q) = x := Function.surjInv_eq QuotientAddGroup.mk_surjective x
  obtain ⟨f,hf⟩ := unit_residues v (fun x ↦ mon_unit v hv (r x))
  have hi : Function.Injective f := by
    intro x y h
    rw [← hr x,← hr y,QuotientAddGroup.eq]
    change v (1-mon u (-r x + r y)) < 1
    rw [mon_add hu,show mon u (-r x) = (mon u (r x))⁻¹ by simp [mon],inv_mul_eq_div]
    exact hf _ _ h.symm
  have : Finite ((Fin n → ℤ) ⧸ L) := Finite.of_injective f hi
  refine ⟨Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite (H := L)),?_⟩
  simpa only [Nat.card_fin] using (show L.index ≤ Nat.card (Fin (normQ v - 1))
    from Nat.card_le_card_of_injective f hi)

lemma kernel_rank (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v (u i) = 1) :
    finrank ℤ (kernel v hu) = n := by
  let m : ℤ := ((normQ v - 1:ℕ):ℤ)
  have hm : m ≠ 0 := Int.natCast_ne_zero.mpr (Nat.sub_pos_of_lt (normQ_gt v)).ne'
  let T : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := m • LinearMap.id
  have hh (x) : T x ∈ kernel v hu := by
    change v (1-∏ i, u i ^ ((m • x) i)) < 1
    rw [prod_factor u (c := m • x) (t := x) (g := m) (fun i ↦ mul_comm _ _)]
    unfold m
    rw [zpow_natCast]
    exact pow_residue v (mon_unit v hv x)
  have hi : Function.Injective (T.codRestrict _ hh) := by
    intro x y he
    have hh' : m • x = m • y := congrArg Subtype.val he
    exact funext fun i ↦ mul_left_cancel₀ hm (congrFun hh' i)
  simpa using le_antisymm (kernel v hu).finrank_le (LinearMap.finrank_le_finrank_of_injective hi)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- PrincipalBasis

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open NumberField Height Real Finset Module
noncomputable section
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    {n : ℕ} {u : Fin n → K} {t : Fin n → ℤ}

lemma maximal_id {l : Fin n → Fin n → ℤ} {H : Fin n → ℝ}
    (h : 0 < |(mat l H id).det|) : Maximal l H id := by
  classical
  refine ⟨h,fun f ↦ ?_⟩
  by_cases hf : Function.Injective f
  · let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
    change |((mat l H id).submatrix id e).det| ≤ _
    rw [Matrix.det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he|he <;> simp [he]
  · obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hf
    rw [Matrix.det_zero_of_column_eq (M := mat l H f) hne (fun k ↦ by simp [mat,proj,he]),abs_zero]
    exact h.le

lemma principal_basis (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v (u i) = 1) :
    ∃ l : Fin n → Fin n → ℤ, Submodule.span ℤ (Set.range l) = kernel v hu ∧
      0 < minor l id ∧ minor l id ≤ (normQ v - 1:ℕ) := by
  let L := kernel v hu
  let E := Module.finBasisOfFinrankEq ℤ L (kernel_rank v hu hv)
  let l := fun i ↦ (E i : Fin n → ℤ)
  have he : Submodule.span ℤ (Set.range l) = L := by
    change Submodule.span ℤ (Set.range (L.subtype ∘ E)) = _
    rw [Set.range_comp,Submodule.span_image,E.span_eq,Submodule.map_top,Submodule.range_subtype]
  have hi : minor l id = (L.toAddSubgroup.index:ℝ) := by
    have h := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin n)) L.toAddSubgroup E
    rw [Module.Basis.det_apply] at h
    have hh : (Pi.basisFun ℤ (Fin n)).toMatrix
        (fun i ↦ (E i : Fin n → ℤ)) = square l id := by
      ext j i
      rw [Module.Basis.toMatrix_apply,Pi.basisFun_repr]
      rfl
    change L.toAddSubgroup.index =
      ((Pi.basisFun ℤ (Fin n)).toMatrix (fun i ↦ (E i : Fin n → ℤ))).det.natAbs at h
    rw [h,hh,minor]
    simp
  obtain ⟨h1,h2⟩ := kernel_index v hu hv
  refine ⟨l,he,?_⟩
  rw [hi]
  exact ⟨Nat.cast_pos.mpr h1,Nat.cast_le.mpr h2⟩

lemma det_id (l : Fin n → Fin n → ℤ) {H : Fin n → ℝ} (hH : ∀ i, 0 < H i) :
    |(mat l H id).det| = minor l id * ∏ i, H i := by
  rw [det_mat,minor_eq,abs_mul,abs_of_pos (prod_pos fun i _ ↦ hH _)]
  simp
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- PrincipalReduction

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short
open NumberField Height Real Finset Module
noncomputable section
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    {n : ℕ} {u : Fin n → K} {t : Fin n → ℤ}

lemma height_id (hu : ∀ i, u i ≠ 0) (hi : Independent u) (a : Fin n → Fin n → ℤ) (i : Fin n) :
    logHeight₁ (powers u a i) ≤ (n:ℝ)*‖proj (ht u) id (a i)‖ := by
  refine (logHeight₁_prod_le _ _).trans ?_
  refine le_trans (b := ∑ _j : Fin n, ‖proj (ht u) id (a i)‖) ?_ (by simp)
  refine sum_le_sum fun j _ ↦ ?_
  rw [logHeight₁_zpow]
  simpa [proj,Real.norm_eq_abs,abs_mul,abs_of_pos (ht_pos hu hi j)] using!
    norm_le_pi_norm (proj (ht u) id (a i)) j

lemma recompose_id (a : Fin n → Fin n → ℤ) (t : Fin n → ℤ) :
    ∑ i, (square a id).cramer t i • a i = (square a id).det • t := by
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm _ (a _ _)]
  exact congrFun (Matrix.mulVec_cramer (square a id) t) j

theorem principal_reduce [NeZero n] (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : ∀ i, v (u i) = 1) {X : ℝ} (hX : 0 ≤ X) (hb : ∀ i, |(t i:ℝ)| * ht u i ≤ X) :
    ∃ (w : Fin n → K) (b : Fin n → ℤ) (Δ : ℤ), (∀ i, v (1-w i) < 1) ∧
      Reduced u t n ((n:ℝ)^n * ((normQ v - 1:ℕ) * ∏ i, ht u i))
        (n.factorial * X * (normQ v - 1:ℕ) * (36 * Module.finrank ℚ K)) w b Δ := by
  obtain ⟨l,hl,hm,hq⟩ := principal_basis v hu hv
  have hh := ht_pos hu hi
  have hp : 0 < |(mat l (ht u) id).det| := by
    rw [det_id l hh]
    exact mul_pos hm (prod_pos (fun i _ ↦ hh i))
  obtain ⟨a,ha,hli,hsize⟩ := (maximal_id hp).short
  refine ⟨powers u a,_,_,fun i ↦ ?_,nonsingular hli,
    fun i ↦ prod_ne_zero_iff.mpr (fun j _ ↦ zpow_ne_zero _ (hu j)),
    independent_powers hu hi (independent hli),lift_powers hu (recompose_id a t),?_,?_⟩
  · exact (show a i ∈ kernel v hu from hl ▸ ha i)
  · refine le_trans (prod_le_prod₀ (fun i _ ↦ zero_le_logHeight₁ _) (fun i _ ↦ height_id hu hi a i)) ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [det_id l hh] at hsize
    exact mul_le_mul_of_nonneg_left (hsize.trans (mul_le_mul_of_nonneg_right hq
      (prod_nonneg (fun _ _ ↦ (hh _).le)))) (by positivity)
  · intro i
    have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
    have he := coeff_bound hh hb hsize i
    have hf := proj_floor hu hi (hli.ne_zero i)
    have h := (mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans he
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Short

-- UnitPrimitive

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

def target (B R ρ : ℝ) :=
  100000*R + (1 + (8 + log B + 2*log R)/115)*(280000000*(R/ρ))

lemma deep {x : K} (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v)
    (hx : 1-x ≠ 0) (hh : v (1-x) < 1) : v (1-x)^(normQ v-1) < v (normQ v:K) := by
  have hq0 : normQ v ≠ 0 := by omega
  have hp : 0 < v (normQ v:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hq0)
  have ha : 0 < v (1-x) := FinitePlace.pos_iff.mpr hx
  rw [← log_lt_log_iff (by positivity) hp,log_pow]
  have hn := nat_local v hq0
  rw [hd,Nat.cast_one,one_mul] at hn
  have hl := discrete v hx hh
  have hq' : (4:ℝ) ≤ ↑(normQ v-1:ℕ) := by exact_mod_cast (show 4 ≤ normQ v-1 by omega)
  nlinarith [logQ_pos v]

lemma prime (hd : Module.finrank ℚ K = 1) :
    (normQ v).Prime ∧ v (normQ v:K) < 1 := by
  obtain ⟨p,hp,hvp,f,hf,he⟩ := residue_prime v
  have he' := residue_eq hd hp hvp (by rw [he];exact Nat.le_self_pow hf.ne' _)
  rw [he']
  exact ⟨hp,hvp⟩

lemma principal_int {x : K} (hx : v (1-x) < 1) (n : ℤ) : v (1-x^n) < 1 :=
  (Short.close_int v (unit_of_close v hx) n).trans_lt hx

lemma scale_small (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hd : Module.finrank ℚ K = 1) (h : ∀ i, |(t i:ℝ)| ≤ window 3 (Module.finrank ℚ K)) :
    1 + logHeight₁ (∏ i, u i ^ t i) ≤ scale 3 (Module.finrank ℚ K) (∏ i, logHeight₁ (u i)) := by
  have hh := monomial_height u t h
  obtain ⟨hw,_,hs⟩ := prod_control (s := 3) hu hi
  rw [hd] at *
  rw [Fin.prod_univ_two] at hw hs
  rw [Fin.sum_univ_two] at hs
  norm_num [scale,window,N,UnitFiniteProductEstimate.P] at hw hh hs ⊢
  linarith

lemma primitive {R : ℝ} (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : ∀ i, v (1-u i) < 1) (ht : Primitive t) (hb : ∀ i, |(t i:ℝ)| ≤ B*R)
    (hV : 500000 * ∏ i, logHeight₁ (u i) ≤ R) :
    -log (v (1-∏ i, u i ^ t i)) ≤ target B R ρ := by
  let x := ∏ i, u i ^ t i
  let V := ∏ i, logHeight₁ (u i)
  have hn := monomial_not_root hi ht.ne
  have hx : 1-x ≠ 0 := sub_ne_zero.mpr (by simpa [x] using (hn 1 (by decide)).symm)
  have ha : v (1-x) < 1 := principal_prod v _ (fun i ↦ principal_int (hv i) (t i)) univ
  have hunit := unit_of_close v ha
  by_cases hs : 1 + logHeight₁ x ≤ scale 3 (Module.finrank ℚ K) V
  · have hh := (liouville v hx).trans (logHeight₁_sub_le _ _)
    rw [totalWeight_eq_finrank,hd,Nat.cast_one,logHeight₁_one,add_zero] at hh
    rw [hd] at hs
    norm_num [scale,window,N,UnitFiniteProductEstimate.P] at hs
    change 500000*V ≤ R at hV
    refine le_trans hh (le_add_of_le_of_nonneg ?_ ?_)
    · linarith only [hh,hs,hV,hR,log_two_lt_d9]
    · have := log_nonneg hB
      have := log_nonneg hR
      positivity
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i ↦ |(t i:ℝ)|) univ_nonempty
  let L := |(t j:ℝ)|
  have hm (i) : |(t i:ℝ)| ≤ L := hj i (mem_univ i)
  have hl : window 3 (Module.finrank ℚ K) < L := lt_of_not_ge
    (fun hh ↦ hs (scale_small hu hi hd fun i ↦ (hm i).trans hh))
  obtain ⟨hp,hvp⟩ := prime (v := v) hd
  have H : LocalForm (s := 3) v u t L (normQ v) 0 :=
    ⟨by decide,hu,hi,ht,hm,⟨j,rfl⟩,hl,lt_of_not_ge hs,hunit,
      fun _ i ↦ unit_of_close v (hv i),hp,hvp,⟨1,by decide,pow_one _ |>.symm⟩,
      by rw [hd,pow_zero,one_mul];omega,by rw [hd,pow_zero,one_mul];omega,by simp [hd]⟩
  obtain ⟨P,hP,hP',hlo⟩ := local_lower H hd hq hv hρ he
  have hV' : 0 ≤ V := prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _)
  have h' := plan_cost hP hρ (show ρ^2*P ≤ R by unfold V at hV';linarith)
    ((window_ge 3 Module.finrank_pos).trans hl.le) (hb j)
  have hv' := Short.close_nat v hunit ((normQ v-1)*(normQ v)^0)
  rw [H.form_eq] at hlo
  have hl' := (le_log_iff_exp_le (FinitePlace.pos_iff.mpr hx)).mpr (hlo.trans hv')
  unfold target
  exact (neg_le.mp hl').trans (h'.trans (le_add_of_nonneg_left (by positivity)))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- UnitPower

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

theorem power {R : ℝ} {z : K} {b : Fin 2 → ℤ}
    (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : ∀ i, v (1-u i) < 1) (h0 : b ≠ 0) (hb : ∀ i, |(b i:ℝ)| ≤ B*R)
    (hV : 500000 * ∏ i, logHeight₁ (u i) ≤ R)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) (hy : 1-z*∏ i, u i ^ b i ≠ 0) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤ target B R ρ + log (B*R) := by
  obtain ⟨g,t,hg,hgB,ht,htB,hb'⟩ := primitive_factor hb h0
  rw [prod_factor _ hb',zpow_natCast] at hy ⊢
  let x := ∏ i, u i ^ t i
  refine le_trans ?_ (add_le_add (primitive hd hq hρ he hB hR hu hi hv ht htB hV) le_rfl)
  have hx : v (1-x) < 1 := principal_prod v _ (fun i ↦ principal_int (hv i) (t i)) univ
  have hx' : 1-x ≠ 0 := sub_ne_zero.mpr (by simpa [x] using
    (monomial_not_root hi ht.ne 1 (by decide)).symm)
  by_cases hnear : v (1-z*x^g) < 1
  swap
  · refine (neg_nonpos.mpr (log_nonneg (not_lt.mp hnear))).trans (add_nonneg ?_
      (log_nonneg (one_le_mul_of_one_le_of_one_le hB hR)))
    exact neg_nonneg.mpr (log_nonpos (apply_nonneg v _) hx.le)
  obtain ⟨k,hk,hz⟩ := hz
  obtain ⟨hp,hvp⟩ := prime (v := v) hd
  have hh := cancel_torsion v hp hvp (m := 1) hk hz hnear (deep hd hq hy hnear)
    (by rw [pow_one];exact hx) (by rw [pow_one];exact deep hd hq hx' hx)
  rw [pow_one] at hh
  have ha := FinitePlace.pos_iff (w := v) |>.mpr hx'
  have hgp : 0 < v (g:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne')
  have hl := log_le_log (mul_pos ha hgp) hh
  rw [log_mul ha.ne' hgp.ne'] at hl
  have hcost := nat_local v hg.ne_zero
  rw [hd,Nat.cast_one,one_mul] at hcost
  change -log (v (1-z*x^g)) ≤ -log (v (1-x)) + _
  linarith only [hl,hcost,log_le_log (by positivity) hgB]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- UnitPair

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

open PrincipalPair

theorem Violation.pair_large (h : Violation v s u b z B δ)
    (hs : s = 3) (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v) : False := by
  subst s
  let q := normQ v
  let V := ∏ i, logHeight₁ (u i)
  let R := 2000000*(q:ℝ)*V
  let ρ := log q / 1.58
  have hq' : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hρ : 1 ≤ ρ := (le_div_iff₀ (by norm_num)).mpr (by
    linarith [Five.log5.1,log_le_log (by norm_num) hq'])
  have he : log q = 1.58*ρ := by unfold ρ;ring
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have hB := h.large
  have hq0 : 0 < q := by unfold q;omega
  have hρ0 : 0 < ρ := by linarith
  have hle : (↑(q-1:ℕ):ℝ) ≤ q := Nat.cast_le.mpr (Nat.sub_le _ _)
  obtain ⟨hw,hw',_⟩ := prod_control (s := 3) h.nonzero h.indep
  rw [hd] at hw hw'
  have hn : N 3 1 * P 3 1 V = 4096 * V := by norm_num [N,P]
  rw [hn] at hw hw'
  have hR' : 1 ≤ R/ρ := by
    rw [le_div_iff₀ hρ0,one_mul]
    unfold R
    linarith only [he,log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ)),
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg q (α := ℝ)), hq']
  have hR : 1 ≤ R := by linarith [(le_div_iff₀ hρ0).mp hR']
  obtain ⟨_,hb,hv⟩ := h.data
  have hu : ∀ i, v (u i) = 1 := by
    by_contra hn
    exact h.fail.not_ge (estimate_pair_nonunit (s := 3) (b := b) (z := z) v rfl hn
      h.nonzero h.indep h.root h.large h.bounded h.nz h.pos h.small)
  obtain ⟨w,c,Δ,hclose,hr⟩ := principal_reduce (n := 2) (t := b) (X := B*(4096*V))
    v h.nonzero h.indep hu (by positivity)
    (fun i ↦ mul_le_mul (h.bounded i) (hw' i) (zero_le_logHeight₁ _) (by positivity))
  obtain ⟨hz,hh,htrans⟩ := hr.transfer v h.indep hb hv h.root
  have hc : c ≠ 0 := by
    intro hc
    have hn := Short.nontorsion (monomial_not_root h.indep hb)
      (z := (1:K)) ⟨1,by decide,one_pow _⟩ hr.ne
    rw [one_mul,← hr.identity,hc] at hn
    simp at hn
  have hsize : 500000 * ∏ i, logHeight₁ (w i) ≤ R := by
    have hh := hr.height
    change _ ≤ ((2:ℝ)^2 * ((↑(q-1:ℕ):ℝ)*V)) at hh
    unfold R
    linarith only [hh,mul_le_mul_of_nonneg_right hle hV.le]
  have hc' (i) : |(c i:ℝ)| ≤ B * R := by
    refine (hr.coeff i).trans ?_
    rw [hd]
    change (↑(Nat.factorial 2):ℝ)*(B*(4096*V))*↑(q-1:ℕ)*(36*↑(1:ℕ)) ≤ _
    norm_num [Nat.factorial,R]
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ B*V by positivity),
      show 0 ≤ B*V*q by positivity]
  apply h.fail.not_ge
  rw [hd]
  exact htrans.trans ((PrincipalPair.power hd hq hρ he hB hR hr.nonzero hr.indep hclose
    hc hc' hsize hz hh).trans (budget hq h.pos h.small hB hV rfl hρ he hR'))

theorem estimate_pair_large (v : FinitePlace K) (hs : s = 3)
    (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  exact (show Violation v s u b z B δ from
    ⟨by omega,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩).pair_large hs hd hq
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- DegreeOne

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}

theorem Violation.degree_one (h : Violation v s u b z B δ) (hs : s = 3)
    (hd : Module.finrank ℚ K = 1) : False := by
  by_cases hq : 5 ≤ normQ v
  · exact h.pair_large hs hd hq
  have hp := (PrincipalPair.prime (v := v) hd).1
  have hq' : normQ v ≤ 3 := by
    have hn : normQ v ≠ 4 := by intro he;rw [he] at hp; exact (by decide : ¬Nat.Prime 4) hp
    omega
  subst s
  obtain ⟨_,t,L,p,r,g,hg,hgB,he,hL,hh⟩ := exceptional_of_failure (s := 3) (b := b) (z := z)
    v h.size h.nonzero h.indep h.root h.large h.bounded h.nz h.pos h.small h.fail
  have ha := hh.toLocalForm.sharp h.root hg hgB he hL h.pos h.small h.fail
  obtain ⟨R,hR,hV,hlo⟩ := SmallPair.local_lower hh.toLocalForm hd hq'
  have h1 := (window_ge 3 Module.finrank_pos).trans hh.large.le
  have hc := SmallPair.budget (normQ_gt v) h.large h1 hL h.pos h.small hR hV
  apply ha.not_ge
  refine le_trans ?_ hlo
  rw [exp_le_exp,neg_le_neg_iff,remaining,hd,Nat.cast_one,one_mul]
  exact le_sub_iff_add_le.mpr hc

theorem estimate_pair_degree_one (v : FinitePlace K) (hs : s = 3)
    (hd : Module.finrank ℚ K = 1)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  exact (show Violation v s u b z B δ from
    ⟨by omega,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩).degree_one hs hd

theorem estimate_triple_degree_one_nonunit {u : Fin 3 → K} {b : Fin 3 → ℤ}
    (v : FinitePlace K) (hd : Module.finrank ℚ K = 1) (hn : ¬ ∀ i, v (u i) = 1)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U 4 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  have h : Violation v 4 u b z B δ := ⟨by decide,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩
  obtain ⟨_,_,_,_,_,hh,_⟩ := h.nonunit (three_permits Module.finrank_pos) hn
  exact hh.degree_one rfl hd
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
