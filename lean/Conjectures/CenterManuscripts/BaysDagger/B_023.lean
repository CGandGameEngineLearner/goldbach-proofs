import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_021
import Conjectures.CenterManuscripts.BaysDagger.B_021
import Conjectures.CenterManuscripts.BaysDagger.B_019
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_009

section BaysSec_193




 














































































 

 public section

open Module

namespace AbsoluteValue

variable {K : Type*} [Field K]

 
private theorem bp193_apply_sign_smul (v : AbsoluteValue K ℝ) {p : ℕ} (σ : Equiv.Perm (Fin p)) (a : K) :
    v (Equiv.Perm.sign σ • a) = v a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

 
theorem apply_det_le (v : AbsoluteValue K ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ p.factorial * b := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin p), v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), b := Finset.sum_le_sum fun σ _ ↦ by
        rw [bp193_apply_sign_smul, map_prod]; exact h σ
    _ = p.factorial * b := by simp [Fintype.card_perm]

 
theorem apply_det_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ b := by
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun σ _ ↦ ?_
  rw [bp193_apply_sign_smul, map_prod]
  exact h σ

end AbsoluteValue

namespace Set.powersetCard

 
theorem prod_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [CommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∏ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∏ t ∈ (T : Finset ι), g t := by
  refine (Fintype.prod_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.prod_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm

variable {ι : Type*} [Fintype ι]

 
theorem prod_prod_mem {M : Type*} [CommMonoid M] (g : ι → M) {p : ℕ} (hp : 0 < p) :
    ∏ T : Set.powersetCard ι p, ∏ t ∈ (T : Finset ι), g t =
      (∏ t, g t) ^ (Fintype.card ι - 1).choose (p - 1) := by
  classical
  rw [← Finset.prod_subtype (Finset.powersetCard p Finset.univ)
    (p := (· ∈ Set.powersetCard ι p)) (fun s ↦ by simp [Set.powersetCard.mem_iff])
    (f := fun s ↦ ∏ t ∈ s, g t)]
  rw [Finset.prod_comm' (t' := Finset.univ)
    (s' := fun t ↦ (Finset.powersetCard p Finset.univ).filter ({t} ⊆ ·))
    (fun s t ↦ by simp)]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_const, Finset.card_filter_powersetCard_subset _ _ _ (by simp)
    (by rw [Finset.card_singleton]; exact hp)]
  simp


theorem sum_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [AddCommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∑ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∑ t ∈ (T : Finset ι), g t := by
  refine (Fintype.sum_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.sum_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm

theorem sum_sum_mem {M : Type*} [AddCommMonoid M] (g : ι → M) {p : ℕ} (hp : 0 < p) :
    ∑ T : Set.powersetCard ι p, ∑ t ∈ (T : Finset ι), g t =
      (Fintype.card ι - 1).choose (p - 1) • (∑ t, g t) := by
  classical
  have h := prod_prod_mem (M := Multiplicative M) (fun t => Multiplicative.ofAdd (g t)) hp
  exact congrArg (fun z => Multiplicative.toAdd z) h

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]



 
noncomputable def wedgeForm (p : ℕ) (l : Fin p → Dual K (ι → K)) :
    Dual K (Set.powersetCard ι p → K) :=
  ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s • LinearMap.proj s

 
theorem wedgeForm_apply (p : ℕ) (l : Fin p → Dual K (ι → K)) (z : Set.powersetCard ι p → K) :
    wedgeForm p l z = ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s * z s := by
  simp [wedgeForm]



 
theorem wedgeForm_plucker (p : ℕ) (l : Fin p → Dual K (ι → K)) (y : Fin p → ι → K) :
    wedgeForm p l (plucker p y) = (Matrix.of fun a b ↦ l a (y b)).det := by
  rw [wedgeForm_apply, sum_plucker_mul_plucker]
  congr 1
  ext a b
  simp only [Matrix.of_apply, dotProduct]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (y b)]
  simp [map_sum, mul_comm]


 
noncomputable def wedgeForms {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ) :
    Set.powersetCard κ p → Dual K (Set.powersetCard ι p → K) :=
  fun T ↦ wedgeForm p (l ∘ Set.powersetCard.ofFinEmbEquiv.symm T)

 
theorem wedgeForms_plucker {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ)
    (T : Set.powersetCard κ p) (y : Fin p → ι → K) :
    wedgeForms l p T (plucker p y) =
      (Matrix.of fun a b ↦ l (Set.powersetCard.ofFinEmbEquiv.symm T a) (y b)).det :=
  wedgeForm_plucker p _ y


 
theorem wedgeForms_plucker_eq_ite {κ : Type*} [LinearOrder κ] {l : κ → Dual K (ι → K)}
    {y : κ → ι → K} (h : ∀ i j, l i (y j) = if i = j then 1 else 0) (p : ℕ)
    (T T' : Set.powersetCard κ p) :
    wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm T')) =
      if T = T' then 1 else 0 := by
  rw [wedgeForms_plucker]
  split_ifs with hT
  · subst hT
    convert Matrix.det_one (R := K) (n := Fin p)
    ext a b
    simp only [Matrix.of_apply, Function.comp_apply, h, Matrix.one_apply,
      (Set.powersetCard.ofFinEmbEquiv.symm T).injective.eq_iff]
  · obtain ⟨t, htT, htT'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne T T').1 hT
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).2 htT
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply, Function.comp_apply, h, ha]
    rw [ite_eq_right_iff]
    rintro rfl
    exact (htT' ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T' _).1 ⟨b, rfl⟩)).elim


 
private theorem bp193_linearIndependent_of_apply_eq_ite {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K l := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have := congrArg (fun φ : Dual K V ↦ φ (y i)) hg
  simpa [Finset.sum_apply, h] using this

 
private theorem bp193_linearIndependent_of_apply_eq_ite_ {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K y := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  have := congrArg (l j) hg
  simpa [map_sum, h, eq_comm] using this

 
private theorem bp193_exists_apply_eq_ite_of_linearIndependent {ι : Type*} [Finite ι] [DecidableEq ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ y : ι → ι → K, ∀ i j, l i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let b : Basis ι K (Dual K (ι → K)) :=
    Basis.mk hl (hl.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨fun j ↦ (Module.evalEquiv K (ι → K)).symm (b.dualBasis j), fun i j ↦ ?_⟩
  have hb : l i = b i := by simp [b]
  rw [hb, Module.apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]

omit [LinearOrder ι] in
 
private theorem bp193_exists_apply_eq_ite_of_linearIndependent_ {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) :
    ∃ f : Fin (Fintype.card ι) → Dual K (ι → K), ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  let b : Basis (Fin (Fintype.card ι)) K (ι → K) :=
    Basis.mk hx (hx.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨b.coord, fun i j ↦ ?_⟩
  have hb : x j = b j := by simp [b]
  rw [hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl


 
theorem linearIndependent_wedgeForms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (p : ℕ) : LinearIndependent K (wedgeForms l p) := by
  classical
  obtain ⟨y, hy⟩ := bp193_exists_apply_eq_ite_of_linearIndependent hl
  exact bp193_linearIndependent_of_apply_eq_ite (wedgeForms_plucker_eq_ite hy p)


 
theorem linearIndependent_plucker_comp {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (p : ℕ) :
    LinearIndependent K fun J : Set.powersetCard (Fin (Fintype.card ι)) p ↦
      plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J) := by
  classical
  obtain ⟨f, hf⟩ := bp193_exists_apply_eq_ite_of_linearIndependent_ hx
  exact bp193_linearIndependent_of_apply_eq_ite_ (wedgeForms_plucker_eq_ite hf p)


 
theorem apply_plucker_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p : ℕ}
    {y : Fin p → ι → K} (hy : ∀ b i, v (y b i) ≤ 1) (s : Set.powersetCard ι p) :
    v (plucker p y s) ≤ 1 := by
  rw [plucker_apply]
  exact AbsoluteValue.apply_det_le_of_isNonarchimedean hv _ zero_le_one fun σ ↦
    Finset.prod_le_one₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ hy _ _

 

section Subspace

variable {N : ℕ}



 
noncomputable def wedgeSpan (k p : ℕ) (x : Fin N → ι → K) :
    Submodule K (Set.powersetCard ι p → K) :=
  Submodule.span K ((fun J ↦ plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J)) ''
    {J : Set.powersetCard (Fin N) p | ∃ j ∈ J, (j : ℕ) < k})

omit [Fintype ι] [LinearOrder ι] in
 
def topBlockEmb {k p : ℕ} (h : k + p = N) : Fin p ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun a ↦ ⟨k + a, by omega⟩) fun _ _ hab ↦
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) k)

omit [Fintype ι] [LinearOrder ι] in
 
theorem topBlockEmb_apply {k p : ℕ} (h : k + p = N) (a : Fin p) :
    (topBlockEmb h a : ℕ) = k + a := rfl

omit [Fintype ι] [LinearOrder ι] in
 
def topBlock {k p : ℕ} (h : k + p = N) : Set.powersetCard (Fin N) p :=
  Set.powersetCard.ofFinEmbEquiv (topBlockEmb h)

omit [Fintype ι] [LinearOrder ι] in
private theorem bp193_ofFinEmbEquiv_symm_top {k p : ℕ} (h : k + p = N) :
    Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = topBlockEmb h :=
  Equiv.symm_apply_apply _ _

omit [Fintype ι] [LinearOrder ι] in
 
theorem mem_topBlock {k p : ℕ} (h : k + p = N) {j : Fin N} : j ∈ topBlock h ↔ k ≤ (j : ℕ) := by
  rw [topBlock, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  refine ⟨?_, fun hj ↦ ⟨⟨j - k, by omega⟩, Fin.ext (by simp [topBlockEmb_apply]; omega)⟩⟩
  rintro ⟨a, rfl⟩
  simp [topBlockEmb_apply]

omit [Fintype ι] [LinearOrder ι] in
 
theorem exists_lt_of_ne_topBlock {k p : ℕ} (h : k + p = N) {J : Set.powersetCard (Fin N) p}
    (hJ : J ≠ topBlock h) : ∃ j ∈ J, (j : ℕ) < k := by
  by_contra! hc
  exact hJ (Set.powersetCard.eq_iff_subset.2 fun j hj ↦ (mem_topBlock h).2 (hc j hj))

omit [LinearOrder ι] in
private theorem bp193_card_powersetCard_fin (p : ℕ) :
    Fintype.card (Set.powersetCard (Fin (Fintype.card ι)) p) =
      Fintype.card (Set.powersetCard ι p) := by
  rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin _) p),
    Fintype.card_eq_nat_card (α := Set.powersetCard ι p), Set.powersetCard.card,
    Set.powersetCard.card, Nat.card_fin, Nat.card_eq_fintype_card]

variable {x : Fin (Fintype.card ι) → ι → K} {f : Fin (Fintype.card ι) → Dual K (ι → K)}


 
private theorem bp193_mem_span_iff_forall_wedgeForms_eq_zero (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι)
    (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        wedgeForms f p (topBlock h) (plucker p ω) = 0 := by
  have hform : ∀ ω : Fin p → ι → K, wedgeForms f p (topBlock h) (plucker p ω) =
      (Matrix.of fun a b ↦ f (topBlockEmb h a) (ω b)).det := fun ω ↦ by
    rw [wedgeForms_plucker, bp193_ofFinEmbEquiv_symm_top]
  
  have hvan : ∀ a : Fin p, Submodule.span K (x '' {j | (j : ℕ) < k}) ≤ LinearMap.ker
      (f (topBlockEmb h a)) := fun a ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hf, ite_eq_right_iff]
    intro hja
    have := topBlockEmb_apply h a
    rw [hja] at this
    simp only [Set.mem_ofPred_eq] at hj
    omega
  refine ⟨fun hu ω b hb ↦ ?_, fun H ↦ ?_⟩
  · rw [hform]
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
    rw [Matrix.of_apply, hb]
    exact hvan a hu
  · by_contra hu
    
    have hsum : u = ∑ j, f j u • x j := by
      have hsp := hx.span_eq_top_of_card_eq_finrank' (by simp)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
        (hsp ▸ Submodule.mem_top : u ∈ Submodule.span K (Set.range x))
      have hcf : ∀ i, f i u = c i := fun i ↦ by
        rw [← hc, map_sum]
        simp [hf]
      simp_rw [hcf]
      exact hc.symm
    obtain ⟨j₀, hj₀k, hj₀⟩ : ∃ j₀ : Fin (Fintype.card ι), k ≤ (j₀ : ℕ) ∧ f j₀ u ≠ 0 := by
      by_contra! hc
      refine hu ?_
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [hc j (by omega), zero_smul]
        exact Submodule.zero_mem _
    set a₀ : Fin p := ⟨j₀ - k, by omega⟩ with ha₀
    have htop : topBlockEmb h a₀ = j₀ := Fin.ext (by simp [topBlockEmb_apply, ha₀]; omega)
    have H₀ := H (Function.update (x ∘ topBlockEmb h) a₀ u) a₀ (Function.update_self _ _ _)
    rw [hform] at H₀
    have hmat : (Matrix.of fun a b ↦
          f (topBlockEmb h a) (Function.update (x ∘ topBlockEmb h) a₀ u b)) =
        (1 : Matrix (Fin p) (Fin p) K).updateCol a₀ fun a ↦ f (topBlockEmb h a) u := by
      ext a b
      by_cases hb : b = a₀
      · subst hb
        simp
      · simp [Function.update_of_ne hb, Matrix.updateCol_ne hb, hf, Matrix.one_apply,
          (topBlockEmb h).injective.eq_iff]
    rw [hmat, ← Matrix.cramer_apply, Matrix.cramer_one] at H₀
    exact hj₀ (htop ▸ H₀)



 
theorem wedgeSpan_eq_ker (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = LinearMap.ker (wedgeForms f p (topBlock h)) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz ↦ ?_
  · rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf, ite_eq_right_iff]
    rintro rfl
    exact absurd ((mem_topBlock h).1 hjJ) (by omega)
  · have hind := linearIndependent_plucker_comp hx p
    have hsp := hind.span_eq_top_of_card_eq_finrank'
      (by rw [bp193_card_powersetCard_fin, Module.finrank_fintype_fun_eq_card])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hsp ▸ Submodule.mem_top : z ∈ Submodule.span K (Set.range _))
    have hc₀ : c (topBlock h) = 0 := by
      rw [LinearMap.mem_ker, ← hc, map_sum] at hz
      simpa [wedgeForms_plucker_eq_ite hf] using hz
    rw [← hc]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hJ : J = topBlock h
    · rw [hJ, hc₀, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, exists_lt_of_ne_topBlock h hJ, rfl⟩)




 
theorem mem_span_iff_forall_plucker_mem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ wedgeSpan k p x := by
  obtain ⟨f, hf⟩ := bp193_exists_apply_eq_ite_of_linearIndependent_ hx
  rw [wedgeSpan_eq_ker hx hf h]
  exact bp193_mem_span_iff_forall_wedgeForms_eq_zero hx hf h u


 
theorem wedgeSpan_eq_wedgeSpan_iff {x' : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (hx' : LinearIndependent K x') {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = wedgeSpan k p x' ↔
      Submodule.span K (x '' {j | (j : ℕ) < k}) = Submodule.span K (x' '' {j | (j : ℕ) < k}) := by
  refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
  · ext u
    rw [mem_span_iff_forall_plucker_mem_wedgeSpan hx h, hW,
      mem_span_iff_forall_plucker_mem_wedgeSpan hx' h]
  · 
    have key : ∀ {y y' : Fin (Fintype.card ι) → ι → K}, LinearIndependent K y' →
        Submodule.span K (y '' {j | (j : ℕ) < k}) = Submodule.span K (y' '' {j | (j : ℕ) < k}) →
        wedgeSpan k p y ≤ wedgeSpan k p y' := fun {y y'} hy' hyy' ↦ by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
      obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j).2 hjJ
      refine (mem_span_iff_forall_plucker_mem_wedgeSpan hy' h (y j)).1 ?_ _ b
        (by rw [Function.comp_apply, hb])
      rw [← hyy']
      exact Submodule.subset_span ⟨j, hjk, rfl⟩
    exact le_antisymm (key hx' hW) (key hx hW.symm)


 
theorem plucker_topBlock_notMem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm (topBlock h)) ∉ wedgeSpan k p x := by
  classical
  obtain ⟨f, hf⟩ := bp193_exists_apply_eq_ite_of_linearIndependent_ hx
  rw [wedgeSpan_eq_ker hx hf h, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf]
  simp

 
theorem finrank_wedgeSpan_add_one (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    Module.finrank K (wedgeSpan k p x) + 1 = Fintype.card (Set.powersetCard ι p) := by
  classical
  obtain ⟨f, hf⟩ := bp193_exists_apply_eq_ite_of_linearIndependent_ hx
  rw [wedgeSpan_eq_ker hx hf h]
  have hrange : LinearMap.range (wedgeForms f p (topBlock h)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a ↦ ⟨a • plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (topBlock h)), ?_⟩
    simp [wedgeForms_plucker_eq_ite hf]
  have := LinearMap.finrank_range_add_finrank_ker (wedgeForms f p (topBlock h))
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
  omega

end Subspace

end exteriorPower

open exteriorPower

section Tests


 
example {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι] (l : Fin 2 → Dual K (ι → K))
    (y : Fin 2 → ι → K) :
    wedgeForm 2 l (plucker 2 y) = l 0 (y 0) * l 1 (y 1) - l 0 (y 1) * l 1 (y 0) := by
  rw [wedgeForm_plucker, Matrix.det_fin_two]
  rfl

 
private noncomputable def bp193_basis3 (j : Fin (Fintype.card (Fin 3))) : Fin 3 → ℚ :=
  Pi.basisFun ℚ (Fin 3) (Fin.cast (Fintype.card_fin 3) j)

private theorem bp193_linearIndependent_basis3 : LinearIndependent ℚ bp193_basis3 :=
  (Pi.basisFun ℚ (Fin 3)).linearIndependent.comp _ (Fin.cast_injective _)



 
example : plucker 2 ![bp193_basis3 0, bp193_basis3 1 + bp193_basis3 2] ∈ wedgeSpan 1 2 bp193_basis3 ∧
    plucker 2 ![bp193_basis3 1, bp193_basis3 2] ∉ wedgeSpan 1 2 bp193_basis3 := by
  have h : 1 + 2 = Fintype.card (Fin 3) := by simp
  refine ⟨(mem_span_iff_forall_plucker_mem_wedgeSpan bp193_linearIndependent_basis3 h (bp193_basis3 0)).1
    (Submodule.subset_span ⟨0, by simp, rfl⟩) _ 0 rfl, ?_⟩
  have htop :
      bp193_basis3 ∘ Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = ![bp193_basis3 1, bp193_basis3 2] := by
    rw [topBlock, Equiv.symm_apply_apply]
    funext a
    fin_cases a <;> rfl
  rw [← htop]
  exact plucker_topBlock_notMem_wedgeSpan bp193_linearIndependent_basis3 h

end Tests
end
end BaysSec_193

section BaysSec_194




 































 

 public section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial

 

section Degrees

variable {σ R : Type*} [CommRing R]

 
theorem degreeOf_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (j : σ) {D : ℕ}
    (h : ∀ i l, (A i l).degreeOf j ≤ D) : (A.det).degreeOf j ≤ n * D := by
  classical
  rw [Matrix.det_apply']
  refine le_trans (degreeOf_sum_le j _ _) (Finset.sup_le fun τ _ ↦ ?_)
  refine le_trans (degreeOf_mul_le j _ _) ?_
  have hsign : ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R).degreeOf j = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs] <;> simp
  rw [hsign, zero_add]
  refine le_trans (degreeOf_prod_le j _ _) ?_
  calc ∑ i, (A (τ i) i).degreeOf j ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ ↦ h _ _
    _ = n * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable [Fintype σ]

 
theorem totalDegree_le_sum_degreeOf (P : MvPolynomial σ R) :
    P.totalDegree ≤ ∑ j, P.degreeOf j := by
  rw [totalDegree]
  refine Finset.sup_le fun ν hν ↦ ?_
  have hsum : (ν.sum fun _ e ↦ e) = ∑ j, ν j :=
    Finsupp.sum_of_support_subset ν (Finset.subset_univ _) (fun _ e ↦ e) fun _ _ ↦ rfl
  rw [hsum]
  exact Finset.sum_le_sum fun j _ ↦ degreeOf_le_iff.mp (le_refl (P.degreeOf j)) ν hν

end Degrees

 

section HeightDet

variable {σ K : Type*} [Fintype σ] [Field K] [AdmissibleAbsValues K]

 
theorem logHeight_det_hasseDeriv_le {n : ℕ} {d : σ → ℕ} {P : MvPolynomial σ K} (hP : P ≠ 0)
    (hdeg : ∀ j, P.degreeOf j ≤ d j) (ρ : Fin n → Fin n → (σ →₀ ℕ)) :
    (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P).det.logHeight
      ≤ (totalWeight K : ℝ) * (Real.log n.factorial + 2 * (∑ j, (d j : ℝ)) * n * Real.log 2)
        + n * P.logHeight := by
  set D : ℕ := ∑ j, d j with hD
  have hdD : P.totalDegree ≤ D := le_trans (totalDegree_le_sum_degreeOf P)
    (Finset.sum_le_sum fun j _ ↦ hdeg j)
  have hentrydeg : ∀ i j (l : σ), ((Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) i j).degreeOf l
      ≤ d l := fun i j l ↦ le_trans (le_trans (degreeOf_hasseDeriv_le _ _ _)
        (Nat.sub_le _ _)) (hdeg l)
  have hsupp : ∀ i j, (#((Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) i j).support : ℝ)
      ≤ (2 : ℝ) ^ D := by
    intro i j
    exact_mod_cast card_support_le_two_pow (d := d) (hentrydeg i j)
  have hB : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ one_le_two
  have hpowle : (2 : ℝ) ^ P.totalDegree ≤ (2 : ℝ) ^ D :=
    pow_le_pow_right₀ one_le_two hdD
  have hbound := mulHeight_det_le (Matrix.of fun i j ↦ hasseDeriv (ρ i j) P) hP hB hB hsupp
    (fun v _ i j ↦ le_trans (iSup_coeff_hasseDeriv_le v (ρ i j) P)
      (mul_le_mul_of_nonneg_right hpowle (iSup_coeff_nonneg P v)))
    (fun v hv i j ↦ iSup_coeff_hasseDeriv_le_of_isNonarchimedean
      (AdmissibleAbsValues.isNonarchimedean v hv) (ρ i j) P)
  have hC : ((n.factorial : ℝ) * ((2 : ℝ) ^ D * (2 : ℝ) ^ D) ^ n)
      = (n.factorial : ℝ) * (2 : ℝ) ^ (2 * D * n) := by
    rw [← pow_add, ← pow_mul]
    ring_nf
  rw [hC] at hbound
  have hlog := Real.log_le_log (MvPolynomial.mulHeight_pos _) hbound
  rw [← MvPolynomial.logHeight_eq_log_mulHeight,
    Real.log_mul (by positivity) (pow_ne_zero _ (MvPolynomial.mulHeight_ne_zero P)),
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    ← MvPolynomial.logHeight_eq_log_mulHeight] at hlog
  refine le_trans hlog (le_of_eq ?_)
  have hDcast : (D : ℝ) = ∑ j, (d j : ℝ) := by rw [hD]; push_cast; ring
  push_cast
  rw [← hDcast]

end HeightDet

 

section IndexDet

variable {σ R : Type*} [CommRing R] [IsDomain R]




 
theorem le_index_det {n : ℕ} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) {c : Fin n → ℝ≥0∞}
    (h : ∀ i j, c j ≤ index d α (A i j)) :
    ∑ j, c j ≤ index d α A.det := by
  classical
  rw [Matrix.det_apply']
  refine le_index_sum d hd α _ _ fun τ _ ↦ ?_
  have hsign : index d α (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) * ∏ i, A (τ i) i)
      = index d α (∏ i, A (τ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
    · rw [hs]
      norm_num
    · rw [hs]
      push_cast
      rw [neg_one_mul, index_neg]
  rw [hsign, index_prod d hd α]
  exact Finset.sum_le_sum fun i _ ↦ h (τ i) i

end IndexDet

end MvPolynomial
end
end BaysSec_194

section BaysSec_195




 

















































































 

public section

open Height IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]



 



 
theorem FinitePlace.baysSadHasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine Set.Finite.subset (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    (fun i hi ↦ FinitePlace.hasFiniteMulSupport (K := K) hi)) ?_
  intro v hv
  by_contra hcon
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hcon
  refine hv (le_antisymm (Real.iSup_le (fun i ↦ ?_) zero_le_one) ?_)
  · rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact le_of_eq (hcon i h)
  · exact Finite.le_ciSup_of_le i₀ (le_of_eq (hcon i₀ hi₀).symm)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

omit [Finite ι] in
 
theorem finprod_iSup_eq {x : ι → K} :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i))
      = ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i, FinitePlace.mk v (x i) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]

 
theorem hasFiniteMulSupport_iSup_mk {x : ι → K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport
      fun v : HeightOneSpectrum (𝓞 K) ↦ ⨆ i, FinitePlace.mk v (x i) := by
  have h := FinitePlace.baysSadHasFiniteMulSupport_iSup (K := K) hx
  refine Set.Finite.subset (h.preimage
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn) fun v hv ↦ ?_
  simp only [Set.mem_preimage, Function.mem_mulSupport] at hv ⊢
  simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using hv

omit [Finite ι] in
 
theorem iSup_mk_le_one {x : ι → K} (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) ≤ 1 :=
  Real.iSup_le (fun i ↦ (FinitePlace.mk_apply_le_one_iff v (x i)).mpr (hxS i v (by simpa using hv)))
    zero_le_one

 
theorem finprod_iSup_le_prod {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) ≤ ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  classical
  rw [finprod_iSup_eq]
  set F : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ ⨆ i, FinitePlace.mk v (x i) with hF
  set G : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ if v ∈ S then F v else 1 with hG
  have hF0 : ∀ v, 0 ≤ F v := fun v ↦ Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _
  have hGv : ∀ v, G v = if v ∈ S then F v else 1 := fun _ ↦ rfl
  have hGsupp : Function.mulSupport G ⊆ (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    by_contra hvS
    have hvS' : v ∉ S := by simpa using hvS
    exact hv (by rw [hGv]; simp [hvS'])
  have hGfin : Function.HasFiniteMulSupport G := (S.finite_toSet).subset hGsupp
  have hFG : F ≤ G := fun v ↦ by
    rw [hGv]
    split_ifs with hv
    · exact le_rfl
    · exact iSup_mk_le_one S hxS hv
  calc ∏ᶠ v, F v ≤ ∏ᶠ v, G v :=
        finprod_le_finprod₀ (hasFiniteMulSupport_iSup_mk hx) hF0 hGfin hFG
    _ = ∏ v ∈ S, G v := finprod_eq_finsetProd_of_mulSupport_subset G (by simpa using hGsupp)
    _ = ∏ v ∈ S, F v := Finset.prod_congr rfl fun v hv ↦ by rw [hGv]; simp [hv]


 
theorem mulHeight_le_prod_of_forall_mem_integer {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight x ≤ (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  refine mul_le_mul_of_nonneg_left (finprod_iSup_le_prod S hx hxS) ?_
  exact Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _



 

end NumberField
end
section BaysRootTmp_195_197
open NumberField
open Height IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
omit [Finite ι] in
def Set.IsPrimitive (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) : Prop :=
  (∀ i, x i ∈ S.integer K) ∧ (1 : K) ∈ Submodule.span ↥(S.integer K) (Set.range x)

end BaysRootTmp_195_197
section
open Height IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_195_202
open NumberField
open Height IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
omit [Finite ι] in
theorem Set.isPrimitive_iff [Fintype ι] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) :
    S.IsPrimitive x ↔ (∀ i, x i ∈ S.integer K) ∧
      ∃ c : ι → K, (∀ i, c i ∈ S.integer K) ∧ ∑ i, c i * x i = 1 := by
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, by simpa [Algebra.smul_def] using hc⟩
  · rintro ⟨c, hcmem, hc⟩
    exact ⟨fun i ↦ ⟨c i, hcmem i⟩, by simpa [Algebra.smul_def] using hc⟩

end BaysRootTmp_195_202
section
open Height IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_195_214
open NumberField
open Height IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
omit [Finite ι] in
theorem Set.IsPrimitive.ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} {x : ι → K}
    (h : S.IsPrimitive x) : x ≠ 0 := by
  rintro rfl
  have hle : Submodule.span ↥(S.integer K) (Set.range (0 : ι → K)) ≤ ⊥ :=
    Submodule.span_le.mpr (by rintro y ⟨i, rfl⟩; simp)
  simpa using hle h.2


 
end BaysRootTmp_195_214
section
open Height IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

theorem iSup_mk_eq_one_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) = 1 := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hxS, c, hcS, hc⟩ := (Set.isPrimitive_iff _ x).mp hprim
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at hc
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine le_antisymm (iSup_mk_le_one S hxS hv) ?_
  have hna : IsNonarchimedean (FinitePlace.mk v : K → ℝ) := map_add_le_max _
  have h1 : (1 : ℝ) = FinitePlace.mk v (∑ i, c i * x i) := by rw [hc, map_one]
  obtain ⟨i, -, hi⟩ := hna.finset_image_add_of_nonempty (g := fun i ↦ c i * x i) hne
  rw [← h1] at hi
  refine hi.trans ?_
  rw [map_mul]
  refine le_trans (mul_le_of_le_one_left (apply_nonneg _ _)
    ((FinitePlace.mk_apply_le_one_iff v (c i)).mpr (hcS i v (by simpa using hv)))) ?_
  exact Finite.le_ciSup_of_le i le_rfl


 
theorem mulHeight_eq_prod_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x) :
    mulHeight x = (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) := by
  classical
  rw [NumberField.mulHeight_eq hprim.ne_zero, finprod_iSup_eq]
  congr 1
  refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
  by_contra hvS
  exact hv (iSup_mk_eq_one_of_isPrimitive S hprim (by simpa using hvS))



 



 
theorem exists_isPrimitive_mul (S : Set (HeightOneSpectrum (𝓞 K)))
    [IsPrincipalIdealRing ↥(S.integer K)] {x : ι → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ S.IsPrimitive fun i ↦ c * x i := by
  classical
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) x
  set d : K := algebraMap (𝓞 K) K (b : 𝓞 K) with hd
  have hd0 : d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero b.2)
  have hy : ∀ i, d * x i ∈ S.integer K := fun i ↦ by
    obtain ⟨a, ha⟩ := hb i (Finset.mem_univ i)
    have hdx : d * x i = algebraMap (𝓞 K) K a := by rw [ha, hd, Algebra.smul_def]
    rw [hdx]
    exact Subalgebra.algebraMap_mem _ a
  set Y : ι → ↥(S.integer K) := fun i ↦ ⟨d * x i, hy i⟩ with hY
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range Y))
  have hY0 : Y i₀ ≠ 0 := fun h ↦
    mul_ne_zero hd0 hi₀ (by simpa [hY] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h)
  have hgmem : Y i₀ ∈ Ideal.span (Set.range Y) := Submodule.subset_span ⟨i₀, rfl⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg, Submodule.span_singleton_eq_bot.mpr rfl] at hgmem
    exact hY0 hgmem
  have hgK : (g : K) ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
  refine ⟨(g : K)⁻¹ * d, mul_ne_zero (inv_ne_zero hgK) hd0, (Set.isPrimitive_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro i
    have hmem : Y i ∈ (↥(S.integer K) ∙ g) := by
      rw [← hg]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have haK : (g : K) * (a : K) = d * x i := by
      simpa [hY, Algebra.smul_def, mul_comm] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) ha
    have hval : (g : K)⁻¹ * d * x i = (a : K) := by
      have hassoc : (g : K)⁻¹ * d * x i = (g : K)⁻¹ * (d * x i) := by ring
      rw [hassoc, ← haK, ← mul_assoc, inv_mul_cancel₀ hgK, one_mul]
    rw [hval]
    exact a.2
  · have hgspan : g ∈ Ideal.span (Set.range Y) := by
      rw [hg]; exact Submodule.mem_span_singleton_self g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)).mp hgspan
    refine ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, ?_⟩
    have hcK : ∑ i, (c i : K) * (d * x i) = (g : K) := by
      have := congrArg (fun t : ↥(S.integer K) ↦ (t : K)) hc
      simpa [hY, Algebra.smul_def] using this
    calc ∑ i, (c i : K) * ((g : K)⁻¹ * d * x i)
        = (g : K)⁻¹ * ∑ i, (c i : K) * (d * x i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by rw [hcK, inv_mul_cancel₀ hgK]




 
theorem exists_finset_superset_forall_exists_mulHeight_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧
      ∀ x : ι → K, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
        mulHeight x = (∏ v : InfinitePlace K, (⨆ i, v (c * x i)) ^ v.mult)
          * ∏ v ∈ S', ⨆ i, FinitePlace.mk v (c * x i) := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ :=
    exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
      S.finite_toSet
  have hcoe : (hTfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) = T := hTfin.coe_toFinset
  refine ⟨hTfin.toFinset, fun v hv ↦ by simpa [hTfin.mem_toFinset] using hST hv, fun x hx ↦ ?_⟩
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, ?_⟩
  have hsmul : mulHeight (fun i ↦ c * x i) = mulHeight x := by
    have h := Height.mulHeight_smul_eq_mulHeight (K := K) x hc0
    have he : (c • x) = fun i ↦ c * x i := by funext i; simp
    rwa [he] at h
  rw [← hsmul]
  exact mulHeight_eq_prod_of_isPrimitive hTfin.toFinset (by rwa [hcoe])



 



 
theorem prod_apply_eq_one_of_mem_unit (S : Finset (HeightOneSpectrum (𝓞 K))) {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ((∏ v : InfinitePlace K, v (u : K) ^ v.mult) * ∏ v ∈ S, FinitePlace.mk v (u : K)) = 1 := by
  have h := NumberField.prod_abs_eq_one (K := K) (x := (u : K)) (Units.ne_zero u)
  rwa [NumberField.SUnit.finprod_apply_eq_prod (S := S) ⟨u, hu⟩] at h

 



 
example (S : Set (HeightOneSpectrum (𝓞 K))) {x : ι → K}
    (hx : ∀ i, x i ∈ S.integer K) {i₀ : ι} (h : x i₀ = 1) : S.IsPrimitive x :=
  ⟨hx, h ▸ Submodule.subset_span ⟨i₀, rfl⟩⟩


 
example (S : Set (HeightOneSpectrum (𝓞 K))) {u : Kˣ} (hu : u ∈ S.unit K) :
    S.IsPrimitive ![(1 : K), (u : K)] :=
  ⟨fun i ↦ by fin_cases i <;> simp [Set.mem_integer_of_mem_unit hu, one_mem],
    Submodule.subset_span ⟨0, rfl⟩⟩






 
example [Nonempty ι] :
    mulHeight (fun _ : ι ↦ ((2 : ℚ) : K))
      ≠ (∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
        * ∏ v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))),
            ⨆ _ : ι, FinitePlace.mk v ((2 : ℚ) : K) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h2 : ((2 : ℚ) : K) ≠ 0 := by simp
  have hlhs : mulHeight (fun _ : ι ↦ ((2 : ℚ) : K)) = 1 := by
    have he : (fun _ : ι ↦ ((2 : ℚ) : K)) = ((2 : ℚ) : K) • (1 : ι → K) := by funext i; simp
    rw [he, Height.mulHeight_smul_eq_mulHeight _ h2, Height.mulHeight_one]
  have htwo : ∀ w : InfinitePlace K, w (((2 : ℚ) : K)) = 2 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hrhs : ((∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
      * ∏ v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), ⨆ _ : ι, FinitePlace.mk v ((2 : ℚ) : K))
      = 2 ^ Module.finrank ℚ K := by
    rw [Finset.prod_empty, mul_one]
    calc (∏ v : InfinitePlace K, (⨆ _ : ι, v ((2 : ℚ) : K)) ^ v.mult)
        = ∏ v : InfinitePlace K, (2 : ℝ) ^ v.mult :=
          Finset.prod_congr rfl fun v _ ↦ by rw [ciSup_const, htwo v]
      _ = 2 ^ ∑ v : InfinitePlace K, v.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ Module.finrank ℚ K := by rw [← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [hlhs, hrhs]
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) hd.ne').ne

end NumberField
end
end BaysSec_195

section BaysSec_196

















 

open NumberField Real Filter

namespace Matveev.Baker

 
def orders (N T : ℕ) : Finset (ℕ × (Fin N → ℕ)) :=
  (Finset.range (T + 1) ×ˢ Fintype.piFinset fun _ : Fin N ↦ Finset.range (T + 1)).filter
    fun mm ↦ mm.1 + ∑ r, mm.2 r ≤ T

lemma mem_orders {N T : ℕ} {mm : ℕ × (Fin N → ℕ)} :
    mm ∈ orders N T ↔ mm.1 + ∑ r, mm.2 r ≤ T := by
  simp only [orders, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, fun r ↦ ?_⟩, h⟩⟩
  have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (mm.2 i)) (Finset.mem_univ r)
  omega

lemma card_orders_le (N T : ℕ) : (orders N T).card ≤ (T + 1) ^ (N + 1) := by
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
    Finset.card_univ, Fintype.card_fin, pow_succ, mul_comm]

 
def rows (N R T : ℕ) : Finset (ℕ × ℕ × (Fin N → ℕ)) := Finset.Icc 1 R ×ˢ orders N T

lemma card_rows_le (N R T : ℕ) : (rows N R T).card ≤ R * (T + 1) ^ (N + 1) := by
  rw [rows, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (card_orders_le N T)

 
noncomputable def houseBound (N : ℕ) (G : ℝ) (L R T : ℕ) : ℝ :=
  (T + 1) * ((2 * (L + 1) * G) ^ T * (R + 1) ^ L) * (2 * (L + 1) * G) ^ T *
    G ^ ((N + 1) * (R * L))

lemma one_le_houseBound {N : ℕ} {G : ℝ} (hG : 1 ≤ G) (L R T : ℕ) : 1 ≤ houseBound N G L R T := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
  have hT : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hR : (1 : ℝ) ≤ R + 1 := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  unfold houseBound
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2)
      (one_le_pow₀ hR))) (one_le_pow₀ h2)) (one_le_pow₀ hG)

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}





 
theorem exists_p_vanishes (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    (L R T : ℕ)
    (hcount : 2 * (R * (T + 1) ^ (N + 1) * Module.finrank ℚ K) ≤ (L + 1) ^ (N + 2)) :
    ∃ p : Idx N → ℤ, (∃ j ∈ box N L, p j ≠ 0) ∧
      (∀ j, (|p j| : ℝ) ≤ ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (siegelConst K * houseBound N G L R T)) ∧
      (A.toData σ ℓ).Vanishes (box N L) (fun j ↦ (p j : ℂ)) R T := by
  classical
  
  let a : rows N R T → box N L → 𝓞 K := fun i j ↦
    ⟨(scale δ L i.1.1 i.1.2.1 i.1.2.2 : K) * A.τ j.1 i.1.2.1 i.1.2.2 i.1.1,
      A.isIntegral_scale_mul_τ iα iαn iβ iβ₀ i.1.1 i.1.2.1 i.1.2.2 j.2⟩
  have hA : ∀ i j, house (a i j : K) ≤ houseBound N G L R T := by
    rintro ⟨⟨l, m₀, m⟩, hi⟩ ⟨j, hj⟩
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp hi
    rw [Finset.mem_Icc] at hl
    have hm' := mem_orders.mp hm
    simp only at hm'
    have hG0 : 0 ≤ G := by linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * G := by nlinarith
    refine (A.house_scale_mul_τ_le hG hδG gα gαn gβ gβ₀ hj l m₀ m).trans ?_
    unfold houseBound
    have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ T + 1)
    have e2 : (2 * ((L : ℝ) + 1) * G) ^ m₀ ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e3 : ((l : ℝ) + 1) ^ L ≤ ((R : ℝ) + 1) ^ L := by
      gcongr; exact_mod_cast hl.2
    have e4 : (2 * ((L : ℝ) + 1) * G) ^ (∑ r, m r) ≤ (2 * ((L : ℝ) + 1) * G) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e5 : G ^ ((N + 1) * (l * L)) ≤ G ^ ((N + 1) * (R * L)) :=
      pow_le_pow_right₀ hG (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl.2))
    gcongr
  
  set D := Module.finrank ℚ K
  have hcardα : Fintype.card (rows N R T) ≤ R * (T + 1) ^ (N + 1) := by
    rw [Fintype.card_coe]; exact card_rows_le N R T
  have hcardβ : Fintype.card (box N L) = (L + 1) ^ (N + 2) := by
    rw [Fintype.card_coe, card_box]
  have hMD : 2 * (Fintype.card (rows N R T) * D) ≤ Fintype.card (box N L) := by
    rw [hcardβ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D hcardα)).trans hcount
  have hNu : 1 ≤ Fintype.card (box N L) := by rw [hcardβ]; exact Nat.one_le_pow _ _ (by omega)
  have hlt : Fintype.card (rows N R T) * D < Fintype.card (box N L) := by
    generalize Fintype.card (rows N R T) * D = MD at hMD
    omega
  obtain ⟨x, hx0, hxsol, hxbd⟩ := exists_ne_zero_int_vec_sum_eq_zero K a hA hlt
  let p : Idx N → ℤ := fun j ↦ if h : j ∈ box N L then x ⟨j, h⟩ else 0
  have hpx : ∀ j : box N L, p j = x j := fun j ↦ by simp [p, j.2]
  refine ⟨p, ?_, ?_, ?_⟩
  · 
    by_contra h
    push Not at h
    exact hx0 (baysFunext fun j ↦ by rw [← hpx j]; exact h j j.2)
  · 
    intro j
    have hbase : 1 ≤ (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNu) (le_max_left _ _)
    have hexp : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
        ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ)) ≤ 1 := by
      have h1 : ((2 * (Fintype.card (rows N R T) * D) : ℕ) : ℝ) ≤ Fintype.card (box N L) := by
        exact_mod_cast hMD
      have h2 : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) < Fintype.card (box N L) := by
        exact_mod_cast hlt
      rw [div_le_one (by linarith)]
      push_cast at h1 ⊢
      linarith
    have hbd : ((Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T)) ^
        (((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
          ((Fintype.card (box N L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ))) ≤
        (Fintype.card (box N L) : ℝ) * max 1 (siegelConst K * houseBound N G L R T) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
    rw [hcardβ] at hbd
    push_cast at hbd
    by_cases hj : j ∈ box N L
    · rw [hpx ⟨j, hj⟩]
      exact (hxbd ⟨j, hj⟩).trans (by rw [hcardβ] at *; push_cast at *; exact hbd)
    · simp only [p, hj, dite_false, Int.cast_zero, abs_zero]
      exact (by positivity : (0 : ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])) (le_max_left _ _))
  · 
    intro l hl1 hlR m₀ m hm
    have hi : (l, m₀, m) ∈ rows N R T :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlR⟩, mem_orders.mpr hm⟩
    have hrow := hxsol ⟨(l, m₀, m), hi⟩
    have hscale : (scale δ L l m₀ m : K) ≠ 0 := by
      rw [scale, Nat.cast_pow]; exact pow_ne_zero _ (by exact_mod_cast hδ.ne')
    have hξ : A.ξ (box N L) p m₀ m l = 0 := by
      have : (scale δ L l m₀ m : K) * A.ξ (box N L) p m₀ m l = 0 := by
        rw [← hrow, ξ, Finset.mul_sum, ← Finset.sum_coe_sort (box N L)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [a, hpx j]
        change _ = ((scale δ L l m₀ m : K) * A.τ j m₀ m l) * (x j : K)
        ring
      exact (mul_eq_zero.mp this).resolve_left hscale
    rw [f_natCast hℓ hℓn hrel, hξ, map_zero, mul_zero]

end AlgData


 
lemma lemma2_exponent {N k : ℕ} (hk : 2 * N + 5 ≤ k) :
    k + 2 * k * (N + 1) + 1 ≤ (2 * k - 2) * (N + 2) := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k1 + 1) - 2 = 2 * k1 by omega]
  nlinarith


 
lemma lemma2_count {N k t D : ℕ} (hk : 2 * N + 5 ≤ k) (ht : 2 ^ (N + 2) * D ≤ t) (ht1 : 1 ≤ t) :
    2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D) ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := by
  have h1 : (t ^ (2 * k) + 1) ^ (N + 1) ≤ 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by
    calc (t ^ (2 * k) + 1) ^ (N + 1) ≤ (2 * t ^ (2 * k)) ^ (N + 1) :=
          Nat.pow_le_pow_left (by have := Nat.one_le_pow (2 * k) t ht1; omega) _
      _ = 2 ^ (N + 1) * t ^ (2 * k * (N + 1)) := by rw [mul_pow, ← pow_mul]
  set E := k + 2 * k * (N + 1)
  calc 2 * (t ^ k * (t ^ (2 * k) + 1) ^ (N + 1) * D)
      ≤ 2 * (t ^ k * (2 ^ (N + 1) * t ^ (2 * k * (N + 1))) * D) := by gcongr
    _ = (2 ^ (N + 2) * D) * t ^ E := by rw [pow_add t k]; ring
    _ ≤ t * t ^ E := Nat.mul_le_mul_right _ ht
    _ = t ^ (E + 1) := by ring
    _ ≤ t ^ ((2 * k - 2) * (N + 2)) := Nat.pow_le_pow_right ht1 (lemma2_exponent hk)
    _ = (t ^ (2 * k - 2)) ^ (N + 2) := by rw [pow_mul]
    _ ≤ (t ^ (2 * k - 2) + 1) ^ (N + 2) := Nat.pow_le_pow_left (Nat.le_succ _) _

 
noncomputable def lemma2Const (N k : ℕ) (G : ℝ) : ℝ :=
  ((N : ℝ) + 3) * (2 + 2 * k) + 2 * (4 * G + 2 * k) + (2 + k) + (N + 1) * G


 
lemma lemma2_numerics {N k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) {G : ℝ} (hG : 1 ≤ G) :
    ((N : ℝ) + 2) * log (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) +
        log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) ≤
      lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) := by
  unfold lemma2Const
  set x : ℝ := (t : ℝ) with hx_def
  have hx : 1 ≤ x := by rw [hx_def]; exact_mod_cast ht
  have hx0 : 0 ≤ x := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : ∀ (c : ℝ) (a : ℕ), 1 ≤ c → log (c * x ^ a) ≤ c + a * x := fun c a hc ↦ by
    rw [log_mul (by positivity) (by have := hpow1 a; positivity), log_pow]
    have := mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
    linarith [log_le_self (by linarith : (0 : ℝ) ≤ c)]
  have hcx : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c + d * x ≤ (c + d) * x := fun c d hc hd ↦ by nlinarith
  have hL : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hR : ((t ^ k : ℕ) : ℝ) = x ^ k := by push_cast; rfl
  have hT : ((t ^ (2 * k) : ℕ) : ℝ) = x ^ (2 * k) := by push_cast; rfl
  have hLT : x ^ (2 * k - 2) ≤ x ^ (2 * k) := hmono _ _ (by omega)
  have hx3 : x ≤ x ^ (3 * k - 1) := by simpa using hmono 1 (3 * k - 1) (by omega)
  
  have a1 : log (x ^ (2 * k - 2) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k - 2) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a2 : log (x ^ (2 * k) + 1) ≤ (2 + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ (2 * k) + 1 ≤ 2 * x ^ (2 * k))).trans
      ((hlog 2 (2 * k) (by norm_num)).trans ?_)
    · linarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by norm_num) (by positivity)
  have a3 : log (2 * (x ^ (2 * k - 2) + 1) * G) ≤ (4 * G + 2 * k) * x := by
    refine (log_le_log (by positivity) (?_ : 2 * (x ^ (2 * k - 2) + 1) * G ≤
      (4 * G) * x ^ (2 * k))).trans ((hlog (4 * G) (2 * k) (by linarith)).trans ?_)
    · nlinarith [hpow1 (2 * k)]
    · push_cast; exact hcx _ _ (by positivity) (by positivity)
  have a4 : log (x ^ k + 1) ≤ (2 + k) * x := by
    refine (log_le_log (by positivity) (?_ : x ^ k + 1 ≤ 2 * x ^ k)).trans
      ((hlog 2 k (by norm_num)).trans (hcx _ _ (by norm_num) hk0))
    linarith [hpow1 k]
  have a5 : log G ≤ G := log_le_self hG0
  
  have b1 : x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) ≤
      (4 * G + 2 * k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G)
        ≤ x ^ (2 * k) * ((4 * G + 2 * k) * x) :=
          mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = (4 * G + 2 * k) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b2 : x ^ (2 * k - 2) * log (x ^ k + 1) ≤ (2 + k) * x ^ (3 * k - 1) := by
    calc x ^ (2 * k - 2) * log (x ^ k + 1) ≤ x ^ (2 * k - 2) * ((2 + k) * x) :=
          mul_le_mul_of_nonneg_left a4 (by positivity)
      _ = (2 + k) * x ^ (2 * k - 2 + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have b3 : ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G ≤
      (N + 1) * G * x ^ (3 * k - 1) := by
    have : x ^ k * x ^ (2 * k - 2) ≤ x ^ (3 * k - 1) := by
      rw [← pow_add]; exact hmono _ _ (by omega)
    calc ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G
        ≤ ((N : ℝ) + 1) * x ^ (3 * k - 1) * G := by
          have := log_nonneg hG
          gcongr
      _ = _ := by ring
  have b4 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) + log (x ^ (2 * k) + 1) ≤
      ((N : ℝ) + 3) * (2 + 2 * k) * x ^ (3 * k - 1) := by
    have h1 : ((N : ℝ) + 2) * log (x ^ (2 * k - 2) + 1) ≤ ((N : ℝ) + 2) * ((2 + 2 * k) * x) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have h2 : (2 + 2 * (k : ℝ)) * x ≤ (2 + 2 * k) * x ^ (3 * k - 1) :=
      mul_le_mul_of_nonneg_left hx3 (by positivity)
    nlinarith
  
  have hH : log (houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))) =
      log (x ^ (2 * k) + 1) + (x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        x ^ (2 * k - 2) * log (x ^ k + 1)) + x ^ (2 * k) * log (2 * (x ^ (2 * k - 2) + 1) * G) +
        ((N : ℝ) + 1) * (x ^ k * x ^ (2 * k - 2)) * log G := by
    have hb : 0 < 2 * (x ^ (2 * k - 2) + 1) * G := by positivity
    unfold houseBound
    rw [hL, hR, hT, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
      log_pow, log_pow]
    push_cast
    ring
  rw [hH, hL]
  nlinarith

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}




 
theorem lemma2 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) := by
  set D := Module.finrank ℚ K
  set c₀ := log (max 1 (siegelConst K)) with hc₀
  filter_upwards [eventually_ge_atTop (2 ^ (N + 2) * D), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (lemma2Const N k G + c₀)] with t h1 h2 h3
  obtain ⟨p, hp0, hpb, hpv⟩ := exists_p_vanishes hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ
    gβ₀ (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) (lemma2_count hk h1 h2)
  have hnum := lemma2_numerics (N := N) (by omega : 2 ≤ k) h2 hG
  refine ⟨p, hp0, fun j _ ↦ ?_, hpv⟩
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (hpb j).trans ?_
  have hH1 := one_le_houseBound (N := N) hG (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k))
  generalize houseBound N G (t ^ (2 * k - 2)) (t ^ k) (t ^ (2 * k)) = H at hH1 hnum ⊢
  have hc₀0 : 0 ≤ c₀ := log_nonneg (le_max_left _ _)
  have hx : (1 : ℝ) ≤ t := by exact_mod_cast h2
  have hL1 : (1 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((t ^ (2 * k - 2) : ℕ) : ℝ))]
  have hmax : max 1 (siegelConst K * H) ≤ max 1 (siegelConst K) * H :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hH1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hC₂0 : 0 ≤ lemma2Const N k G := by unfold lemma2Const; positivity
  have hpow : (1 : ℝ) ≤ (t : ℝ) ^ (3 * k - 1) := one_le_pow₀ hx
  have hfinal : lemma2Const N k G * (t : ℝ) ^ (3 * k - 1) + c₀ ≤ (t : ℝ) ^ (3 * k) := by
    have : (t : ℝ) ^ (3 * k) = (t : ℝ) * (t : ℝ) ^ (3 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    nlinarith
  push_cast at hL1 ⊢
  rw [← exp_log (by positivity : (0 : ℝ) < ((t : ℝ) ^ (2 * k - 2) + 1) ^ (N + 2) *
    max 1 (siegelConst K * H))]
  refine exp_le_exp.mpr ?_
  rw [log_mul (by positivity) (by positivity), log_pow]
  have hlogmax : log (max 1 (siegelConst K * H)) ≤ c₀ + log H := by
    rw [hc₀, ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) hmax
  push_cast at hnum ⊢
  linarith




 
theorem lemma2_lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, Height.logHeight₁ (A.α r) ≤ B) (hαn : Height.logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, Height.logHeight₁ (A.β r) ≤ B) (hβ₀ : Height.logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 5 ≤ k) :
    ∀ᶠ t : ℕ in atTop, ∃ p : Idx N → ℤ, (∃ j ∈ box N (t ^ (2 * k - 2)), p j ≠ 0) ∧
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) ∧
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  filter_upwards [lemma2 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hk,
    lemma4 hℓ hℓn hrel (by omega : 1 ≤ k) hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀] with t h2 h4
  obtain ⟨p, hp0, hpb, hpv⟩ := h2
  exact ⟨p, hp0, hpb, h4 p hpb hpv⟩

end AlgData

end Matveev.Baker
end BaysSec_196

section BaysSec_197

namespace Q475

 
def BakerLog : Prop := ∀ (r : ℕ) (β : Fin r → ℂ), LinearIndependent ℚ β →
    (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) → LinearIndependent (algebraicClosure ℚ ℂ) β

theorem bays_dagger (HB : BakerLog) (HL : LaurentLog) (HC : LaurentConstant)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n) (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ¬ DenseGraph V Λ := by
  classical
  intro h
  obtain ⟨U,hU⟩ := generic_filter V Λ hir h
  let x : Hits V Λ → Fin n → ℂ := fun a => a.val
  obtain ⟨r, β, hli, ha, N, hN, hrep⟩ := generator_representation Λ hfg halg
  choose M k hM using fun a : Hits V Λ => hrep a.val a.property.1
  obtain ⟨ζ,hζ,ht⟩ := generator_untwist U β N hN x M k hM
  let α := fun j => Complex.exp (β j / (N : ℂ))
  have hα : ∀ j, α j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hz : ∀ i, ζ i ≠ 0 := by
    intro i hi
    simpa [hi,hN.ne'] using hζ i
  have hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0 :=
    fun z he => generator_exp_div_independent β hli N hN z 1 Nat.one_pos (by rw [pow_one]; exact he)
  have hy : ∀ i, expColumn V Λ U i ≠ 0 := fun i =>
    (germHom_ne_zero U _).mpr (Filter.Eventually.of_forall fun a => Complex.exp_ne_zero _)
  refine arithmetic_contradiction HL HC hn U (expColumn V Λ U) hy (fun a => rowMap (M a))
    α hα hi (fun v => ∏ i, ζ i ^ v i) (generator_character U x M α ζ hα hz ht)
    (generic_free V Λ U hfree hU) ?_
  intro hai
  apply generator_row_algebraic U M (IntermediateField.adjoin ℂ (Set.range (expColumn V Λ U)))
  refine matrix_algebraic U x β M k N (fun a i => halg a.val a.property.1 i)
    (HB _ _ hli ?_) hM (dim_to_algebraic V Λ U hd hai)
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero, Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one
  · simp only [Fin.cons_succ]
    exact ha i

end Q475
end BaysSec_197

section BaysSec_198

open Filter

namespace Q475

 
theorem algebraic_coset_of_blocks (hdiv : FunctionFieldDivisors)
    (hder : FunctionFieldDerivations) {n : ℕ} {ι : Type*} (U : Ultrafilter ι)
    (x : ι → Fin n → ℂ) (Γ : AddSubgroup (Fin n → ℂ)) (hfg : Γ.FG)
    (hx : ∀ᶠ a in (U : Filter ι), x a ∈ Γ) (B : Finset (ExpBlock n))
    (hspan : Submodule.span ℚ (blockDifferences B) = ⊤)
    (hmin : ∀ᶠ a in (U : Filter ι), ∀ b ∈ B, b.Minimal (graph (x a))) :
    ∃ b ∈ Γ, ∀ᶠ a in (U : Filter ι), ∀ i,
      IsAlgebraic ℚ (Complex.exp (x a i) / Complex.exp (b i)) := by
  classical
  obtain ⟨V, hV, hcoeff, r, g, hg, hrep⟩ := fg_gamma_values Γ hfg B
  obtain ⟨F, hF, hgF, T, hT, hlift⟩ := fg_function_field V hV g
  obtain ⟨P⟩ := hdiv F hF
  obtain ⟨D, hconst⟩ := hder F hF
  let t : Fin r → F := fun j => ⟨g j, hgF j⟩
  have ht (j) : t j ≠ 0 := fun h => hg j (congrArg Subtype.val h)
  have hchoice (a : ι) (i : Fin n) :
      ∃ m : Fin r → ℤ, x a ∈ Γ → Complex.exp (x a i) = ∏ j, g j ^ m j := by
    by_cases h : x a ∈ Γ
    · obtain ⟨m, hm⟩ := hrep (x a) h i
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose m hm using hchoice
  let y : ι → Fin n → F := fun a i => ∏ j, t j ^ m a i j
  have hy (a) (i) : y a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (ht j)
  have hyexp (a) (ha : x a ∈ Γ) (i) : (y a i : ℂ) = Complex.exp (x a i) := by
    change algebraMap F ℂ (∏ j, t j ^ m a i j) = Complex.exp (x a i)
    rw [hm a i ha, map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀]; rfl
  obtain ⟨W, hW, hlog⟩ := smul_log_character D t ht
  obtain ⟨S, hs, hsupp⟩ := finite_order_support P t ht
  have heq := fixed_order_vector F D hconst P T W hT hW U x y B hspan hmin
    (hx.mono hyexp)
    (hx.mono fun a ha b hb u hu => hlift _ (hcoeff _ ha b hb u hu))
    (Eventually.of_forall fun a => hlog (y a) (fun i => ⟨m a i, rfl⟩))
  obtain ⟨b, hb, hrat⟩ := select_constant_ratios P U y (fun a => x a ∈ Γ) hx
    (Eventually.of_forall hy) S hs
    (Eventually.of_forall fun a ν hν hout i => hsupp ν hν hout (m a i)) heq
  refine ⟨x b, hb, ?_⟩
  filter_upwards [hx, hrat] with a ha h
  intro i
  obtain ⟨c, hc⟩ := h i
  have hcast := congrArg (algebraMap F ℂ) hc
  rw [← IsScalarTower.algebraMap_apply, map_div₀] at hcast
  change (c : ℂ) = (y a i : ℂ) / (y b i : ℂ) at hcast
  rw [hyexp a ha i, hyexp b hb i] at hcast
  rw [← hcast]
  exact mem_algebraicClosure_iff.mp c.property

end Q475
end BaysSec_198
