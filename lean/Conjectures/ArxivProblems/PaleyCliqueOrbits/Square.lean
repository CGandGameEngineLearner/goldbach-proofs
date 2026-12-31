import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap

/-!
# Equality in extension degree two

The rank loss for a dispersed point set is charged across disjoint
translation windows. The factor estimates treat the remaining cases.
-/

/-! Successive evaluation spaces. A bound at a single width controls all
later widths, even when the diagonal operator is singular. -/

noncomputable section

namespace PaleySquare.Edge

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {p m n : ℕ} {x : ι → K}
  {W V : Submodule K K[X][Y]} {U : Submodule K K[X]}

def moment (x : ι → K) (p j : ℕ) (D : K[X]) : ι → K :=
  fun i => x i ^ j * D.eval (x i ^ p)

def win (x : ι → K) (p : ℕ) (U : Submodule K K[X]) (m : ℕ) : Submodule K (ι → K) :=
  Submodule.span K {v | ∃ j < m, ∃ D ∈ U, v = moment x p j D}

lemma win_mem {D : K[X]} {j : ℕ} (hD : D ∈ U) (hj : j < m) :
    moment x p j D ∈ win x p U m :=
  Submodule.subset_span ⟨j,hj,D,hD,rfl⟩

lemma win_mono (h : m ≤ n) : win x p U m ≤ win x p U n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,D,hD,rfl⟩
  exact win_mem hD (hj.trans_le h)

def step (x : ι → K) := LinearMap.mulLeft K x

lemma shifted (j) (D : K[X]) : step x (moment x p j D) = moment x p (j+1) D := by
  ext i
  change x i * (_ * _) = _ * _
  rw [pow_succ',mul_assoc]

lemma win_shift : (win x p U m).map (step x) ≤ win x p U (m+1) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,D,hD,rfl⟩
  change step x (moment x p j D) ∈ win x p U (m+1)
  rw [shifted]
  exact win_mem hD (by omega)

lemma win_recur (hm : 0 < m) :
    win x p U (m+1) = win x p U m ⊔ (win x p U m).map (step x) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (win_mono (by omega)) win_shift)
  rintro _ ⟨j,hj,D,hD,rfl⟩
  cases j with
  | zero => exact Submodule.mem_sup_left (win_mem hD hm)
  | succ i => exact Submodule.mem_sup_right ⟨_,win_mem hD (show i < m by omega),shifted _ _⟩

variable [Fintype ι]

/-- The increment in rank cannot increase. -/
lemma concave (n : ℕ) :
    finrank K (win x p U (n+2)) + finrank K (win x p U n) ≤
      2 * finrank K (win x p U (n+1)) := by
  let A := win x p U n
  let B := win x p U (n+1)
  have h : A ≤ B := win_mono (by omega)
  have hi : A.map (step x) ≤ B ⊓ B.map (step x) :=
    le_inf win_shift (Submodule.map_mono h)
  have hc := Submodule.finrank_mono hi
  have hm := dim_map_drop h (step x)
  have he := Submodule.finrank_sup_add_finrank_inf_eq B (B.map (step x))
  rw [win_recur (show 0 < n+1 by omega)]
  change finrank K ↥(B ⊔ B.map (step x)) + finrank K A ≤ 2 * finrank K B
  omega

lemma grow (h : finrank K (win x p U m) < 2*m) (hn : m ≤ n) :
    finrank K (win x p U n) + m ≤ finrank K (win x p U m) + n := by
  let f := fun i => finrank K (win x p U i)
  have cc (i) : f (i+1+1) + f i ≤ 2 * f (i+1) := concave i
  have aux (k) (hk : k ≤ m) (h2 : f (k+1) ≥ f k + 2) : 2*k ≤ f k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have ht : f (k+1) ≥ f k + 2 := by have := cc k; omega
      have := ih (by omega) ht
      omega
  change f m < 2*m at h
  have h1 (k) (hk : m ≤ k) : f (k+1) ≤ f k + 1 := by
    induction k, hk using Nat.le_induction with
    | base => by_contra! hh; exact h.not_ge (aux m le_rfl (by omega))
    | succ j _ hj => have := cc j; omega
  change f n + m ≤ f m + n
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj _ => have := h1 j hj; omega

lemma window_floor {D : K[X]} (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ p) (hne : D ≠ 0)
    (hn : 0 < n) (hcard : D.natDegree + n ≤ Fintype.card ι)
    (L : Submodule K (ι → K)) (h : ∀ j < n, moment x p j D ∈ L) :
    n ≤ finrank K L := by
  classical
  let b := fun j : Fin n => moment x p j.val D
  have hi : LinearIndependent K b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply vecPoly_zero
    let S := univ.filter fun i => D.eval (x i ^ p) = 0
    have hs : S.card ≤ D.natDegree := by
      by_contra! h'
      apply hne
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D (hy.comp (f := fun i : S => i.val)
        Subtype.val_injective) ?_ (by simpa using h')
      exact fun i => (mem_filter.mp i.property).2
    let G := univ \ S
    have hg : n ≤ G.card := by
      rw [show G = univ \ S from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (vecPoly c)
      (hx.comp (f := fun i : G => i.val) Subtype.val_injective) ?_
      ((vecPoly_degree hn _).trans_le (by simpa using hg))
    intro i
    have he := congrFun hc i.val
    have hne' : D.eval (x i.val ^ p) ≠ 0 := fun heq =>
      (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨mem_univ _,heq⟩)
    apply (mul_eq_zero.mp (show (vecPoly c).eval (x i.val) * D.eval (x i.val^p) = 0 from ?_)).resolve_right hne'
    rw [vecPoly,eval_finsetSum,sum_mul]
    simpa [sum_apply,b,moment,mul_assoc] using he
  have hle : Submodule.span K (Set.range b) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h _ j.isLt
  simpa only [finrank_span_eq_card hi,Fintype.card_fin] using Submodule.finrank_mono hle

lemma window_ceiling [Module.Finite K V] [Module.Finite K W]
    (hp : 0 < p) (hw : ∀ P ∈ W, xdeg P < p)
    (hv : ∀ P ∈ W, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (hu : ∀ B ∈ U, (Y - C (X^p)) * B.map C ∈ rowModule V)
    (hsize : p * (rowRank V + 2) < finrank K W + 4*p) :
    finrank K W + finrank K (win x p U (2*p)) ≤ p * (rowRank V + 1) := by
  classical
  obtain ⟨d,hd⟩ := one_direction hp hw hm hu hsize
  let L := Submodule.span (RatFunc K) (Set.range d)
  let A := win x p U (2*p)
  have lift (v) (hv : v ∈ A) :
      ∃ P : K[X][Y], xdeg P < p ∧ proj V P ∈ L ∧ ∀ i, P.evalEval (x i) (x i ^ p) = v i := by
    unfold A win at hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,hj,D,hD,rfl⟩ := h
      refine ⟨layer p j D, layer_degree hp _ _,?_,fun i => layer_eval _ _ _ _⟩
      have he : j/p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr hj
      rw [layer_proj hu _ (fun i hi => by rw [show i=0 by omega,pow_zero,one_mul]; exact hD)]
      exact L.smul_mem _ (hd _ hD)
    | zero => exact ⟨0,by simp [xdeg,hp],by simp,by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨P,hP,hp',hpv⟩ := hv
      obtain ⟨Q,hQ,hq',hqw⟩ := hw
      exact ⟨P+Q,(xdeg_add_le _ _).trans_lt (max_lt hP hQ),
        by rw [map_add]; exact L.add_mem hp' hq',fun i => by rw [evalEval_add,hpv,hqw]; rfl⟩
    | smul c v _ hv =>
      obtain ⟨P,hP,hp',hpv⟩ := hv
      refine ⟨c • P,(xdeg_const_smul_le c _).trans_lt hP,?_,fun i => ?_⟩
      · rw [← IsScalarTower.algebraMap_smul K[X] c P,map_smul]
        exact L.smul_of_tower_mem _ hp'
      · simp [evalEval_smul,hpv]
  let e := Module.finBasis K A
  choose b hb hd' he using fun j => lift _ (e j).property
  have hi (c : Fin (finrank K A) → K) (hc : (∑ j, c j • b j) ∈ W) : ∀ j, c j = 0 := by
    apply Fintype.linearIndependent_iff.mp e.linearIndependent c
    apply Subtype.ext
    funext i
    have hh := hv _ hc i
    rw [evalEval_finsetSum] at hh
    simpa [Submodule.coe_sum,sum_apply,evalEval_smul,he] using hh
  simpa only [Fintype.card_fin] using adjoin_bound hp hw hm b hb hi d hd'

end PaleySquare.Edge

end

/-! Rigidity of two short coefficient bands from the growth of their
evaluation spaces. Four consecutive translates force the whole low band
in the only dimensionally possible case. -/

noncomputable section

namespace PaleySquare.Edge

open Polynomial Finset Module

variable {K ι : Type*} [Field K] [Fintype ι] {p a n : ℕ} {x : ι → K}
  {U : Submodule K K[X]}

def spread (D : Fin 4 → U) : K[X] :=
  ∑ i, X^i.val * (D i : K[X])

omit [Fintype ι] in
lemma spread_eval (x : ι → K) (p t : ℕ) (D : Fin 4 → U) :
    moment x p t (spread D) = ∑ i, moment x p (t+p*i.val) (D i) := by
  funext j
  simp [moment,spread,eval_finsetSum,Finset.mul_sum,pow_add,pow_mul,mul_assoc]

lemma four_shifts (hp : 0 < p) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ p)
    (hdeg : ∀ D ∈ U, D.natDegree + 4*p ≤ Fintype.card ι)
    (hwin : finrank K (win x p U (3*p)) < 4*p)
    (D : Fin 4 → U) (h : spread D = 0) : D = 0 := by
  classical
  by_contra hne
  let S := univ.filter fun i => (D i : K[X]) ≠ 0
  have hs : S.Nonempty := by
    by_contra hh
    apply hne
    funext i
    apply Subtype.ext
    exact not_not.mp fun hi => hh ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image S (fun i => i.val) hs
  have hk' := (mem_filter.mp hk).2
  apply hwin.not_ge
  apply window_floor hx hy hk' (by omega) (hdeg _ (D k).property)
  intro j hj
  by_cases hj' : j < 3*p
  · exact win_mem (D k).property hj'
  let t := j - p*k.val
  have he : t+p*k.val = j := Nat.sub_add_cancel
    ((Nat.mul_le_mul_left p (show k.val ≤ 3 by omega)).trans (by omega))
  have hs := spread_eval x p t D
  rw [h,← sum_erase_add _ _ (mem_univ k),he] at hs
  have hz : moment x p t 0 = 0 := by ext; simp [moment]
  rw [hz,eq_comm,add_eq_zero_iff_eq_neg'] at hs
  rw [hs]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ fun i hi => ?_
  by_cases hd : (D i : K[X]) = 0
  · rw [hd,show moment x p (t+p*i.val) 0 = 0 by ext; simp [moment]]
    exact Submodule.zero_mem _
  have hil := hmax i (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have hik : i.val + 1 ≤ k.val :=
    Nat.succ_le_of_lt (lt_of_le_of_ne hil fun heq => (mem_erase.mp hi).1 (Fin.ext heq))
  have := Nat.mul_le_mul_left p hik
  rw [Nat.mul_add,Nat.mul_one] at this
  exact win_mem (D i).property (by omega)

def compress (U : Submodule K K[X]) (p a k : ℕ) :
    ((Fin 4 → U) × K) →ₗ[K] ((Fin (a+2) ⊕ Fin (a+2)) → K) where
  toFun v := Sum.elim
    (fun i => (spread v.1 + v.2 • X^k).coeff i.val)
    (fun i => (spread v.1 + v.2 • X^k).coeff (p+i.val))
  map_add' v w := by
    have h : spread (v.1+w.1) = spread v.1 + spread w.1 := by
      simp [spread,mul_add,sum_add_distrib]
    funext i
    cases i <;> simp [h,add_smul,add_add_add_comm]
  map_smul' c v := by
    have h : spread (c • v.1) = c • spread v.1 := by
      simp [spread,Finset.smul_sum]
    funext i
    cases i <;> simp [h,mul_add]

lemma decompress (ha : 1 ≤ a)
    (hd : ∀ D ∈ U, D.natDegree < p+(a-1))
    (hg : ∀ D ∈ U, ∀ j, a-1 ≤ j → j < p → D.coeff j = 0)
    {k : ℕ} (hk : k < a+2) (v : (Fin 4 → U) × K) (h : compress U p a k v = 0) :
    spread v.1 + v.2 • X^k = 0 := by
  ext j
  rw [coeff_zero]
  by_cases hj : j < a+2
  · exact congrFun h (.inl ⟨j,hj⟩)
  by_cases hc : p ≤ j ∧ j < p+(a+2)
  · have hh := congrFun h (.inr ⟨j-p,by omega⟩)
    change (spread v.1 + v.2 • X^k).coeff (p+(j-p)) = 0 at hh
    rwa [Nat.add_sub_of_le hc.1] at hh
  rw [coeff_add,AddMonoidAlgebra.coeff_smul_apply,coeff_X_pow,ite_eq_right (by omega),smul_zero,add_zero]
  unfold spread
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_X_pow_mul',ite_eq_left (by omega)]
  by_cases hjp : j < p
  · exact hg _ (v.1 i).property _ (by omega) (by omega)
  exact coeff_eq_zero_of_natDegree_lt ((hd _ (v.1 i).property).trans_le (by omega))

lemma compress_kernel {E : Type*} [AddCommGroup E] [Module K E] [Module.Finite K E]
    (f : ((Fin 4 → E) × K) →ₗ[K] ((Fin (a+2) ⊕ Fin (a+2)) → K))
    (ha : 6 ≤ a) (hu : a ≤ finrank K E + 2) :
    ∃ v, f v = 0 ∧ v ≠ 0 := by
  have hc : finrank K ((Fin (a+2) ⊕ Fin (a+2)) → K) = a+2+(a+2) := by
    rw [finrank_pi,Fintype.card_sum,Fintype.card_fin]
  have he : finrank K (Fin 4 → E) = 4 * finrank K E := by
    rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  by_contra! h
  have hi := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero f).mpr h)
  rw [finrank_prod,finrank_self,hc,he] at hi
  omega

lemma in_range [Module.Finite K U] (ha : 6 ≤ a)
    (hu : a ≤ finrank K U + 2)
    (hd : ∀ D ∈ U, D.natDegree < p+(a-1))
    (hg : ∀ D ∈ U, ∀ j, a-1 ≤ j → j < p → D.coeff j = 0)
    (he : ∀ D : Fin 4 → U, spread D = 0 → D = 0)
    {k : ℕ} (hk : k < a+2) :
    ∃ (D : Fin 4 → U) (c : K), c ≠ 0 ∧ spread D = c • X^k := by
  classical
  obtain ⟨⟨D,c⟩,hzero,hne⟩ := compress_kernel (compress U p a k) ha hu
  have hv : spread D + c • X^k = 0 := decompress (by omega) hd hg hk (D,c) hzero
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at hv
    exact hne (by rw [he _ hv]; rfl)
  exact ⟨D,-c,neg_ne_zero.mpr hc,by rw [neg_smul]; exact add_eq_zero_iff_eq_neg.mp hv⟩

omit [Fintype ι] in
lemma monomial_relation (x : ι → K) (p j : ℕ) (D : Fin 4 → U) (c : K)
    (hv : spread D = c • X^(j/p)) :
    (∑ i, moment x p (j % p+p*i.val) (D i)) = c • moment x p j 1 := by
  rw [← spread_eval,hv]
  funext i
  simp only [moment,eval_smul,eval_X_pow,Pi.smul_apply,smul_eq_mul,eval_one,mul_one]
  rw [mul_left_comm,← pow_mul,← pow_add,Nat.mod_add_div]

theorem no_wide_carries [Module.Finite K U]
    (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hx : Function.Injective x) (hy : Function.Injective fun i => x i ^ p)
    (hN : p*(a-1)+a+1 = Fintype.card ι)
    (hu : a ≤ finrank K U + 2)
    (hd : ∀ D ∈ U, D.natDegree < p+(a-1))
    (hg : ∀ D ∈ U, ∀ j, a-1 ≤ j → j < p → D.coeff j = 0)
    (hw : finrank K (win x p U (2*p)) ≤ 2*p+a+3) : False := by
  classical
  have hp0 : 0 < p := by omega
  have hlo := Nat.mul_le_mul_left p (show 5 ≤ a-1 by omega)
  have hh : finrank K (win x p U (2*p)) < 2*(2*p) := by omega
  have h3 := grow hh (show 2*p ≤ 3*p by omega)
  have h4 := grow hh (show 2*p ≤ 4*p by omega)
  have he := four_shifts (U := U) hp0 hx hy
    (fun D hD => by have := hd _ hD; omega) (by omega)
  have hlt : finrank K (win x p U (4*p)) < Fintype.card ι := by omega
  apply hlt.not_ge
  apply window_floor (D := 1) hx hy one_ne_zero (by omega) (by simp)
  intro j hj
  let k := j/p
  have hk : k < a+2 := by
    apply (Nat.div_lt_iff_lt_mul hp0).mpr
    have h := Nat.mul_le_mul_left p (show a-1 ≤ a by omega)
    rw [Nat.add_mul,Nat.mul_comm a p]
    omega
  obtain ⟨D,c,hc,hv⟩ := in_range ha hu hd hg he hk
  have heval := monomial_relation x p j D c hv
  apply (Submodule.smul_mem_iff _ hc).mp
  rw [← heval]
  apply Submodule.sum_mem
  intro i _
  have hi := Nat.mul_le_mul_left p (show i.val ≤ 3 by omega)
  have := Nat.mod_lt j hp0
  exact win_mem (D i).property (by omega)

end PaleySquare.Edge

end

/-! The square boundary in Problem 4. The strict-gap proof supplied the sample,
carry, and reduction arguments. Here the missing evaluation lowers the sample
index by one and changes the carry loss from three to four. We use the same
row spaces, bands, maps, layers and projection lemmas as that proof. -/

noncomputable section

namespace PaleySquare.Edge

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι : Type*} [Field K] {p a : ℕ}
  {x : ι → K} {W V : Submodule K K[X][Y]}

def samples (p a : ℕ) (W : Submodule K K[X][Y]) :
    W →ₗ[K] (((Fin a × Fin p) ⊕ Fin (p-(a+1))) → K) where
  toFun P := Sum.elim
    (fun i => (((P : K[X][Y]).coeff (p+i.1.val))).coeff i.2.val)
    (fun i => ((P : K[X][Y]).coeff (a-1)).coeff (a+1+i.val))
  map_add' P Q := by funext i; cases i <;> simp
  map_smul' c P := by funext i; cases i <;> simp

lemma capacity [Fintype ι] (ha : 0 < a)
    (hN : p*(a-1)+a+1 = Fintype.card ι)
    (hx : Function.Injective x)
    (hw : ∀ P ∈ W, xdeg P < p)
    (hb : ∀ P ∈ W, Band p a P)
    (hv : ∀ P ∈ W, ∀ i, P.evalEval (x i) (x i ^ p) = 0) :
    finrank K W ≤ a*p + (p-(a+1)) := by
  have hinj : Function.Injective (samples p a W) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro R hr
    obtain ⟨P,hP⟩ := R
    apply Subtype.ext
    change P = 0
    have hh := hw _ hP
    have ht := hb _ hP
    have hi (j : ℕ) : (P.coeff j).natDegree < p :=
      (xdeg_le_iff.mp (le_refl (xdeg P)) j).trans_lt hh
    have hzero (j : ℕ) (hj : a ≤ j) : P.coeff j = 0 := by
      by_cases h : j < p
      · exact ht.gap j hj h
      by_cases h' : j < p+a
      · ext k
        rw [coeff_zero]
        by_cases hk : k < p
        · have he := congrFun hr (.inl (⟨j-p,by omega⟩,⟨k,hk⟩))
          change (P.coeff (p+(j-p))).coeff k = 0 at he
          rwa [Nat.add_sub_of_le (by omega : p ≤ j)] at he
        exact coeff_eq_zero_of_natDegree_lt ((hi j).trans_le (by omega))
      exact coeff_eq_zero_of_natDegree_lt (ht.degree.trans_le (by omega))
    have hlow : (P.coeff (a-1)).natDegree ≤ a := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_cases hk' : k < p
      · have he := congrFun hr (.inr ⟨k-(a+1),by omega⟩)
        change (P.coeff (a-1)).coeff (a+1+(k-(a+1))) = 0 at he
        rwa [Nat.add_sub_of_le (by omega : a+1 ≤ k)] at he
      exact coeff_eq_zero_of_natDegree_lt ((hi _).trans_le (by omega))
    apply subst_injective hh
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
      (fun i => (subst_eval _ _ _).trans (hv _ hP i))
      ((subst_degree (n := p*(a-1)+a) p ?_).trans_lt (by omega))
    intro j hj
    have hj' : j < a := lt_of_not_ge (fun h =>
      Polynomial.mem_support_iff.mp hj (hzero j h))
    by_cases h : j = a-1
    · subst j
      omega
    have hmul := Nat.mul_le_mul_left p (show j+1 ≤ a-1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    have := hi j
    omega
  have hl := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at hl

theorem carry_space [Fintype ι] [Module.Finite K W] (hp : 0 < p) (ha : 0 < a)
    (hN : p*(a-1)+a+1 = Fintype.card ι) (hx : Function.Injective x)
    (hw : ∀ P ∈ W, xdeg P < p)
    (hb : ∀ P ∈ W, Band p a P)
    (hv : ∀ P ∈ W, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hm : ∀ P ∈ W, P ∈ rowModule V)
    (hnear : a*p + (p-(a+1)) ≤ finrank K W + 2) :
    ∃ U : Submodule K K[X], Module.Finite K U ∧
      finrank K (W.map (top p)) ≤ finrank K U + 4 ∧
      (∀ D ∈ U, D.natDegree < p+(a-1)) ∧
      (∀ D ∈ U, ∀ j, a-1 ≤ j → j < p → D.coeff j = 0) ∧
      (∀ D ∈ U, (Y - C (X^p)) * D.map C ∈ rowModule V) := by
  let W₀ := W ⊓ LinearMap.ker (edges p a)
  let W₁ := W₀ ⊓ W.comap (roll p)
  have hdim : finrank K W ≤ finrank K W₀ + 2 := by
    have h := (W.map (edges p a)).finrank_le
    rw [Module.finrank_prod, Module.finrank_self] at h
    have := dim_cut W (edges p a)
    unfold W₀
    omega
  have he : finrank K (W₀.map (roll p) ⊔ W : Submodule K K[X][Y]) ≤ finrank K W + 2 := by
    refine (capacity (p := p) (a := a) ha hN hx ?_ ?_ ?_).trans hnear
    · intro P hP
      obtain ⟨_,⟨Q,hQ,rfl⟩,R,hR,rfl⟩ := Submodule.mem_sup.mp hP
      exact (xdeg_add_le _ _).trans_lt (max_lt (roll_xdeg hp (hw _ hQ.1)) (hw _ hR))
    · intro P hP
      obtain ⟨_,⟨Q,hQ,rfl⟩,R,hR,rfl⟩ := Submodule.mem_sup.mp hP
      exact ((hb _ hQ.1).roll ha hQ.2).add (hb _ hR)
    · intro P hP i
      obtain ⟨_,⟨Q,hQ,rfl⟩,R,hR,rfl⟩ := Submodule.mem_sup.mp hP
      rw [evalEval_add, roll_eval, hv _ hQ.1 i, hv _ hR i, mul_zero, add_zero]
  have hle : W₁ ≤ W := le_trans inf_le_left inf_le_left
  refine ⟨W₁.map (top p), inferInstance, ?_, ?_, ?_, ?_⟩
  · have hc := dim_comap_drop W₀ (roll p) W
    have := dim_map_drop hle (top p)
    change finrank K W₀ + _ = finrank K W₁ + _ at hc
    omega
  · rintro _ ⟨P,hP,rfl⟩
    have hh := (hb _ (hle hP)).degree
    have he : (top p P).coeff (p+a-1) = 0 :=
      congrArg Prod.snd (LinearMap.mem_ker.mp hP.1.2)
    suffices (top p P).natDegree ≤ p+(a-1)-1 by omega
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases h : i = p+a-1
    · rwa [h]
    rw [top_coeff,coeff_eq_zero_of_natDegree_lt (hh.trans_le (by omega)),coeff_zero]
  · rintro _ ⟨P,hP,rfl⟩ j hj hj'
    by_cases he : j=a-1
    · rw [he]
      exact congrArg Prod.fst (LinearMap.mem_ker.mp hP.1.2)
    rw [top_coeff,(hb _ (hle hP)).gap _ (by omega) hj',coeff_zero]
  · rintro _ ⟨P,hP,rfl⟩
    have h := hm (roll p P) hP.2
    rw [roll_apply, liftTop_apply] at h
    exact ((rowModule V).add_mem_iff_right
      ((rowModule V).smul_mem (X : K[X]) (hm _ (hle hP)))).mp h

lemma rank_count (ha : 6 ≤ a) (hp : 2*a=p+1) {r w : ℕ}
    (hlo : a*a + p*r ≤ (a+1)*r+w)
    (hhi : w ≤ a*p + (p-(a+1))) (hr : a+2 ≤ r) :
    r=a+2 ∧ a*p + (p-(a+1)) ≤ w+2 ∧ p*(r+2) < w+4*p := by
  have h : r ≤ a+2 := by
    by_contra! h
    have hr' : a+3 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_left (a-2) hr',show a-2+2=a by omega,
      show p-(a+1)+(a+1)=p by omega]
  have hr' : r=a+2 := by omega
  subst r
  have := show p-(a+1)+(a+1)=p by omega
  refine ⟨rfl,?_,?_⟩ <;> nlinarith

lemma size_estimate (ha : 6 ≤ a) (hp : 2*a=p+1) :
    p+a-1 + 3*p ≤ p*(a-1)+a+1 := by
  have hm := Nat.mul_le_mul_left p (show 5 ≤ a-1 by omega)
  omega

variable [Fintype ι]

lemma band_no_constant (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+1 = Fintype.card ι)
    (hy : Function.Injective fun i => x i ^ p)
    (hb : ∀ P ∈ rowModule V, Band p a P)
    (hv : ∀ P ∈ rowModule V, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (P : K[X][Y]) (hP : P ∈ rowModule V) (hz : xdeg P = 0) : P = 0 := by
  obtain ⟨D,rfl⟩ := xdeg_zero_iff.mp hz
  have hd := (hb _ hP).degree
  rw [natDegree_map_eq_of_injective C_injective] at hd
  have hs := size_estimate ha hp
  have hD : D = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hy ?_ (by omega)
    intro i
    have h := hv _ hP i
    rwa [evalEval_map_C] at h
  simp [hD]

theorem square_rank [Module.Finite K V] (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+1 = Fintype.card ι) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ p)
    (hD : a*a ≤ finrank K V) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ rowModule V, Band p a P)
    (hv : ∀ P ∈ rowModule V, ∀ i, P.evalEval (x i) (x i ^ p) = 0) :
    a ≤ rowRank V ∧ rowRank V ≤ a+1 := by
  have ha0 : 0 < a := by omega
  have hp0 : 0 < p := by omega
  have hlo := degree_bound V hdeg (band_no_constant ha hp hN hy hb hv)
  refine ⟨Nat.le_of_mul_le_mul_left (hD.trans hlo) ha0,?_⟩
  by_contra! hr
  obtain ⟨b,_,hli,hs,hbdeg,hh⟩ := reduced_rows V hdeg
  have hlt (i) : xdeg (b i) < p := (hbdeg i).trans_lt (by omega)
  let W := boundedRows (rowModule V) (p-1)
  have hw : Module.Finite K W := by
    rw [show W = _ from boundedRows_eq_span hli hs (p-1)]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  have hx' (P) (hP : P ∈ W) : xdeg P < p := hP.2.trans_lt (by omega)
  have hm (P) (hP : P ∈ W) : P ∈ rowModule V := hP.1
  have hb' (P) (hP : P ∈ W) := hb _ (hm _ hP)
  have hv' (P) (hP : P ∈ W) := hv _ (hm _ hP)
  have htot : a*a+p*rowRank V ≤ (a+1)*rowRank V+finrank K W := by
    rw [← window_total hp0 hli hs hlt]
    unfold W
    omega
  have hhi := capacity ha0 hN hx hx' hb' hv'
  obtain ⟨he,hnear,hsize⟩ := rank_count ha hp htot hhi hr
  have htop : rowRank V ≤ finrank K (W.map (top p)) := top_rank hp0 hli hs hlt
  obtain ⟨U,hU,hd,hdeg',hgap,hu⟩ := carry_space hp0 ha0 hN hx hx' hb' hv' hm hnear
  have heval := window_ceiling hp0 hx' hv' hm hu hsize
  apply no_wide_carries (U := U) ha hp hx hy hN (by omega) hdeg' hgap
  rw [he] at heval
  have hcut : p-(a+1)+(a+1)=p := by omega
  nlinarith

end PaleySquare.Edge

end

/-! The square boundary continued. A linear row still exists. At this size,
one top coefficient may have to be killed to bound the degree
of the dominant factor. Only the quartic obstruction can survive. -/

noncomputable section
namespace PaleySquare.Edge

open Polynomial Polynomial.Bivariate Finset PaleyRows PaleyMixed Module

section
variable {K ι : Type*} [Field K] [Fintype ι] {x : ι → K}
    {a p : ℕ} {F : K[X][Y]} {V : Submodule K K[X][Y]}

theorem not_small_common (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+1 = Fintype.card ι) (hx : Function.Injective x)
    (hD : a*a+2 ≤ finrank K V+F.natDegree) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ V, Band p a P)
    (hv : ∀ P ∈ V, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hirr : Irreducible F) (hF : xdeg F = 1) (hu : 1 < F.natDegree)
    (hle : F.natDegree ≤ a) (hd : ∀ P ∈ V, F ∣ P) :
    False := by
  have ha0 : 0 < a := by omega
  have hinj : Function.Injective (clearData V p a F) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨P,hP⟩ hz
    have hA := clearData_determines ha0 hp hirr hF (hdeg _ hP) (hb _ hP) (hd _ hP) hP hz
    have he := (hb _ hP).split (by omega)
    rw [hA,mul_zero,zero_add] at he
    apply Subtype.ext
    change P = 0
    have ht : P.natDegree < a := (congrArg Polynomial.natDegree he).trans_lt (piece_degree _ ha0 _)
    have hmul := Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt ht)
    have := hdeg P hP
    exact vanish_small hx (by omega : xdeg P < p) (by omega) (hv _ hP)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin] at h
  have hmul := congrArg (fun n => n*(a+1)) (Nat.sub_add_cancel hle)
  rw [Nat.add_mul,Nat.mul_add F.natDegree,Nat.mul_add a,Nat.mul_one,Nat.mul_one,
    Nat.mul_comm F.natDegree] at hmul
  have := Nat.le_mul_of_pos_right a (show 0 < F.natDegree by omega)
  omega

theorem large_factor [Module.Finite K V] (ha : 6 ≤ a) (hp : 2*a=p+1)
    (hN : p*(a-1)+a+1 = Fintype.card ι) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ p)
    (hD : a*a ≤ finrank K V) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ V, Band p a P)
    (hv : ∀ P ∈ V, ∀ i, P.evalEval (x i) (x i ^ p) = 0)
    (hirr : Irreducible F) (hF : xdeg F = 1)
    (hM : Fintype.card ι + F.natDegree ≤
      (rowZeros univ x (fun i => x i ^ p) F).card + (p+a-1)) :
    a < F.natDegree := by
  classical
  let S := rowZeros univ x (fun i => x i ^ p) F
  change Fintype.card ι + F.natDegree ≤ S.card + (p+a-1) at hM
  have hN' : Fintype.card ι + 2*a = 2*a*a+2 := by
    have he : p*(a-1) + p = p*a := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    have ht := congrArg (· * a) hp
    rw [Nat.add_mul,Nat.one_mul] at ht
    omega
  have hM' : Fintype.card ι + F.natDegree + 1 ≤ S.card + p + a := by omega
  have hu : 1 < F.natDegree := by
    by_contra! h
    apply hirr.ne_zero
    refine vanish_small (hx.comp (f := fun i : S => i.val) Subtype.val_injective)
      (show xdeg F < p by omega) ?_ (fun i => (mem_rowZeros.mp i.property).2)
    rw [Fintype.card_coe,hF]
    have hm := Nat.mul_le_mul_left p h
    have hm' := Nat.mul_le_mul_right a ha
    rw [Nat.mul_one] at hm
    rw [Nat.mul_assoc] at hN'
    omega
  by_contra! hle
  have he : Fintype.card ι = 2*(p+a-1) + (a-1)*(2*a-6) := by
    have h₁ := congrArg (fun r => (a-1)*r) (show 2*a-6+5 = p by omega)
    rw [Nat.mul_add, Nat.mul_comm (a-1) p] at h₁
    omega
  have he' (P) (hP : P ∈ V) :
      (rho F a P).natDegree ≤ S.card ∧
      (F.natDegree = 2 → (rho F a P).natDegree < S.card) := by
    have := (hb _ hP).degree
    have hm := rho_degree F a P
    have hle' := Nat.mul_le_mul_left (a-1) (show F.natDegree ≤ 2*a-6 by omega)
    have heq : (a-1)*F.natDegree + F.natDegree = a*F.natDegree := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    refine ⟨by omega,?_⟩
    intro h2
    have := Nat.mul_le_mul_left (a-1) (show 3 ≤ 2*a-6 by omega)
    rw [h2] at heq hM hm
    omega
  let f := (lcoeff K S.card).comp (rho F a)
  let V' := V ⊓ LinearMap.ker f
  have hd' : a*a + 2 ≤ finrank K V' + F.natDegree := by
    have hc := dim_cut V f
    change finrank K (V.map f) + finrank K V' = _ at hc
    have hm := (V.map f).finrank_le
    rw [finrank_self] at hm
    by_cases h2 : F.natDegree = 2
    · have hzero : V.map f = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨P,hP,rfl⟩
        change (rho F a P).coeff S.card = 0
        exact coeff_eq_zero_of_natDegree_lt ((he' P hP).2 h2)
      rw [hzero,finrank_bot] at hc
      omega
    omega
  refine not_small_common (V := V') ha hp hN hx hd' (fun _ hP => hdeg _ hP.1)
    (fun _ hP => hb _ hP.1) (fun _ hP => hv _ hP.1) hirr hF hu hle ?_
  intro P hP
  apply (rho_eq_zero_iff hirr hF (hdeg _ hP.1)).mp
  have hc : (rho F a P).coeff S.card = 0 := LinearMap.mem_ker.mp hP.2
  have hs : 0 < S.card := by omega
  have hd : (rho F a P).natDegree ≤ S.card-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases heq : k = S.card
    · rwa [heq]
    exact coeff_eq_zero_of_natDegree_lt ((he' _ hP.1).1.trans_lt (by omega))
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (hy.comp (f := fun i : S => i.val) Subtype.val_injective) ?_
    (by rw [Fintype.card_coe]; omega)
  intro i
  exact rho_at hF (hdeg _ hP.1) (mem_rowZeros.mp i.property).2 (hv _ hP.1 i.val)

end

section
variable {K : Type*} [Field K] {p : ℕ} {F : K[X][Y]}

theorem few_divisibles {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ℕ}
    [Fact p.Prime] [CharP K p] {x : ι → K} {b : κ → K[X][Y]}
    (ha : 6 ≤ a) (hp : 2*a=p+1) (hN : p*(a-1)+a+1=Fintype.card ι)
    (hx : Function.Injective x)
    (hno : ∀ T : Finset ι, Fintype.card ι ≤ T.card + (p+a-1) →
      ¬ PaleyMixed.HasMobius (fun i : T ↦ x i.val) (p^2))
    (hirr : Irreducible F) (hF : xdeg F = 1) (hu : a < F.natDegree)
    (hM : Fintype.card ι + F.natDegree ≤
      (rowZeros univ x (fun i ↦ x i ^ p) F).card + (p+a-1))
    (hli : LinearIndependent K[X] b) (hb : ∀ i, Band p a (b i)) (hd : ∀ i, F ∣ b i) :
    Fintype.card κ < a := by
  by_contra! hcard
  obtain ⟨hdeg,hder⟩ := full_band_inseparable (by omega : 0 < a) (by omega : a < p)
    (by omega) hu hirr hcard hli hb hd
  obtain ⟨G,hG,hg,hg',he⟩ := contracted_line (by omega) hirr hF (by omega) hdeg hder
  let T := rowZeros univ x (fun i ↦ x i ^ p) F
  change Fintype.card ι + F.natDegree ≤ T.card + (p+a-1) at hM
  have hlo : p ≤ p*(a-1) := Nat.le_mul_of_pos_right _ (by omega)
  have hy : Function.Injective fun i ↦ x i^(p^2) :=
    (iterateFrobenius K p 2).injective.comp hx
  apply hno T (by omega)
  apply PaleyMixed.line_mobius hG hg hg' hy (by omega)
  intro i hi
  rw [← he]
  exact (mem_rowZeros.mp hi).2

end

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {a p N u : ℕ}

lemma gap_value (ha : 6 ≤ a) (hp : 2*a = p+1) (hN : p*(a-1)+a+1=N) :
    N = 2*(p+a-1) + ((a-1)*(2*a-6)) := by
  have h₁ := congrArg (fun r => (a-1)*r) (show 2*a-6+5 = p by omega)
  rw [Nat.mul_add, Nat.mul_comm (a-1) p] at h₁
  omega

theorem degree_pattern (ha : 6 ≤ a) (hp : 2*a = p+1) (hN : p*(a-1)+a+1=N)
    (hlo : a ≤ Fintype.card κ) (hhi : Fintype.card κ ≤ a+1)
    (s : Finset κ) (hs : s.card < a)
    (hu : u+s.card ≤ p+a)
    (e : κ → ℕ) (hpos : ∀ i, 1 ≤ e i)
    (hheight : a*a + (∑ i, e i) ≤ (a+1)*Fintype.card κ)
    (hmiss : ∀ i ∉ s, N+u ≤ 2*(p+a-1) + u*e i) :
    p=11 ∧ a=6 ∧ N=62 ∧ s.card=5 ∧ (univ \ s).card=2 ∧
      (∀ i ∈ s, e i = 1) ∧ ∀ i ∉ s, e i = 4 := by
  let t := univ \ s
  have ht : t.card + s.card = Fintype.card κ := by
    unfold t
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_add_cancel (card_le_univ s)]
  let c := fun i => e i - 1
  have hc (i) : c i + 1 = e i := Nat.sub_add_cancel (hpos i)
  have hsum : (∑ i, c i) + Fintype.card κ = ∑ i, e i := by
    simp_rw [← hc]
    simp [sum_add_distrib]
  have htotal : a*a + (∑ i, c i) ≤ a*Fintype.card κ := by
    rw [Nat.add_mul,Nat.one_mul] at hheight
    omega
  let w := (a-1)*(2*a-6)
  have hgap : N = 2*(p+a-1)+w := gap_value ha hp hN
  have hcost (i) (hi : i ∈ t) : w ≤ u*c i := by
    have h := hmiss i (mem_sdiff.mp hi).2
    rw [← hc i,Nat.mul_add,Nat.mul_one] at h
    omega
  have hcombined : t.card*w ≤ u*(∑ i, c i) := by
    calc
      _ = ∑ _i ∈ t, w := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ t, u*c i := sum_le_sum hcost
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left u (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))

  have hr : Fintype.card κ = a+1 := by
    by_contra h
    rw [show Fintype.card κ = a by omega] at htotal
    rw [show ∑ i, c i = 0 by omega,mul_zero] at hcombined
    have hw : 0 < w := Nat.mul_pos (by omega) (by omega)
    exact (Nat.mul_pos (show 0 < t.card by omega) hw).not_ge hcombined
  rw [hr,Nat.mul_add,Nat.mul_one] at htotal
  have hbudget : ∑ i, c i ≤ a := by omega
  have hw : w + 8*a = 2*a*a+6 := by
    unfold w
    nlinarith [show a-1+1=a by omega,show 2*a-6+6=2*a by omega]
  have ht2 : t.card = 2 := by
    by_contra h
    have hu' : u ≤ 2*(a-1) + t.card := by omega
    have h' := hcombined.trans (Nat.mul_le_mul hu' hbudget)
    have hsmall : a ≤ w := by nlinarith
    have hmul := Nat.mul_le_mul (show 3 ≤ t.card by omega) (Nat.le_refl (w-a))
    nlinarith only [h',hmul,hw,ha,show a-1+1=a by omega, show w-a+a=w by omega,
      Nat.mul_self_le_mul_self ha, Nat.mul_le_mul_right a ha,
      Nat.zero_le ((a-6)*(a-6)),show a-6+6=a by omega]
  have hlarge (i) (hi : i ∈ t) : a-3 ≤ c i := by
    by_contra! h
    have h' := (hcost i hi).trans (Nat.mul_le_mul (show u ≤ 2*a by omega)
      (show c i ≤ a-4 by omega))
    nlinarith [show a-4+4=a by omega]
  let g (i : κ) := if i ∈ t then a-3 else 0
  have hle (i : κ) (_ : i ∈ univ) : g i ≤ c i := by
    unfold g
    split
    · exact hlarge i (by assumption)
    · exact Nat.zero_le _
  have hg : ∑ i, g i = 2*(a-3) := by
    simp [g,ht2]
  have h₀ := sum_le_sum hle
  have ha6 : a=6 := by omega
  have heq := (sum_eq_sum_iff_of_le hle).mp (by omega : ∑ i, g i = ∑ i, c i)
  rw [ha6,show p=11 by omega] at hN
  refine ⟨by omega,ha6,by omega,by omega,ht2,?_,?_⟩
  · intro i hi
    have h := heq i (mem_univ i)
    simp [g,t,hi] at h
    have := hc i
    omega
  · intro i hi
    have h := heq i (mem_univ i)
    simp [g,t,hi] at h
    have := hc i
    omega

end

end PaleySquare.Edge

end

/-! The residual quartic case at 62 marks. The five linear rows force
all marks onto one graph as in the strict-gap proof. Here we impose
five scalar conditions on three quartic rows in a two-space. -/

noncomputable section
namespace PaleySquare.Edge

open Polynomial Polynomial.Bivariate Finset PaleyRows Module

variable {K ι κ : Type*} [Field K] {F P R S : K[X][Y]} {b : κ → K[X][Y]} {x y : ι → K}

lemma full_graph [Fintype ι] [Fintype κ] (hN : Fintype.card ι = 62)
    (hκ : Fintype.card κ = 5)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hirr : Irreducible F) (hF : xdeg F = 1) (hlo : 0 < F.natDegree)
    (hli : LinearIndependent K[X] b) (hb : ∀ i, Band 11 6 (b i))
    (hdiv : ∀ i, F ∣ b i) (he : ∀ i, xdeg (b i) = 1)
    (hv : ∀ i j, (b i).evalEval (x j) (y j) = 0)
    {P : K[X][Y]} (hP : Band 11 6 P) (hP' : xdeg P = 4)
    (hnd : ¬ F ∣ P) (hpv : ∀ i, P.evalEval (x i) (y i) = 0) :
    F.natDegree = 12 ∧ ∀ i, F.evalEval (x i) (y i) = 0 := by
  classical
  let S := rowZeros univ x y F
  have h := missed_marks hy (by omega : 0 < Fintype.card κ) hli hF hirr.ne_zero
    (fun i => (hb i).degree) hdiv he hv
  change F.natDegree + (Fintype.card ι - S.card) + Fintype.card κ ≤ 11+6 at h
  have hupper : S.card ≤ 16+4*F.natDegree := by
    by_contra! h'
    apply hnd
    refine PaleyCurve.divides_of_many (s := S) (x := x) (y := y) hirr hlo.ne'
      hx.injOn (fun _ hi => (mem_rowZeros.mp hi).2) (fun i _ => hpv i) ?_
    change F.natDegree * xdeg P + P.natDegree * xdeg F < _
    rw [hP',hF,Nat.mul_one,Nat.mul_comm]
    have := hP.degree
    omega
  have heq : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  exact ⟨by omega,fun i => (mem_rowZeros.mp (show i ∈ S by rw [heq]; simp)).2⟩

theorem five_to_two [Fintype ι] (hN : Fintype.card ι = 62)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hirr : Irreducible F) (hF : xdeg F = 1) (hlo : 0 < F.natDegree)
    (hli : LinearIndependent K[X] b) (hb : ∀ i, Band 11 6 (b i))
    (hv : ∀ i j, (b i).evalEval (x j) (y j) = 0)
    (s t : Finset κ) (hdis : Disjoint s t)
    (hs : s.card = 5) (ht : t.card = 2)
    (hds : ∀ i ∈ s, F ∣ b i) (hes : ∀ i ∈ s, xdeg (b i) = 1)
    (hdt : ∀ i ∈ t, ¬F ∣ b i) (het : ∀ i ∈ t, xdeg (b i) = 4) :
    F.natDegree = 12 ∧ Band 11 2 F ∧ (∀ i, F.evalEval (x i) (y i) = 0) ∧
    ∃ L : Submodule K K[X][Y], Module.Finite K L ∧ finrank K L = 2 ∧
    (∀ P ∈ L, Band 11 6 P) ∧ (∀ P ∈ L, xdeg P ≤ 4) ∧
    (∀ P ∈ L, ∀ i, P.evalEval (x i) (y i) = 0) ∧ (∀ P ∈ L, F ∣ P → P = 0) := by
  let bs := fun i : s => b i.val
  let bt := fun i : t => b i.val
  have hli' : LinearIndependent K[X] bs := hli.comp _ Subtype.val_injective
  have hbs : ∀ i, Band 11 6 (bs i) := fun i => hb i.val
  have hds' : ∀ i, F ∣ bs i := fun i => hds _ i.property
  have hes' : ∀ i, xdeg (bs i) = 1 := fun i => hes _ i.property
  have hvs : ∀ i j, (bs i).evalEval (x j) (y j) = 0 := fun i => hv i.val
  have hs' : Fintype.card s = 5 := by rwa [Fintype.card_coe]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨hu,hmarks⟩ := full_graph hN hs' hx hy hirr hF hlo hli' hbs hds' hes' hvs
    (hb j) (het j hj) (hdt j hj) (hv j)
  have hm := five_multiples hs' hli' hF hirr.ne_zero hu hbs hds' hes'
  let L := Submodule.span K (Set.range bt)
  have hl : finrank K L = 2 := by
    have hli'' : LinearIndependent K[X] bt := hli.comp _ Subtype.val_injective
    rw [show L = _ from rfl,finrank_span_eq_card (independent_K hli''),Fintype.card_coe,ht]
  have hbound (P) (hP : P ∈ L) := band_span (b := bt) (by decide : 0 < 11)
    (fun i => hb i.val) (fun i => (het _ i.property).le) (fun i => hv i.val) hP
  refine ⟨hu,five_sparse hbs hes' hvs hu hm,hmarks,L,
    Module.Finite.span_of_finite _ (Set.finite_range _),hl,
    fun P hP => (hbound _ hP).1,fun P hP => (hbound _ hP).2.1,
    fun P hP => (hbound _ hP).2.2,?_⟩
  intro P hP hdiv
  exact Submodule.disjoint_def.mp (span_disjoint hli hdis) P
    (five_span hu hm (hbound _ hP).1 hdiv)
    (Submodule.span_le_restrictScalars K K[X] (Set.range bt) hP)

lemma triple_reduction (hu : F.natDegree = 12) (hf : Band 11 2 F)
    (hp : Band 11 6 P) (hr : Band 11 6 R) (hs : Band 11 6 S)
    (hd : F ∣ Y*(Y*P+R) + S) : (crossBlock F P).natDegree ≤ 5 := by
  let A := Y*crossBlock F P + crossBlock F R
  have hd' : F ∣ Y*A + crossBlock F S := by
    have he : Y*A + crossBlock F S =
        piece 11 2 F*(Y*(Y*P+R)+S) - (Y*(Y*piece 11 6 P+piece 11 6 R)+piece 11 6 S)*F := by
      unfold A crossBlock
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
  have hpc := cross_degree hf hp
  have hrc := cross_degree hf hr
  have hsc := cross_degree hf hs
  have ha : A.natDegree ≤ 7 := (natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by rw [natDegree_X]; omega)) (by omega))
  have hz : Y*A + crossBlock F S = 0 := by
    by_contra hne
    have h1 := (natDegree_le_of_dvd hd' hne).trans (natDegree_add_le _ _)
    have h2 : (Y*A).natDegree ≤ 8 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    omega
  have hA : A.natDegree ≤ 5 := by
    by_cases haz : A = 0
    · simp [haz]
    have h := congrArg natDegree (eq_neg_of_add_eq_zero_left hz)
    rw [natDegree_X_mul haz,natDegree_neg] at h
    omega
  by_cases hpz : crossBlock F P = 0
  · simp [hpz]
  have he : Y*crossBlock F P = A - crossBlock F R := (add_sub_cancel_right _ _).symm
  have h := (congrArg natDegree he).trans_le (natDegree_sub_le _ _)
  rw [natDegree_X_mul hpz] at h
  omega

lemma step_degree (hr : xdeg R ≤ 4) (hp : xdeg P ≤ 4) :
    xdeg (Y*P+R) ≤ 4 := by
  rw [xdeg,map_add,map_mul,swap_Y]
  have h := natDegree_mul_le (p := C X) (q := swap P)
  rw [natDegree_C,zero_add] at h
  exact (natDegree_add_le _ _).trans (max_le (h.trans hp) hr)

lemma step_height {n : ℕ} (hr : R.natDegree ≤ n) (hp : P.natDegree ≤ n) :
    (Y*P+R).natDegree ≤ n+1 := (natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by rw [natDegree_X]; omega)) (by omega))

def quarticMap (F : K[X][Y]) (L : Submodule K K[X][Y]) : (L × L × L) →ₗ[K] (Fin 5 → K) where
  toFun w j := (rho F 4 (Y * (Y * (w.1 : K[X][Y]) + (w.2.1 : K[X][Y])) + (w.2.2 : K[X][Y]))).coeff (62+j.val)
  map_add' w v := by
    funext j
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add,map_add,coeff_add,
      Pi.add_apply]
    abel
  map_smul' c w := by
    funext j
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,mul_smul_comm,
      ← smul_add,map_smul,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]

lemma quartic_divides [Fintype ι] (hN : Fintype.card ι = 62)
    (hy : Function.Injective (fun i => x i ^ 11))
    (hirr : Irreducible F) (hF : xdeg F = 1) (hu : F.natDegree = 12)
    (hmarks : ∀ i, F.evalEval (x i) (x i ^ 11) = 0)
    (hp : Band 11 6 P) (hr : Band 11 6 R) (hp' : xdeg P ≤ 4) (hr' : xdeg R ≤ 4)
    (hs : Band 11 6 S) (hs' : xdeg S ≤ 4)
    (ht : ∀ i, S.evalEval (x i) (x i ^ 11) = 0)
    (hv : ∀ i, P.evalEval (x i) (x i ^ 11) = 0)
    (hw : ∀ i, R.evalEval (x i) (x i ^ 11) = 0)
    (hc : ∀ j : Fin 5, (rho F 4 (Y*(Y*P+R)+S)).coeff (62+j.val) = 0) : F ∣ Y*(Y*P+R)+S := by
  have hh := step_degree hs' (step_degree hr' hp')
  have he : (Y*(Y*P+R)+S).natDegree ≤ 18 := by
    have h1 := hp.degree
    have h2 := hr.degree
    have h3 := hs.degree
    exact step_height (n := 17) (by omega) (step_height (by omega) (by omega))
  have hb := rho_degree F 4 (Y*(Y*P+R)+S)
  have hlow : (rho F 4 (Y*(Y*P+R)+S)).natDegree ≤ 61 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases h : i ≤ 66
    · have ht := hc ⟨i-62,by omega⟩
      simpa only [Nat.add_sub_of_le (show 62 ≤ i by omega)] using ht
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply (rho_eq_zero_iff hirr hF hh).mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hy ?_ (by omega)
  intro i
  apply rho_at hF hh (hmarks i)
  simp only [evalEval_add,evalEval_mul,hv,hw,ht,mul_zero,add_zero]

theorem quartic_contradiction [Fintype ι] {L : Submodule K K[X][Y]} [Module.Finite K L]
    (hN : Fintype.card ι = 62) (hx : Function.Injective x)
    (hy : Function.Injective fun i => x i ^ 11) (hirr : Irreducible F)
    (hF : xdeg F = 1) (hu : F.natDegree = 12) (hf : Band 11 2 F)
    (hmarks : ∀ i, F.evalEval (x i) (x i ^ 11) = 0) (hl : finrank K L = 2)
    (hb : ∀ P ∈ L, Band 11 6 P) (hd : ∀ P ∈ L, xdeg P ≤ 4)
    (hv : ∀ P ∈ L, ∀ i, P.evalEval (x i) (x i ^ 11) = 0)
    (hn : ∀ P ∈ L, F ∣ P → P=0) : False := by
  have hI : Function.Injective (quarticMap F L) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨⟨P,hP⟩,⟨R,hR⟩,⟨S,hS⟩⟩ hc
    have hdiv := quartic_divides hN hy hirr hF hu hmarks (hb P hP) (hb R hR)
      (hd P hP) (hd R hR) (hb S hS) (hd S hS) (hv S hS) (hv P hP) (hv R hR) (fun j => congrFun hc j)
    have hdeg := triple_reduction hu hf (hb P hP) (hb R hR) (hb S hS) hdiv
    have hxd := cross_xdeg hF (hd P hP)
    have hz : crossBlock F P = 0 := vanish_small (p:=11) hx (by omega) (by omega)
      (fun i => cross_vanish _ (hmarks i) (hv P hP i))
    have hpz : P = 0 := hn P hP (cross_dvd hirr hu hf hz)
    rw [hpz,mul_zero,zero_add] at hdiv
    have hdeg' := cross_reduction hu hf (hb R hR) (hb S hS) hdiv
    have hxd' := cross_xdeg hF (hd R hR)
    have hz' : crossBlock F R = 0 := vanish_small (p:=11) hx (by omega) (by omega)
      (fun i => cross_vanish _ (hmarks i) (hv R hR i))
    have hrz : R = 0 := hn R hR (cross_dvd hirr hu hf hz')
    rw [hrz,mul_zero,zero_add] at hdiv
    exact Prod.ext (Subtype.ext hpz) (Prod.ext (Subtype.ext hrz) (Subtype.ext (hn S hS hdiv)))
  have h := LinearMap.finrank_le_finrank_of_injective hI
  let : Module.Free K L := Module.Free.of_basis (Module.Basis.ofVectorSpace K L)
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,hl] at h
  omega

end PaleySquare.Edge

end

/-! Linear rows, the single quartic obstruction, and the concentration
criterion for every square parameter with prime base at least 11. -/

noncomputable section
namespace PaleySquare.Edge

open Polynomial Polynomial.Bivariate Finset PaleyRows PaleyMixed Module

theorem square_rows {K ι : Type*} [Field K] [Fintype ι] {x : ι → K}
    {p a : ℕ} [Fact p.Prime] [CharP K p]
    (ha : 6 ≤ a) (hp : 2*a=p+1) (hN : p*(a-1)+a+1=Fintype.card ι)
    (hx : Function.Injective x)
    (hno : ∀ T : Finset ι, Fintype.card ι ≤ T.card + (p+a-1) →
      ¬ HasMobius (fun i : T => x i.val) (p^2))
    (V : Submodule K K[X][Y]) [Module.Finite K V]
    (hD : a*a ≤ finrank K V) (hdeg : ∀ P ∈ V, xdeg P ≤ a)
    (hb : ∀ P ∈ rowModule V, Band p a P)
    (hv : ∀ P ∈ rowModule V, ∀ i, P.evalEval (x i) (x i ^ p) = 0) :
    False := by
  classical
  have hy : Function.Injective fun i => x i ^ p := (frobenius K p).injective.comp hx
  obtain ⟨hlo,hhi⟩ := square_rank ha hp hN hx hy hD hdeg hb hv
  obtain ⟨b,hli,_,hs,_,hh⟩ := reduced_rows V hdeg
  have hpos (i) : 1 ≤ xdeg (b i) := Nat.pos_of_ne_zero (fun e =>
    hli.ne_zero i (band_no_constant ha hp hN hy hb hv _ (row_mem hs i) e))
  have ht (i) := hb _ (row_mem hs i)
  have hz (i) := hv _ (row_mem hs i)
  have hex : ∃ i, xdeg (b i) = 1 := by
    by_contra! h
    have h2 (i) (_ : i ∈ univ) : 2 ≤ xdeg (b i) := by
      have := h i
      have := hpos i
      omega
    have he := sum_le_sum h2
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at he
    rw [Nat.add_mul,Nat.one_mul] at hh
    have hm' := Nat.mul_le_mul_left (a-1) hhi
    nlinarith only [hm',hh,hD,he,ha,hlo,hhi,show a-1+1=a by omega]
  obtain ⟨j,hj⟩ := hex
  have hc := size_estimate ha hp
  obtain ⟨F,hf,hfx,hfy,hjF,hM⟩ := degree_one_factor hx hy
    (show p+a-1+1 < Fintype.card ι by omega) (hli.ne_zero j) hj
    (Nat.le_sub_one_of_lt (ht j).degree) (hz j)
  have hu := large_factor ha hp hN hx hy hD hdeg (fun _ h => hb _ (Submodule.subset_span h))
    (fun _ h => hv _ (Submodule.subset_span h)) hf hfx hM
  let s := univ.filter (fun i => F ∣ b i)
  have hds (i) (hi : i ∈ s) : F ∣ b i := (mem_filter.mp hi).2
  have hdt (i) (hi : i ∉ s) : ¬F ∣ b i := fun h =>
    hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hsmall := few_divisibles ha hp hN hx hno hf hfx hu hM
    (hli.comp (fun i : s => i.val) Subtype.val_injective)
    (fun i => ht i.val) (fun i => hds _ i.property)
  rw [Fintype.card_coe] at hsmall
  have hcount := divisor_rank s ⟨j,mem_filter.mpr ⟨mem_univ _,hjF⟩⟩ hli
    (fun i _ => (ht i).degree) hf.ne_zero hds
  have hmiss (i) (hi : i ∉ s) :
      Fintype.card ι + F.natDegree ≤ 2*(p+a-1) + F.natDegree*xdeg (b i) := by
    by_contra! h
    apply hdt i hi
    refine PaleyCurve.divides_of_many (s := rowZeros univ x (fun i => x i^p) F)
      (x := x) (y := fun i => x i^p) hf hfy.ne' hx.injOn
      (fun _ h => (mem_rowZeros.mp h).2) (fun k _ => hz i k) ?_
    change F.natDegree * xdeg (b i) + (b i).natDegree * xdeg F < _
    rw [hfx,mul_one]
    have := (ht i).degree
    omega
  obtain ⟨hpe,ra,hn,h5,h2,hes,het⟩ := degree_pattern ha hp hN
    (by rw [Fintype.card_fin]; exact hlo) (by rw [Fintype.card_fin]; exact hhi)
    s hsmall hcount (fun i => xdeg (b i)) hpos
    (by rw [Fintype.card_fin]; exact (Nat.add_le_add_right hD _).trans hh) hmiss
  subst p a
  obtain ⟨hf12,hband,hmarks,L,hfin,hl,hb',hd',hv',hn'⟩ := five_to_two hn hx hy hf hfx hfy
    hli ht hz s (univ \ s)
    (Finset.disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp hi').2 hi) h5 h2 hds hes
    (fun i hi => hdt i (mem_sdiff.mp hi).2) (fun i hi => het i (mem_sdiff.mp hi).2)
  exact quartic_contradiction hn hx hy hf hfx hf12 hband hmarks hl hb' hd' hv' hn'

open PaleyShift PaleyDigits PaleyNeighbors

variable {K ι : Type*} [Field K] {p d : ℕ} {x ε : ι → K}

lemma square_no_line (hp : 11 ≤ p) (hd : 2*d=p^2+1)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^2) → Cap (p^2) T.card)
    {T : Finset ι} (hT : Fintype.card T = d+1)
    (S : Finset T) (hS : Fintype.card T ≤ S.card + (p+(p+1)/2-1)) :
    ¬ HasMobius (fun i : S => x i.val.val) (p^2) := by
  intro h
  have hh := (cap_subset hcap S h).first
  rw [Nat.sqrt_eq',pow_two] at hh
  rw [pow_two] at hd
  have := Nat.mul_le_mul_right p hp
  omega

variable [Fintype ι] [Fact p.Prime] [CharP K p]

theorem square_impossible (hp : 11 ≤ p) (hd : 2*d=p^2+1)
    (hN : p^2+3 ≤ 2*Fintype.card ι)
    (hx : Function.Injective x) (hs : ∀ i, ε i*ε i=1)
    (hid : ∀ i j, (x i-x j)^d = ε i*ε j*(x i^(p^2)-x j^(p^2))^d)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^2) → Cap (p^2) T.card) :
    False := by
  obtain ⟨T,_,hTc⟩ := exists_subset_card_eq
    (show d+1 ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  have hT : Fintype.card T = d+1 := (Fintype.card_coe T).trans hTc
  have hx' : Function.Injective (fun i : T => x i.val) := hx.comp Subtype.val_injective
  obtain ⟨W,hfin,hD,hdeg,hb,hv⟩ := signed_space (by omega) hd (by omega : d < Fintype.card T)
    hx' (ε := fun i : T => ε i.val) (fun i => hs _) (fun i j => hid _ _)
  have hh := twice_half (p := p) (by omega) 1
  rw [pow_one] at hh
  have hc : p*((p+1)/2-1)+(p+1)/2+1 = Fintype.card T := by
    have h := d_split (p := p) (by omega) hd (le_refl 1) (by decide)
    rw [show 2-1=1 by decide,pow_one,← show (p+1)/2-1=(p-1)/2 by omega] at h
    omega
  exact square_rows (a := (p+1)/2) (p := p) (by omega) (by omega) hc hx'
    (square_no_line hp hd hcap hT) W hD hdeg hb hv

end PaleySquare.Edge

end
