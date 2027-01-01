import Conjectures.EdgePublic.FerroSingleDeficitEntropy.UpperPressure

namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section
open Finset Real Filter Topology
open scoped Matrix Classical

/- Successive rotations put the mean in the first mode. -/
section Rotate
variable {B : Type} [Fintype B] [DecidableEq B]

lemma plane (x y : ℝ) : ∃ a b : ℝ, a^2 + b^2 = 1 ∧ a*x + b*y = 0 := by
  by_cases h : x^2 + y^2 = 0
  · exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg y, sq_nonneg (x-1), sq_nonneg (x+1)]⟩
  have hp : 0 < x^2 + y^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  refine ⟨y/√(x^2+y^2),-x/√(x^2+y^2),?_,by ring⟩
  rw [div_pow, div_pow, sq_sqrt hp.le, neg_sq, ← add_div, add_comm, div_self h]

def rotate (u : B → B → ℝ) (r k : B) (a b : ℝ) (i : B) : B → ℝ :=
  if i = k then a • u r + b • u k else
  if i = r then b • u r - a • u k else u i

lemma rotate_orth {u : B → B → ℝ} (hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    {r k : B} (hr : r ≠ k) {a b : ℝ} (hab : a^2+b^2 = 1) (i j : B) :
    dotProduct (rotate u r k a b i) (rotate u r k a b j) = if i = j then 1 else 0 := by
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      simp [rotate, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu, hr, hr.symm]
      nlinarith
    by_cases hjr : j = r
    · subst j
      simp [rotate, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hu, hr, hr.symm]
      ring
    simp [rotate,hj,hjr,add_dotProduct,smul_dotProduct,hu,Ne.symm hj,Ne.symm hjr]
  by_cases hir : i = r
  · subst i
    by_cases hj : j = k
    · subst j
      simp [rotate, sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu, hr, hr.symm]
      ring
    by_cases hjr : j = r
    · subst j
      simp [rotate, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hu, hr, hr.symm]
      nlinarith
    simp [rotate,hr,hj,hjr,sub_dotProduct,smul_dotProduct,hu,Ne.symm hj,Ne.symm hjr]
  by_cases hj : j = k
  · subst j
    simp [rotate,hi,hir,dotProduct_add,dotProduct_smul,hu]
  by_cases hjr : j = r
  · subst j
    simp [rotate,hr,hi,hir,dotProduct_sub,dotProduct_smul,hu]
  simp [rotate,hi,hir,hj,hjr,hu]

def quad (H : Matrix B B ℝ) (v : B → ℝ) := dotProduct v (H *ᵥ v)

omit [DecidableEq B] in
lemma rotate_quad {H : Matrix B B ℝ} (hH : H.IsSymm) {v w : B → ℝ} {E a b : ℝ}
    (hv : quad H v ≤ E) (hw : H *ᵥ w = E • w) (ho : dotProduct v w = 0)
    (hn : dotProduct w w = 1) (hab : a^2+b^2 = 1) :
    quad H (a • v + b • w) ≤ E := by
  have he : dotProduct w (H *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, hw,
      smul_dotProduct, dotProduct_comm, ho, smul_zero]
  unfold quad at *
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,he,ho,hn,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg a), congrArg (· * E) hab]

lemma rotate_family (H : Matrix B B ℝ) (hH : H.IsSymm) (v : B → B → ℝ) (e : B → ℝ)
    (hv : ∀ i j, dotProduct (v i) (v j) = if i = j then 1 else 0)
    (he : ∀ i, H *ᵥ v i = e i • v i)
    (C : ℝ) (_hc : 0 ≤ C) (hb : ∀ i x, |v i x| ≤ C)
    (r : B) (s : Finset B) (hr : r ∉ s) (hle : ∀ i ∈ s, e r ≤ e i) :
    ∃ u : B → B → ℝ,
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i ∈ s, (∑ x, u i x) = 0 ∧ quad H (u i) ≤ e i) ∧
      (∀ i, i ∉ s → i ≠ r → u i = v i) ∧
      (∀ E : ℝ, e r ≤ E → (∀ i ∈ s, e i ≤ E) → quad H (u r) ≤ E) ∧
      (∀ i x, |u i x| ≤ 2^s.card*C) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      refine ⟨v,hv,by simp,fun _ _ _ => rfl,?_,by simpa using hb⟩
      intro E hE _
      simpa [quad,he,dotProduct_smul,hv] using hE
    obtain ⟨k,hk,hmax⟩ := s.exists_max_image e h
    have hrk : r ≠ k := by rintro rfl; contradiction
    obtain ⟨u,hu,hz,huv,hq,hb'⟩ := ih (s.erase k) (erase_ssubset hk)
      (fun h => hr (mem_of_mem_erase h)) (fun i h => hle i (mem_of_mem_erase h))
    obtain ⟨a,b,hab,hzero⟩ := plane (∑ x, u r x) (∑ x, u k x)
    have hq' := hq (e k) (hle k hk) (fun i h => hmax i (mem_of_mem_erase h))
    have hek : H *ᵥ u k = e k • u k := by rw [huv k (notMem_erase _ _) hrk.symm,he]
    have hh {a b : ℝ} := rotate_quad (a := a) (b := b) hH hq' hek ((hu r k).trans (ite_eq_right hrk))
      ((hu k k).trans (ite_eq_left rfl))
    refine ⟨rotate u r k a b,rotate_orth hu hrk hab,?_,?_,?_,?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst i
        simp only [rotate, ↓reduceIte]
        exact ⟨by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]; exact hzero,
          hh hab⟩
      have hir : i ≠ r := fun he' => hr (he' ▸ hi)
      simpa only [rotate,ite_eq_right hik,ite_eq_right hir] using hz i (mem_erase.mpr ⟨hik,hi⟩)
    · intro i hi hir
      have hik : i ≠ k := fun he' => hi (he'.symm ▸ hk)
      simpa only [rotate,ite_eq_right hik,ite_eq_right hir] using
        huv i (fun h => hi (mem_of_mem_erase h)) hir
    · intro E _ hE
      simp only [rotate,ite_eq_right hrk,↓reduceIte,sub_eq_add_neg,← neg_smul]
      exact (hh (a := b) (b := -a) (by nlinarith)).trans (hE k hk)
    · intro i x
      have ha : |a| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg b]⟩
      have hb1 : |b| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg a],by nlinarith [sq_nonneg a]⟩
      have hmul (z : ℝ) (hz' : |z| ≤ 1) (j : B) :
          |z * u j x| ≤ 2^(s.erase k).card*C :=
        (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) hz').trans (hb' j x))
      have hd : (2:ℝ)^s.card*C = 2 * (2^(s.erase k).card*C) := by
        rw [← mul_assoc, ← pow_succ', card_erase_add_one hk]
      rw [hd]
      unfold rotate
      split_ifs
      · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        exact (abs_add_le _ _).trans (by linarith [hmul a ha r,hmul b hb1 k])
      · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        exact (abs_sub _ _).trans (by linarith [hmul b hb1 r,hmul a ha k])
      · linarith [hb' i x,abs_nonneg (u i x)]
end Rotate

section SymEnergy
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ}
    (u : B → B → ℝ) (hu : ∀ i j, ∑ x, u i x * u j x = if i = j then 1 else 0)

omit [Fintype B] in
lemma change_word (k : Fin p → B) (i : Fin p) (j : B) (hj : j ≠ k i)
    (σ : Equiv.Perm (Fin p)) : Function.update k i j ≠ k ∘ σ := by
  intro h
  have e := congrFun (wordCount_comp k σ) j
  rw [← h, wordCount, wordCount, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun r => if k r = j then 1 else 0) (mem_univ i)] at e
  have hh : (∑ r ∈ univ.erase i, if Function.update k i j r = j then 1 else (0:ℕ)) =
      ∑ r ∈ univ.erase i, if k r = j then 1 else 0 :=
    sum_congr rfl fun r hr => by rw [Function.update_of_ne (mem_erase.mp hr).1]
  simp [hh,hj.symm] at e

include hu in
lemma pair_change (k : Fin p → B) (i : Fin p) (j : B) :
    (∑ x, modeProduct u (Function.update k i j) x * symTrial u k x) =
      if j = k i then symWeight k else 0 := by
  by_cases hj : j = k i
  · subst j
    rw [Function.update_eq_self,ite_eq_left rfl, ← symTrial_pair u k _ (symTrial_symm u k),
      symTrial_norm u hu]
  simp only [symTrial, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp [modeProduct_orth u hu,change_word k i j hj,hj]

include hu in
lemma lap_one (H : Matrix B B ℝ) (k : Fin p → B) (x : Fin p → B) (i : Fin p) :
    (∑ y, H (x i) y * modeProduct u k (Function.update x i y)) =
      ∑ j, coeff u (H *ᵥ u (k i)) j * modeProduct u (Function.update k i j) x := by
  have he (j : B) : modeProduct u (Function.update k i j) x =
      u j (x i) * ∏ r ∈ univ.erase i, u (k r) (x r) := by
    unfold modeProduct tMode
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun r hr => by rw [Function.update_of_ne (mem_erase.mp hr).1]
  simp_rw [he, ← mul_assoc, ← sum_mul, modes_expand u hu]
  simp only [modeProduct,tMode_update,← mul_assoc,← sum_mul]
  rfl

include hu in
lemma lap_pair (H : Matrix B B ℝ) (k : Fin p → B) :
    (∑ x, tLap (X := fun _ : Fin p => B) (fun _ => H) (modeProduct u k) x *
      symTrial u k x) = (∑ i, quad H (u (k i))) * symWeight k := by
  unfold tLap
  simp_rw [lap_one u hu H, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [mul_assoc,← mul_sum, pair_change u hu]
  simp [quad,coeff,dotProduct]

omit [Fintype B] [DecidableEq B] in
lemma perm_sym (k : Fin p → B) (σ : Equiv.Perm (Fin p)) :
    symTrial u (k ∘ σ) = symTrial u k := by
  funext x
  unfold symTrial
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

include hu in
lemma sym_energy (H : Matrix B B ℝ) (hH : ∀ i j, H i j = H j i)
    (k : Fin p → B) :
    tupleForm H (symTrial u k) = (∑ i, quad H (u (k i))) * symWeight k := by
  have hh (σ : Equiv.Perm (Fin p)) :
      (∑ x, tLap (X := fun _ : Fin p => B) (fun _ => H) (modeProduct u (k ∘ σ)) x *
        symTrial u k x) = (∑ i, quad H (u (k i))) * symWeight k := by
    have hs : symWeight (k ∘ σ) = symWeight k := by
      rw [← symTrial_norm u hu,perm_sym, symTrial_norm u hu]
    rw [← perm_sym u k σ,lap_pair u hu,hs,show (∑ i, quad H (u ((k ∘ σ) i))) =
      ∑ i, quad H (u (k i)) from Equiv.sum_comp σ (fun i => quad H (u (k i)))]
  have he (x : Fin p → B) :
      tLap (X := fun _ : Fin p => B) (fun _ => H) (symTrial u k) x =
        (∑ σ : Equiv.Perm (Fin p), tLap (X := fun _ : Fin p => B) (fun _ => H)
          (modeProduct u (k ∘ σ)) x) / p.factorial := by
    simp only [symTrial,tLap,← mul_div_assoc,← sum_div,mul_sum]
    congr 1
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [tupleForm_eq H hH]
  simp_rw [he, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]
  have hp : (p.factorial:ℝ) ≠ 0 := by positivity
  simp only [hh,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hp]
  rw [sum_mul]

omit [DecidableEq B] in
lemma sym_zero (k : Fin p → B) (hz : ∀ i, ∑ x, u (k i) x = 0)
    (x : Fin p → B) (i : Fin p) : ∑ y, symTrial u k (Function.update x i y) = 0 := by
  simp only [symTrial, ← sum_div]
  rw [sum_comm]
  simp [modeProduct,tMode_update,← sum_mul,hz]
end SymEnergy

section Projection
variable {G : Board} {p : ℕ}

def Projected (f g : HSec G p → ℝ) :=
  g ∈ KSub G p ∧ ∀ v ∈ KSub G p, dotProduct v (f-g) = 0

lemma exists_proj {q : ℕ} (hp : 2*(q+1) ≤ V G) (f : HSec G (q+1) → ℝ) :
    ∃ w, f - Sm G q w ∈ KSub G (q+1) := by
  let A := (Sp G q).comp (Sm G q)
  have hi : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hn := Sp_Sm_adjoint G q (Sm G q w) w
    change Sp G q (Sm G q w) = 0 at hw
    rw [hw, zero_dotProduct] at hn
    apply Sm_injective hp
    rw [map_zero]
    exact dotProduct_self_eq_zero.mp hn.symm
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp hi) (Sp G q f)
  refine ⟨w,?_⟩
  change Sp G q (f-Sm G q w) = 0
  rw [map_sub,sub_eq_zero]
  exact hw.symm

lemma proj_sm {q : ℕ} (f : HSec G (q+1) → ℝ) (w : HSec G q → ℝ)
    (hw : f - Sm G q w ∈ KSub G (q+1)) : Projected f (f-Sm G q w) := by
  refine ⟨hw,fun v hv => ?_⟩
  change Sp G q v = 0 at hv
  rw [sub_sub_cancel,← Sp_Sm_adjoint,hv,zero_dotProduct]

lemma proj_any (hp : 2*p ≤ V G) (f : HSec G p → ℝ) : ∃ g, Projected f g := by
  cases p with
  | zero => exact ⟨f,Submodule.mem_top, by simp⟩
  | succ q =>
    obtain ⟨w,hw⟩ := exists_proj hp f
    exact ⟨_,proj_sm f w hw⟩

lemma proj_norm {f g : HSec G p → ℝ} (h : Projected f g) :
    dotProduct g g + dotProduct (f-g) (f-g) = dotProduct f f := by
  have hh := h.2 g h.1
  rw [dotProduct_sub] at hh
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm f g]
  linarith

lemma proj_frame {I : Type} [Fintype I] (hp : 2*p ≤ V G)
    (f g : I → HSec G p → ℝ) (hg : ∀ i, Projected (f i) (g i))
    (hf : ∀ v, ∑ i, dotProduct (f i) v ^ 2 ≤ dotProduct v v) (v : HSec G p → ℝ) :
    ∑ i, dotProduct (g i) v ^ 2 ≤ dotProduct v v := by
  obtain ⟨w,hw⟩ := proj_any hp v
  have he (i : I) : dotProduct (g i) v = dotProduct (f i) w := by
    have h₁ := hw.2 _ (hg i).1
    have h₂ := (hg i).2 _ hw.1
    rw [dotProduct_sub] at h₁ h₂
    rw [sub_eq_zero.mp h₁, dotProduct_comm, ← sub_eq_zero.mp h₂,dotProduct_comm]
  simp_rw [he]
  exact (hf w).trans ((le_add_of_nonneg_right
    (show 0 ≤ dotProduct (v-w) (v-w) from sum_nonneg fun _ _ => mul_self_nonneg _)).trans_eq
      (proj_norm hw))

lemma sp_point {q : ℕ} (u : X G → X G → ℝ) (k : Fin (q+1) → X G)
    (hz : ∀ i, ∑ x, u (k i) x = 0) {C : ℝ} (hb : ∀ i x, |u i x| ≤ C)
    (A : HSec G q) :
    |Sp G q (spinTrial u k) A| ≤ q * (√(q+1).factorial * C^(q+1)) := by
  let x : Fin (q+1) → X G := Fin.cons (k 0) (fun i => (enumeration A i).val)
  let z := fun y => Function.update x 0 y
  have him (y : X G) : univ.image (z y) = insert y A.val := by
    ext b
    simp only [mem_image,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => left; simp [z]
      | succ i => right; simp [z,x]
    · rintro (rfl|hb')
      · exact ⟨0,by simp [z]⟩
      obtain ⟨i,hi⟩ := (enumeration A).surjective ⟨b,hb'⟩
      exact ⟨i.succ,by simp [z,x,hi]⟩
  let w := fun y => √(q+1).factorial * symTrial u k (z y)
  have hw : ∑ y, w y = 0 := by
    unfold w z
    rw [← mul_sum,sym_zero u k hz, mul_zero]
  have he : Sp G q (spinTrial u k) A = ∑ y : {y : X G // y ∉ A.val}, w y.val := by
    apply sum_congr rfl
    intro y _
    have hi : Function.Injective (z y.val) := by
      rw [← Set.injOn_univ,← coe_univ,← card_image_iff,him,card_insert_of_notMem y.property,
        A.property,card_univ,Fintype.card_fin]
    have hocc : (⟨insert y.val A.val, by rw [card_insert_of_notMem y.property,A.property]⟩ :
        HSec G (q+1)) = occupied ⟨z y.val,hi⟩ := Subtype.ext (him _).symm
    obtain ⟨τ,hτ⟩ := enumeration_perm (⟨z y.val,hi⟩ : Distinct (X G) (q+1))
    change spinTrial u k (⟨insert y.val A.val,_⟩ : HSec G (q+1)) = _
    rw [hocc,spinTrial,restrictSym,hτ,symTrial_symm]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ A.val)] at hw
  rw [he,eq_neg_of_add_eq_zero_right hw,abs_neg, ← Finset.sum_subtype A.val (fun _ => Iff.rfl) w]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _y ∈ A.val, √(q+1).factorial * C^(q+1) := by
      refine sum_le_sum fun y _ => ?_
      unfold w
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (symTrial_bound u C hb k _) (sqrt_nonneg _)
    _ = _ := by simp [A.property]

def projConst (p : ℕ) (C : ℝ) := (p:ℝ)^2 * p.factorial * C^p

lemma project_spin (hp : 2*p ≤ V G) (hv : 0 < V G)
    (u : X G → X G → ℝ) (k : Fin p → X G)
    (hz : ∀ i, ∑ x, u (k i) x = 0) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ i x, |u i x| ≤ √(C / (V G:ℝ))) :
    ∃ g, Projected (spinTrial u k) g ∧
      dotProduct (spinTrial u k-g) (spinTrial u k-g) ≤ projConst p C / V G ∧
      dotProduct g (HMat G p *ᵥ g) ≤ dotProduct (spinTrial u k) (HMat G p *ᵥ spinTrial u k) := by
  cases p with
  | zero => exact ⟨spinTrial u k,⟨Submodule.mem_top,by simp⟩,by simp [projConst],le_rfl⟩
  | succ q =>
    let f := spinTrial u k
    obtain ⟨w,hw⟩ := exists_proj hp f
    let g := f-Sm G q w
    have h := proj_sm f w hw
    refine ⟨g,h,?_,?_⟩
    · have hge : 1 ≤ (V G:ℝ)-2*q := by
        have : 2*(q+1:ℝ) ≤ V G := by exact_mod_cast hp
        linarith
      change dotProduct (f-(f-Sm G q w)) (f-(f-Sm G q w)) ≤ _
      rw [sub_sub_cancel]
      have hd : 0 ≤ dotProduct (Sm G q w) (Sm G q w) := sum_nonneg fun _ _ => mul_self_nonneg _
      apply le_trans (le_mul_of_one_le_left hd hge)
      apply le_trans (norm_sq_proj_perp_le hp f _ ⟨w,rfl⟩ hw)
      let D := (q:ℝ) * (√(q+1).factorial * √(C / (V G:ℝ))^(q+1))
      calc
        _ ≤ ∑ _A : HSec G q, D^2 := by
          refine sum_le_sum fun A _ => ?_
          rw [← sq,← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (sp_point u k hz hb A) _
        _ ≤ (V G:ℝ)^q * D^2 := by
          rw [sum_const,card_univ,card_HSec,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (V G) q) (sq_nonneg _)
        _ ≤ _ := by
          have hv' : (0:ℝ) < V G := by positivity
          unfold D projConst
          rw [mul_pow,mul_pow (√_),sq_sqrt (by positivity),← pow_mul,mul_comm (q+1) 2,
            pow_mul,sq_sqrt (by positivity),div_pow,Nat.cast_add,Nat.cast_one]
          rw [pow_succ (V G:ℝ)]
          field_simp
          nlinarith only [mul_le_mul_of_nonneg_right (show (q:ℝ)^2 ≤ (q+1:ℝ)^2 by
            nlinarith [Nat.cast_nonneg (α := ℝ) q])
            (show 0 ≤ C^(q+1) by positivity)]
    · have ha := h.2 _ (KSub_HMat_invariant G (q+1) g hw)
      have hz' : Sp G q g = 0 := hw
      have hcross : dotProduct g (HMat G (q+1) *ᵥ Sm G q w) = 0 := by
        rw [Sm_HMat,← Sp_Sm_adjoint,hz',zero_dotProduct]
      change dotProduct _ (f-(f-Sm G q w)) = 0 at ha
      rw [sub_sub_cancel,dotProduct_comm] at ha
      have he : f = g + Sm G q w := (sub_add_cancel f _).symm
      change dotProduct g _ ≤ dotProduct f (HMat G (q+1) *ᵥ f)
      rw [he,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hcross,ha]
      linarith [quad_HMat_nonneg (Sm G q w)]
end Projection

section Frames
variable {G : Board} {p : ℕ}

def Top (p : ℕ) (f : Config G → ℝ) :=
  (∀ A, A.card ≠ p → f A = 0) ∧
  (∀ A : Config G, (∑ x, if x ∈ A then 0 else f (insert x A)) = 0)

def mass {Y : Type} [Fintype Y] (f : Y → ℝ) := dotProduct f f

lemma mass_nn {Y : Type} [Fintype Y] (f : Y → ℝ) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

def Earn (G : Board) (t : ℝ) (p : ℕ) (r : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (f : I → Config G → ℝ) (c : I → ℝ),
    (∀ i, Top (G := G) p (f i)) ∧
    (∀ v, ∑ i, dotProduct v (f i)^2 ≤ mass v) ∧
    (∀ i, form G (deficitWall G) t 0 (f i) ≤ c i * mass (f i)) ∧
    exp r ≤ ∑ i, mass (f i) * exp (-c i)

lemma sum_insert (A : Config G) (f : Config G → ℝ) :
    (∑ x, if x ∈ A then 0 else f (insert x A)) =
    ∑ x : {x : X G // x ∉ A}, f (insert x.val A) := by
  have h (x : X G) : (if x ∈ A then 0 else f (insert x A)) = (if x ∉ A then f (insert x A) else 0) := by split <;> simp_all
  simp_rw [h]
  rw [← sum_filter]
  exact Finset.sum_subtype _ (by simp) (fun x => f (insert x A))

lemma top_ext (v : HSec G p → ℝ) (hv : v ∈ KSub G p) : Top p (extendSector v) := by
  refine ⟨fun A h => dite_eq_right h, fun A => ?_⟩
  by_cases h : A.card+1 = p
  · subst p
    change Sp G A.card v = 0 at hv
    have he := congrFun hv ⟨A,rfl⟩
    rw [sum_insert]
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro x _
    simp [extendSector,x.property,card_insert_of_notMem]
  refine sum_eq_zero fun x _ => ?_
  split
  · rfl
  · rename_i hx
    exact dite_eq_right (by rw [card_insert_of_notMem hx]; exact h)

lemma top_rev {f : Config G → ℝ} (h : Top p f) :
    ∃ v : HSec G p → ℝ, v ∈ KSub G p ∧ f = extendSector v := by
  refine ⟨fun A => f A.val,?_,?_⟩
  · cases p with
    | zero => exact Submodule.mem_top
    | succ q =>
      change Sp G q _ = 0
      funext A
      have he := h.2 A.val
      rw [sum_insert] at he
      exact he
  · funext A
    by_cases ha : A.card = p
    · simp [extendSector,ha]
    · simp [extendSector,ha,h.1 A ha]

lemma ext_mass (v : HSec G p → ℝ) : mass (extendSector v) = mass v := by
  rw [mass,extended_dot]
  simp [extendSector,show ∀ A : HSec G p, A.val.card = p from fun A => A.property,mass]

lemma ext_form (v : HSec G p → ℝ) (U : Config G → ℝ) (t : ℝ) :
    form G U t 0 (extendSector v) =
      t * (dotProduct v (HMat G p *ᵥ v) + ∑ A, U A.val * v A ^ 2) := by
  have hv (A : HSec G p) : extendSector v A.val = v A := dite_eq_left A.property
  have hs (f : Config G → ℝ) (hf : ∀ A, A.card ≠ p → f A = 0) :
      ∑ A, f A = ∑ A : HSec G p, f A.val := by
    have h := extended_dot G (fun A : HSec G p => f A.val) (fun _ => 1)
    have he : extendSector (fun A : HSec G p => f A.val) = f := by
      funext A
      by_cases ha : A.card = p <;> simp [extendSector,ha,hf]
    simpa [he,dotProduct] using h
  have hd (e : E G) : (∑ A, (extendSector v (exchange e A) - extendSector v A)^2) =
      ∑ A : HSec G p, (v (permAction (Equiv.swap e.1 (tip e)) A)-v A)^2 := by
    rw [hs _ (fun A h => by simp [extendSector,h])]
    exact sum_congr rfl fun A _ => by
      rw [hv,← hv (permAction _ A)]
      rfl
  rw [form,hs _ (fun A h => by simp [extendSector,h]),quad_HMat]
  simp only [hv,hd,zero_mul,zero_add,mul_assoc,← mul_sum]
  ring

def kw (G : Board) (p : ℕ) (i : Fin (kDim G p)) := (kBasis G p i).1.ofLp

lemma kexpand (v : HSec G p → ℝ) (hv : v ∈ KSub G p) :
    ∑ i, dotProduct v (kw G p i) • kw G p i = v := by
  let w : KEuc G p := ⟨toEuc G p v,⟨v,hv,rfl⟩⟩
  let b := kBasis G p
  have h := congrArg (KEuc G p).subtype (b.sum_repr' w)
  apply (toEuc G p).injective
  rw [map_sum]
  rw [map_sum] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  rw [map_smul,map_smul]
  have hi : inner ℝ (b i) w = dotProduct v (kw G p i) := by
    change inner ℝ (b i).val (toEuc G p v) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  rw [hi]
  rfl

lemma earn_W {t r : ℝ} (_ht : 0 ≤ t) (hw : deficitWall G = 0)
    (hp : 2*p ≤ V G) (h : Earn G t p r) : r ≤ log (W G t p) := by
  rw [← exp_le_exp,exp_log (W_pos hp t),W_eq_sum_kEval G p hp]
  obtain ⟨I,inst,f,c,hf,hb,he,hr⟩ := h
  choose v hv hfv using fun i => top_rev (hf i)
  have heq (i) : ∑ j, dotProduct (v i) (kw G p j)^2 = mass (v i) := by
    unfold mass
    conv_rhs => rhs; rw [← kexpand _ (hv i)]
    rw [dotProduct_sum]
    simp only [dotProduct_smul,smul_eq_mul,sq]
  have hen (i) : (∑ j, t * kEval G p j * dotProduct (v i) (kw G p j)^2) ≤
      c i * mass (v i) := by
    have hi := he i
    rw [hfv,hw,ext_mass,ext_form] at hi
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at hi
    refine le_trans (le_of_eq ?_) hi
    conv_rhs => rhs; rhs; rhs; rw [← kexpand _ (hv i)]
    rw [Matrix.mulVec_sum,dotProduct_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul,kw,HK_kBasis,smul_smul,dotProduct_smul,smul_eq_mul]
    ring
  have hb' (j) : ∑ i, dotProduct (v i) (kw G p j)^2 ≤ 1 := by
    have hh := hb (extendSector (kw G p j))
    have hn : mass (kw G p j) = 1 := by
      have hn := (kBasis G p).orthonormal.1 j
      rw [mass,kw,← euc_norm_sq_eq_dot,show ‖(kBasis G p j).1‖ = ‖kBasis G p j‖ from rfl,hn,one_pow]
    rw [ext_mass,hn] at hh
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hh
    rw [hfv,extended_dot]
    have hh' : (fun A : HSec G p => extendSector (kw G p j) A.val) = kw G p j := by
      funext A; exact dite_eq_left A.property
    rw [hh',dotProduct_comm]
  have H := trace_lower_frame (fun j => t * kEval G p j)
    (fun i j => dotProduct (v i) (kw G p j)) 1 c hb'
  simp only [neg_mul,one_mul,heq] at H
  simp only [neg_mul]
  refine hr.trans (le_trans ?_ H)
  refine sum_le_sum fun i _ => ?_
  rw [hfv,ext_mass]
  exact mul_le_mul_of_nonneg_right (by linarith [hen i]) (exp_pos _).le
end Frames

/- Conservation of the number on each side kills off-diagonal cut bonds. -/
section Assembly
variable {G L B : Board} {p q : ℕ}

def Fits (L G : Board) (p : ℕ) (φ : X L → X G) :=
  Retains L G φ ∧ (p = 0 ∨ ∀ x i, x = tip (l := L) (x,i) →
    tip (l := G) (φ x,i) = φ x ∨ tip (l := G) (φ x,i) ∉ Set.range φ)

lemma bond_ok (e : E G) (A : Config G) (f : Config G → ℝ)
    (hf : f A ≠ 0 → f (exchange e A) ≠ 0 → (e.1 ∈ A ↔ e.1 ∈ exchange e A)) :
    0 ≤ bond true e A f := by
  have hz : 0 ≤ f (exchange e A) * f A := by
    by_cases ha : f A = 0
    · simp [ha]
    by_cases hb : f (exchange e A) = 0
    · simp [hb]
    have he := hf ha hb
    rw [mem_exchange,Equiv.swap_apply_left] at he
    have hh : exchange e A = A := by
      ext x
      rw [mem_exchange,Equiv.swap_apply_def]
      split
      · rename_i h; rw [h]; exact he.symm
      split
      · rename_i h; rw [h]; exact he
      exact Iff.rfl
    rw [hh]
    exact mul_self_nonneg _
  by_cases h : e.1 = tip e
  · rw [bond_loop _ _ h]
  by_cases ha : e.1 ∈ A
  · simp only [bond, ↓reduceIte, ends, occupation, h, ha]
    split <;> nlinarith [sq_nonneg (f A)]
  by_cases hb : tip e ∈ A
  · simp only [bond, ↓reduceIte, ends, occupation, h, ha, hb]
    nlinarith
  have hfix : exchange e A = A := by
    ext x
    simp only [exchange, Finset.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [Equiv.swap_apply_of_ne_of_ne (show y ≠ e.1 by rintro rfl; contradiction)
        (show y ≠ tip e by rintro rfl; contradiction)]
      exact hy
    · intro hx
      exact ⟨x,hx,Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
        (by rintro rfl; contradiction)⟩
  simp [bond, hfix, ends, occupation, h, ha, hb]
lemma minor_fixed (φ : X L → X G) (hφ : Function.Injective φ)
    (h : Fits L G p φ) (a : Config L → Config G)
    (ha : ∀ C x, φ x ∈ a C ↔ x ∈ C)
    (hfixed : ∀ z, z ∉ Set.range φ → ∀ C D, z ∈ a C ↔ z ∈ a D)
    (f : Config G → ℝ) (hf : ∀ Y, f Y ≠ 0 → ∃ U : Config L, U.card = p ∧ ∀ x, φ x ∈ Y ↔ x ∈ U) (C : Config L) (e : E L) :
    bond true e C (f ∘ a) ≤ bond (G := G) true (φ e.1,e.2) (a C) f := by
  let g : E G := (φ e.1,e.2)
  rcases h.1 e with he | he
  · rw [bond_loop _ _ he]
    apply bond_ok
    intro ha' hb'
    obtain ⟨A,hA,hA'⟩ := hf _ ha'
    obtain ⟨D,hD,hD'⟩ := hf _ hb'
    change φ e.1 ∈ _ ↔ φ e.1 ∈ _
    rw [hA',hD']
    rcases h.2 with h0|hh
    · rw [card_eq_zero.mp (hA.trans h0),card_eq_zero.mp (hD.trans h0)]
    have he' : ∀ y, y ≠ e.1 → (y ∈ D ↔ y ∈ A) := by
      intro y hy
      rw [← hD',mem_exchange,← hA']
      have hne : φ y ≠ g.1 := fun heq => hy (hφ heq)
      rw [Equiv.swap_apply_of_ne_of_ne hne]
      rcases hh e.1 e.2 he with hh'|hh'
      · exact fun heq => hne (heq.trans hh')
      · exact fun heq => hh' ⟨y,heq⟩
    have her : D.erase e.1 = A.erase e.1 := by
      ext y
      simp only [mem_erase]
      exact and_congr_right fun hy => he' y hy
    have hec := congrArg Finset.card her
    by_cases ha0 : e.1 ∈ A <;> by_cases hd : e.1 ∈ D
    · exact iff_of_true ha0 hd
    · rw [erase_eq_of_notMem hd,card_erase_of_mem ha0] at hec
      have := card_pos.mpr ⟨_,ha0⟩
      omega
    · rw [erase_eq_of_notMem ha0,card_erase_of_mem hd] at hec
      have := card_pos.mpr ⟨_,hd⟩
      omega
    · exact iff_of_false ha0 hd
  have hg : tip g = φ (tip e) := he.symm
  have hx : exchange g (a C) = a (exchange e C) := by
    ext z
    rw [mem_exchange, hg, show g.1 = φ e.1 from rfl]
    by_cases hz : z ∈ Set.range φ
    · obtain ⟨y,rfl⟩ := hz
      rw [ha, mem_exchange]
      simp only [Equiv.swap_apply_def, hφ.eq_iff]
      split_ifs <;> apply ha
    · rw [Equiv.swap_apply_of_ne_of_ne (by intro h0; exact hz ⟨_,h0.symm⟩)
        (by intro h0; exact hz ⟨_,h0.symm⟩)]
      exact hfixed z hz C _
  have hy : ends g (a C) = ends e C := by
    simp only [ends, occupation, hg, show g.1 = φ e.1 from rfl, ha, hφ.eq_iff]
  change _ ≤ bond true g _ _
  simp only [bond, Function.comp_apply, hx, hy, le_refl]

lemma fixed_bonds (e : X L ⊕ X B ≃ X G)
    (hl : Fits L G p (fun x => e (.inl x))) (hr : Fits B G q (fun x => e (.inr x)))
    (f : Config G → ℝ) (hf : ∀ A D, f (joinCfg e (A,D)) ≠ 0 → A.card = p ∧ D.card = q) (A : Config L) (D : Config B) :
    (∑ i : E L, bond true i A (fun x => f (joinCfg e (x,D)))) +
    (∑ i : E B, bond true i D (fun y => f (joinCfg e (A,y)))) ≤
      ∑ i : E G, bond true i (joinCfg e (A,D)) f := by
  conv_rhs => rw [Fintype.sum_prod_type, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := X B)]
  apply add_le_add
  · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    refine minor_fixed _ (e.injective.comp Sum.inl_injective) hl
      (fun C => joinCfg e (C,D)) (fun C => join_left e C D) ?_ f (by
        intro Y hY
        obtain ⟨⟨a,b⟩,rfl⟩ := (joinCfg e).surjective Y
        exact ⟨a,(hf a b hY).1,join_left e a b⟩) A (x,i)
    intro z hz C C'
    obtain ⟨x|y,rfl⟩ := e.surjective z
    · exact (hz ⟨x,rfl⟩).elim
    · rw [join_right, join_right]
  · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    refine minor_fixed _ (e.injective.comp Sum.inr_injective) hr
      (fun C => joinCfg e (A,C)) (fun C => join_right e A C) ?_ f (by
        intro Y hY
        obtain ⟨⟨a,b⟩,rfl⟩ := (joinCfg e).surjective Y
        exact ⟨b,(hf a b hY).2,join_right e a b⟩) D (x,i)
    intro z hz C C'
    obtain ⟨x|y,rfl⟩ := e.surjective z
    · rw [join_left, join_left]
    · exact (hz ⟨y,rfl⟩).elim

lemma fixed_split (e : X L ⊕ X B ≃ X G)
    (hl : Fits L G p (fun x => e (.inl x))) (hr : Fits B G q (fun x => e (.inr x)))
    (t b : ℝ) (ht : 0 ≤ t) (f : Config G → ℝ) (hf : ∀ A D, f (joinCfg e (A,D)) ≠ 0 → A.card = p ∧ D.card = q) :
    signB true * splitForm L B (boundary true L) (boundary true B) t b (f ∘ joinCfg e) ≤
      signB true * form G (boundary true G) t b f := by
  rw [sum_split_local, form_local, ← Equiv.sum_comp (joinCfg e), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨A,D⟩ _ => ?_
  simp only [localCost, Function.comp_apply, join_size, Nat.cast_add]
  have h := mul_le_mul_of_nonneg_left (fixed_bonds e hl hr f hf A D) ht
  simp only [signB, ↓reduceIte]
  linarith

def tensor (e : X L ⊕ X B ≃ X G) (v : Config L → ℝ) (w : Config B → ℝ) (A : Config G) :=
  v ((joinCfg e).symm A).1 * w ((joinCfg e).symm A).2

lemma tensor_eval (e : X L ⊕ X B ≃ X G) (v : Config L → ℝ) (w : Config B → ℝ)
    (A : Config L) (D : Config B) : tensor e v w (joinCfg e (A,D)) = v A * w D := by
  simp [tensor]

lemma tensor_top (e : X L ⊕ X B ≃ X G) {v : Config L → ℝ} {w : Config B → ℝ}
    (hv : Top p v) (hw : Top q w) : Top (p+q) (tensor e v w) := by
  constructor
  · intro C
    obtain ⟨⟨A,D⟩,rfl⟩ := (joinCfg e).surjective C
    rw [join_size,tensor_eval]
    intro h
    by_cases ha : A.card = p
    · rw [hw.1 _ (by omega),mul_zero]
    · rw [hv.1 _ ha,zero_mul]
  · intro C
    obtain ⟨⟨A,D⟩,rfl⟩ := (joinCfg e).surjective C
    have hl (x : X L) : insert (e (.inl x)) (joinCfg e (A,D)) = joinCfg e (insert x A,D) := by
      ext z
      obtain ⟨y|y,rfl⟩ := e.surjective z <;>
        simp [join_left,join_right]
    have hr (x : X B) : insert (e (.inr x)) (joinCfg e (A,D)) = joinCfg e (A,insert x D) := by
      ext z
      obtain ⟨y|y,rfl⟩ := e.surjective z <;>
        simp [join_left,join_right]
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
    simp only [hl,hr,join_left,join_right,tensor_eval]
    have h1 := congrArg (· * w D) (hv.2 A)
    have h2 := congrArg (v A * ·) (hw.2 D)
    simp only [sum_mul,mul_sum,ite_mul,mul_ite,mul_zero,zero_mul] at h1 h2
    rw [h1,h2,add_zero]

lemma tensor_mass (e : X L ⊕ X B ≃ X G) (v : Config L → ℝ) (w : Config B → ℝ) :
    mass (tensor e v w) = mass v * mass w := by
  unfold mass dotProduct
  rw [← Equiv.sum_comp (joinCfg e),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun D _ => by rw [tensor_eval]; ring

lemma tensor_frame (e : X L ⊕ X B ≃ X G) {I J : Type} [Fintype I] [Fintype J]
    {v : I → Config L → ℝ} {w : J → Config B → ℝ}
    (hv : ∀ f, ∑ i, dotProduct f (v i)^2 ≤ mass f)
    (hw : ∀ f, ∑ j, dotProduct f (w j)^2 ≤ mass f) (f : Config G → ℝ) :
    ∑ a : I × J, dotProduct f (tensor e (v a.1) (w a.2))^2 ≤ mass f := by
  let g := fun A D => f (joinCfg e (A,D))
  have he (i j) : dotProduct f (tensor e (v i) (w j)) =
      dotProduct (fun D => dotProduct (fun A => g A D) (v i)) (w j) := by
    rw [dotProduct,← Equiv.sum_comp (joinCfg e),Fintype.sum_prod_type,sum_comm]
    simp only [g,dotProduct,sum_mul,mul_assoc,tensor_eval]
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  apply le_trans (sum_le_sum fun i _ => hw _)
  unfold mass
  simp only [dotProduct,← sq]
  rw [sum_comm,← Equiv.sum_comp (joinCfg e) (fun x => f x ^ 2),Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun D _ => by simpa only [g,mass,dotProduct,sq] using hv (fun A => g A D)

lemma scale_form (G : Board) (f : Config G → ℝ) (a t : ℝ) :
    form G (deficitWall G) t 0 (fun A => f A * a) =
      form G (deficitWall G) t 0 f * (a*a) := by
  simp only [form,← sub_mul,mul_pow,← mul_assoc,← sum_mul,sq a]
  ring

lemma tensor_energy (e : X L ⊕ X B ≃ X G) (hl : Fits L G p (fun x => e (.inl x)))
    (hr : Fits B G q (fun x => e (.inr x))) {v : Config L → ℝ} {w : Config B → ℝ}
    (hv : Top p v) (hw : Top q w) {t : ℝ} (ht : 0 ≤ t) :
    form G (deficitWall G) t 0 (tensor e v w) ≤
    form L (deficitWall L) t 0 v * mass w + form B (deficitWall B) t 0 w * mass v := by
  have hf (A D) (h : tensor e v w (joinCfg e (A,D)) ≠ 0) : A.card = p ∧ D.card = q := by
    rw [tensor_eval] at h
    exact ⟨Classical.byContradiction fun ha => h (by rw [hv.1 A ha,zero_mul]),
      Classical.byContradiction fun hd => h (by rw [hw.1 D hd,mul_zero])⟩
  have h := fixed_split e hl hr t 0 ht (tensor e v w) hf
  simp only [signB, boundary, ↓reduceIte, neg_mul,one_mul,neg_le_neg_iff,splitForm,
    Function.comp_apply,tensor_eval,scale_form] at h
  simp_rw [mul_comm (v _) (w _),scale_form] at h
  simpa only [mass,dotProduct,mul_sum] using h

lemma earn_join {t a b : ℝ} (ht : 0 ≤ t) (e : X L ⊕ X B ≃ X G)
    (hl : Fits L G p (fun x => e (.inl x))) (hr : Fits B G q (fun x => e (.inr x)))
    (ha : Earn L t p a) (hb : Earn B t q b) : Earn G t (p+q) (a+b) := by
  obtain ⟨I,ii,v,c,hv,hv',he,ha⟩ := ha
  obtain ⟨J,jj,w,d,hw,hw',hd,hb⟩ := hb
  refine ⟨I × J,inferInstance,fun z => tensor e (v z.1) (w z.2),fun z => c z.1+d z.2,
    fun z => tensor_top e (hv _) (hw _), tensor_frame e hv' hw',?_,?_⟩
  · rintro ⟨i,j⟩
    apply (tensor_energy e hl hr (hv i) (hw j) ht).trans
    rw [tensor_mass]
    exact (add_le_add (mul_le_mul_of_nonneg_right (he i) (mass_nn _))
      (mul_le_mul_of_nonneg_right (hd j) (mass_nn _))).trans_eq (by ring)
  rw [exp_add,Fintype.sum_prod_type]
  apply le_trans (mul_le_mul ha hb (exp_pos _).le ((exp_pos _).le.trans ha))
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [tensor_mass,neg_add,exp_add]; ring
end Assembly

section TrialBounds
variable {G : Board} {p : ℕ}

lemma earn_tangent {t r : ℝ} {I : Type} [Fintype I] (v : I → HSec G p → ℝ)
    (c : I → ℝ) (hv : ∀ i, v i ∈ KSub G p)
    (hb : ∀ w, ∑ i, dotProduct (v i) w^2 ≤ mass w)
    (hr : exp r ≤ ∑ i, ((1+c i)*mass (v i) -
      t*(dotProduct (v i) (HMat G p *ᵥ v i) + ∑ A, deficitWall G A.val * v i A^2)) * exp (-c i)) :
    Earn G t p r := by
  let u := fun i => extendSector (v i)
  let a := fun i => form G (deficitWall G) t 0 (u i) / mass (u i)
  have he (i) : form G (deficitWall G) t 0 (u i) = a i * mass (u i) := by
    by_cases h : mass (u i) = 0
    · have hz : u i = 0 := dotProduct_self_eq_zero.mp h
      rw [hz]
      simp [form,mass]
    exact (div_mul_cancel₀ _ h).symm
  refine ⟨I,inferInstance,u,a,fun i => top_ext _ (hv i),?_,fun i => (he i).le,?_⟩
  · intro f
    let w := fun A : HSec G p => f A.val
    have hsq : mass w ≤ mass f := by
      unfold mass dotProduct
      have hi : Function.Injective (fun A : HSec G p => A.val) := Subtype.val_injective
      have he := sum_image hi.injOn (s := univ) (f := fun A => f A * f A)
      apply he.ge.trans
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_self_nonneg _
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ((hb w).trans hsq)
    rw [show u i = extendSector (v i) from rfl, extended_dot,dotProduct_comm]
  refine hr.trans (sum_le_sum fun i _ => ?_)
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (c i - a i))
    (mul_nonneg (mass_nn (u i)) (exp_pos (-c i)).le)
  rw [← mul_assoc (exp _), mul_comm (exp _) (mass _),mul_assoc (mass _),← exp_add,
    show c i - a i + -c i = -a i by ring] at hi
  rw [← ext_form,← ext_mass]
  change ((1+c i)*mass (u i) - form G (deficitWall G) t 0 (u i))*_ ≤ _
  rw [he]
  exact le_trans (le_of_eq (by ring)) hi

lemma vacuum (G : Board) (t : ℝ) : Earn G t 0 0 := by
  let v := fun _ : Unit => fun _ : HSec G 0 => (1:ℝ)
  refine earn_tangent v (fun _ => 0) (fun _ => Submodule.mem_top) ?_ ?_
  · intro w
    have hh := trial_bessel w v (by simp [v])
    simpa only [v,dotProduct,mass,mul_one,one_mul] using hh
  have hh (A : HSec G 0) : deficitWall G A.val = 0 := by
    rw [card_eq_zero.mp A.property]
    simp [deficitWall,ends,occupation]
  simp only [quad_HMat,hh]
  simp [mass,v,dotProduct]

variable {L : Fin 3 → ℕ}
lemma penalty_le_three (A : HSec (rectBox L) p) :
    0 ≤ rectPenalty true L A.val ∧ rectPenalty true L A.val ≤ 3*p := by
  change 0 ≤ (∑ x ∈ A.val, ∑ i, endPenalty (L i) (x i)) ∧
    (∑ x ∈ A.val, ∑ i, endPenalty (L i) (x i)) ≤ 3*p
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun i _ => by unfold endPenalty; split_ifs <;> norm_num
  calc
    _ ≤ ∑ _x ∈ A.val, ∑ _i : Fin 3, (1:ℝ) :=
      sum_le_sum fun x _ => sum_le_sum fun i _ => by unfold endPenalty; split_ifs <;> norm_num
    _ = _ := by simp [A.property,mul_comm]

lemma hard_board (w : HSec (rectBox L) p → ℝ) :
    hardCoreForm (rectLap true L) w = dotProduct w (HMat (rectBox L) p *ᵥ w) +
      ∑ A : HSec (rectBox L) p, rectPenalty true L A.val * w A^2 :=
  hardCoreForm_rect true L p w

lemma wall_bound (v w : HSec (rectBox L) p → ℝ) {d : ℝ} (hd : 0 < d)
    (he : dotProduct w (HMat (rectBox L) p *ᵥ w) ≤ dotProduct v (HMat (rectBox L) p *ᵥ v)) :
    hardCoreForm (rectLap true L) w ≤ (1+d)*hardCoreForm (rectLap true L) v +
      ((1+1/d)*(3*p)) * mass (v-w) := by
  apply le_trans (hard_board w).le
  refine le_trans ?_ (le_of_eq (congrArg (fun z => (1+d)*z + ((1+1/d)*(3*p))*mass (v-w)) (hard_board v).symm))
  rw [mul_add (1+d),add_assoc]
  apply add_le_add (he.trans (le_mul_of_one_le_left (quad_HMat_nonneg v) (by linarith)))
  rw [mass,dotProduct,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  have h := penalty_le_three A
  have h1 : w A^2 ≤ (1+d) * v A^2 + (1+1/d) * (v A-w A)^2 := by
    field_simp
    nlinarith only [sq_nonneg (d*v A + (v A-w A))]
  have h2 := mul_le_mul_of_nonneg_right h.2
    (show 0 ≤ (1+1/d)*(v A-w A)^2 by positivity)
  rw [Pi.sub_apply]
  nlinarith only [h2,mul_le_mul_of_nonneg_left h1 h.1]

def cutLoss (p : ℕ) (C : ℝ) := (p:ℝ)^2*C^p + projConst p C

def credit (p : ℕ) (C d t N a w : ℝ) :=
  ((1+a)*(w-cutLoss p C / N) - ((1+d)*a*w +
    ((1+1/d)*(3*p))*projConst p C*(t/N)))*exp (-a)

lemma local_credit (L : Fin 3 → ℕ) [Nonempty (Rect L)] (p : ℕ)
    (hp : 2*p ≤ V (rectBox L)) {C d t r : ℝ} (hc : 0 ≤ C) (hd : 0 < d) (ht : 0 ≤ t)
    (u : Rect L → Rect L → ℝ)
    (hu : ∀ i j, ∑ x, u i x * u j x = if i = j then 1 else 0)
    (hb : ∀ i x, |u i x| ≤ √(C / (V (rectBox L):ℝ)))
    {I : Type} [Fintype I] (f : I ↪ Rect L)
    (hz : ∀ i, (∑ x, u (f i) x) = 0 ∧ quad (Matrix.of (rectLap true L)) (u (f i)) ≤ dBoxEig L (f i))
    (hr : exp r ≤ ∑ k : Fin p → I, credit p C d t (V (rectBox L))
      (∑ i, t * dBoxEig L (f (k i))) (symWeight k)) :
    Earn (rectBox L) t p r := by
  let G := rectBox L
  have hn : 0 < V (rectBox L) := (Fintype.card_pos (α := Rect L)).trans_eq (card_X (rectBox L))
  let F := fun k : Fin p → I => f ∘ k
  let v : (Fin p → I) → HSec (rectBox L) p → ℝ := fun k => spinTrial u (F k)
  choose w hw herr he using fun k => project_spin hp hn u (F k) (fun i => (hz (k i)).1) hc hb
  refine earn_tangent w (fun k => ∑ i, t * dBoxEig L (f (k i))) (fun i => (hw i).1)
    (proj_frame hp v w hw ?_) ?_
  · intro z
    change (∑ k, (∑ A, spinTrial u (F k) A * z A)^2) ≤ ∑ A, z A * z A
    erw [← spinTrial_frame u hu z]
    have hinj : Function.Injective F := fun _ _ h => funext fun i => f.injective (congrFun h i)
    rw [← sum_image hinj.injOn (s := univ) (f := fun k => (∑ A, spinTrial u k A * z A)^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  apply hr.trans
  refine sum_le_sum fun k _ => ?_
  let a := ∑ i, t*dBoxEig L (f (k i))
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg ht (dBoxEig_nonneg _ _)
  have he0 : hardCoreForm (rectLap true L) (v k) ≤
      (∑ i, dBoxEig L (f (k i))) * symWeight k := by
    apply (restrictSym_energy _ (rectLap_wall_nonneg true L) (rectLap_symm true L)
      (rectLap_offdiag true L) _ (symTrial_symm u (F k))).trans
    erw [sym_energy u hu (Matrix.of (rectLap true L)) (rectLap_symm true L) (F k),show symWeight (F k) =
      symWeight k from symWeight_map f k]
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => (hz (k i)).2) (symWeight_nonneg _)
  have hm : symWeight k - cutLoss p C / V G ≤ mass (w k) := by
    have hbb : ∀ i x, |u i x| ≤ √(C / (Fintype.card (Rect L):ℝ)) := by
      rw [show Fintype.card (Rect L) = V (rectBox L) from card_X (rectBox L)]
      exact hb
    have h := spinTrial_mass u hu C hc hbb (F k)
    rw [show symWeight (F k) = symWeight k from symWeight_map f k,
      show Fintype.card (Rect L) = V G from card_X G] at h
    change _ ≤ mass (v k) at h
    have hh : mass (w k) + mass (v k - w k) = mass (v k) := proj_norm (hw k)
    have hq : mass (v k-w k) ≤ projConst p C / V G := herr k
    rw [cutLoss,add_div]
    linarith
  erw [credit,← rect_boundary_eq L,← hardCoreForm_rect true L p (w k)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply sub_le_sub (mul_le_mul_of_nonneg_left hm (add_nonneg zero_le_one ha))
  apply le_trans (mul_le_mul_of_nonneg_left (wall_bound (v k) (w k) hd (he k)) ht)
  have hq : mass (v k-w k) ≤ projConst p C / V (rectBox L) := herr k
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left he0 (by positivity : 0 ≤ 1+d))
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (1+1/d)*(3*p:ℝ)))) ht)
  rw [← mul_sum]
  exact le_of_eq (by ring)
end TrialBounds

section Packing
open BoxCut
variable {G L : Board} {p : ℕ} {t r : ℝ}
lemma pad_embed (ht : 0 ≤ t) {φ : X L → X G}
    (hi : Function.Injective φ) (hf : Fits L G p φ) (h : Earn L t p r) : Earn G t p r := by
  let S := Set.range φ
  let Y := ↥(Sᶜ : Set (X G))
  let B : Board := ⟨Y,inferInstance,inferInstance,Fintype.card Y,rfl,fun e => e.1⟩
  let e : X L ⊕ X B ≃ X G :=
    (Equiv.sumCongr (Equiv.ofInjective φ hi) (Equiv.refl Y)).trans (Equiv.Set.sumCompl S)
  have h' : Fits B G 0 (fun x => e (.inr x)) := ⟨fun _ => Or.inl rfl,Or.inl rfl⟩
  simpa using earn_join ht e hf h' h (vacuum B t)

lemma last_site {n : ℕ} (x : Fin n) (h : x = nextSite x) : x.val+1 = n := by
  by_cases hx : x.val+1 < n
  · rw [nextSite,dite_eq_left hx] at h
    have he : x.val = x.val + 1 := congrArg Fin.val h
    omega
  omega

lemma piece_fits {A : Shape} {i : Fin 3} {s k : ℕ} (h : s+k ≤ A i) (p : ℕ) :
    Fits (rectBox (Function.update A i k)) (rectBox A) p (piece h) := by
  refine ⟨piece_retains h,Or.inr ?_⟩
  intro x j hx
  have hj : (x j).val+1 = Function.update A i k j := last_site (x j)
    (by
          have h1 := congrFun hx j
          change x j = Function.update x j (nextSite (x j)) j at h1
          erw [Function.update_self] at h1
          exact h1)
  change Function.update (piece h x) j (nextSite (piece h x j)) = _ ∨ _
  by_cases he : (piece h x j).val + 1 < A j
  · right
    rintro ⟨y,hy⟩
    have hh : (piece h y j).val = (piece h x j).val + 1 := by
      have hh := congrArg Fin.val (congrFun hy j)
      change (piece h y j).val = ((Function.update (piece h x) j (nextSite (piece h x j))) j).val at hh
      erw [Function.update_self,nextSite,dite_eq_left he] at hh
      exact hh
    change offset i s j + (y j).val = offset i s j + (x j).val + 1 at hh
    have := (y j).isLt
    omega
  · left
    erw [nextSite,dite_eq_right he,Function.update_eq_self]

lemma torus_fit (l n : ℕ) (hn : n < l+3) :
    ∃ φ : X (rectBox (fun _ => n)) → X (torus l), Function.Injective φ ∧
      ∀ p, Fits (rectBox (fun _ => n)) (torus l) p φ := by
  let φ : X (rectBox (fun _ => n)) → X (torus l) := fun x i => ((x i).val : ZMod (l+3))
  have hval (x i) : (φ x i).val = (x i).val := ZMod.val_natCast_of_lt ((x i).isLt.trans hn)
  refine ⟨φ,?_,fun p => ⟨?_,Or.inr ?_⟩⟩
  · intro x y h
    funext i
    exact Fin.ext (by rw [← hval,← hval,h])
  · rintro ⟨x,i⟩
    change (Fin 3 → Fin n) at x
    change x = Function.update x i (nextSite (x i)) ∨
      φ (Function.update x i (nextSite (x i))) = tip (l := torus l) (φ x,i)
    by_cases h : (x i).val+1 < n
    · right
      funext j
      change ((((Function.update x i (nextSite (x i))) j).val : ℕ) : ZMod (l+3)) =
        ((x j).val : ZMod (l+3)) + if j = i then 1 else 0
      by_cases e : j = i
      · subst j
        rw [Function.update_self,nextSite,dite_eq_left h,ite_eq_left rfl]
        exact Nat.cast_add_one _
      rw [Function.update_of_ne e,ite_eq_right e,add_zero]
    left
    rw [nextSite,dite_eq_right h,Function.update_eq_self]
  · intro x i hx
    right
    change (Fin 3 → Fin n) at x
    change x = Function.update x i (nextSite (x i)) at hx
    have hi : (x i).val + 1 = n := last_site (x i)
      (by simpa only [Function.update_self] using congrFun hx i)
    rintro ⟨y,hy⟩
    have he : φ y i = (n : ZMod (l+3)) := by
      rw [hy]
      change φ x i + (if i=i then 1 else 0) = _
      simp [φ,← Nat.cast_add_one,hi]
    have he' := congrArg ZMod.val he
    rw [hval,ZMod.val_natCast_of_lt hn] at he'
    exact (y i).isLt.ne he'

lemma earn_mono {a b : ℝ} (h : Earn G t p a) (hab : b ≤ a) : Earn G t p b := by
  obtain ⟨I,i,f,c,hf,hb,he,hr⟩ := h
  exact ⟨I,i,f,c,hf,hb,he,(exp_le_exp.mpr hab).trans hr⟩

def Pack (t u v D : ℝ) (a b k : ℕ) (L : Shape) :=
  ∀ p : ℕ, k*a ≤ p → p ≤ k*b →
  ∀ d : ℝ, (if p=k*a ∨ p=k*b then 0 else D) ≤ d →
    Earn (rectBox L) t p (k*u+v*p-d)

variable {u v D : ℝ} {a b k j : ℕ}

lemma pack_join (ht : 0 ≤ t) (hd : 0 ≤ D) (hab : a ≤ b)
    {A : Shape} {i : Fin 3} {x y : ℕ} (h : x+y=A i)
    (hx : Pack t u v D a b k (Function.update A i x))
    (hy : Pack t u v D a b j (Function.update A i y)) :
    Pack t u v D a b (k+j) A := by
  intro n hn hn' d hD
  rw [add_mul] at hn hn' hD
  rw [add_mul] at hD
  have hk := Nat.mul_le_mul_left k hab
  have hj := Nat.mul_le_mul_left j hab
  have split : ∃ p q, p+q=n ∧ k*a ≤ p ∧ p ≤ k*b ∧ j*a ≤ q ∧ q ≤ j*b ∧
      ((if p=k*a ∨ p=k*b then 0 else D) + (if q=j*a ∨ q=j*b then 0 else D) ≤ d) := by
    by_cases he : n ≤ k*b+j*a
    · refine ⟨n-j*a,j*a,by omega,by omega,by omega,le_rfl,hj,?_⟩
      simp only [true_or,↓reduceIte,add_zero]
      split_ifs at * <;> first | omega | linarith
    · refine ⟨k*b,n-k*b,by omega,hk,le_rfl,by omega,by omega,?_⟩
      simp only [or_true,↓reduceIte,zero_add]
      split_ifs at * <;> omega
  obtain ⟨p,q,rfl,hp,hp',hq,hq',he⟩ := split
  apply earn_mono (earn_join ht (rectSum h)
    (piece_fits (show 0+x ≤ A i by omega) p) (piece_fits h.le q)
    (hx p hp hp' _ le_rfl) (hy q hq hq' _ le_rfl))
  push_cast
  linarith

lemma pack_repeat (ht : 0 ≤ t) (hd : 0 ≤ D) (hab : a ≤ b)
    (A : Shape) (i : Fin 3) (m : ℕ)
    (h : Pack t u v D a b k (Function.update A i m)) (z : ℕ) (hz : 0 < z) :
    Pack t u v D a b (z*k) (Function.update A i (z*m)) := by
  induction z with
  | zero => omega
  | succ z ih =>
    by_cases h0 : z = 0
    · simpa [h0] using h
    rw [Nat.succ_mul,Nat.succ_mul]
    apply pack_join (i := i) (x := z*m) (y := m) ht hd hab (by simp)
    · simpa using ih (by omega)
    · simpa using h

lemma pack_cube (ht : 0 ≤ t) (hd : 0 ≤ D) (hab : a ≤ b) (m z : ℕ) (hz : 0 < z)
    (h : Pack t u v D a b 1 (fun _ => m)) :
    Pack t u v D a b (z^3) (fun _ => z*m) := by
  have h1 : Pack t u v D a b (z*1) (rect (z*m) m m) := by
    have he (n) : Function.update (rect m m m) 0 n = rect n m m := by
      funext i; fin_cases i <;> simp [rect]
    have e : rect m m m = fun _ => m := by funext i; fin_cases i <;> rfl
    rw [← he]
    exact pack_repeat ht hd hab _ _ m (by rw [he,e];exact h) z hz
  have h2 : Pack t u v D a b (z*(z*1)) (rect (z*m) (z*m) m) := by
    have he (n) : Function.update (rect (z*m) m m) 1 n = rect (z*m) n m := by
      funext i; fin_cases i <;> simp [rect]
    rw [← he]
    exact pack_repeat ht hd hab _ _ m (by rw [he];exact h1) z hz
  have he (n) : Function.update (rect (z*m) (z*m) m) 2 n = rect (z*m) (z*m) n := by
    funext i; fin_cases i <;> simp [rect]
  have e : rect (z*m) (z*m) (z*m) = fun _ => z*m := by funext i; fin_cases i <;> rfl
  rw [← e,← he,show z^3=z*(z*(z*1)) by ring]
  exact pack_repeat ht hd hab _ _ m (by rw [he];exact h2) z hz
end Packing

def baseline : Freq3 := (0,0,0)
def modeCost (F : ℝ) (n : Freq3) := spacing 1 F * waveSq true n
def bose (s : Finset Freq3) (F : ℝ) (p : ℕ) :=
  ∑ k : Fin p → s, wordWeight k * exp (∑ i, -modeCost F (k i).val)
def Available (F : ℝ) (p : ℕ) (r : ℝ) :=
  ∃ s : Finset Freq3, baseline ∉ s ∧ exp r < bose s F p

lemma cred_limit (p : ℕ) (C w : ℝ) {a N t : ℕ → ℝ} {b : ℝ}
    (hn : Tendsto N atTop atTop) (ht : Tendsto (fun l => t l/N l) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun l => credit p C √(t l/N l) (t l) (N l) (a l) w) atTop
      (𝓝 (w*exp (-b))) := by
  have hd := ht.sqrt
  rw [sqrt_zero] at hd
  have he : Tendsto (fun l => (1+1/√(t l/N l))*(t l/N l)) atTop (𝓝 0) := by
    have he := ht.add hd
    rw [add_zero] at he
    refine he.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with l hl
    rw [add_mul,one_mul,one_div,inv_mul_eq_div,Real.div_sqrt]
  have hc : Tendsto (fun l => cutLoss p C / N l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have h := (((((tendsto_const_nhds (x := (1:ℝ))).add ha).mul
    ((tendsto_const_nhds (x := w)).sub hc))).sub
    (((((tendsto_const_nhds (x := (1:ℝ))).add hd).mul ha).mul_const w).add
      (he.mul_const ((3*(p:ℝ))*projConst p C)))).mul ha.neg.exp
  simp only [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  · funext l; unfold credit; ring
  · congr 1; ring

def sizeC (s : Finset Freq3) : ℝ := (2^s.card:ℝ)^2 * 8

lemma choose_rot (L : Fin 3 → ℕ) (hl : ∀ i, 0 < L i)
    {s : Finset Freq3} (hs : baseline ∉ s)
    (hf : ∀ n : s, ∀ i, freqIndex n.val i < L i) :
    ∃ u : Rect L → Rect L → ℝ,
    (∀ i j, ∑ x, u i x * u j x = if i = j then 1 else 0) ∧
    (∀ i x, |u i x| ≤ √(sizeC s / (V (rectBox L):ℝ))) ∧
    ∀ i, (∑ x, u (embedModes s L hf i) x) = 0 ∧
      quad (Matrix.of (rectLap true L)) (u (embedModes s L hf i)) ≤
        dBoxEig L (embedModes s L hf i) := by
  let r : Rect L := fun i => ⟨0,hl i⟩
  let f := embedModes s L hf
  have hr : r ∉ univ.image f := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    have he : i.val = baseline := by
      apply freqIndex_injective
      funext j
      have hj : freqIndex i.val j = 0 := congrArg Fin.val (congrFun hi j)
      rw [hj]
      fin_cases j <;> rfl
    exact hs (he ▸ i.property)
  have he (i) : (Matrix.of (rectLap true L)) *ᵥ dBoxMode L i =
      dBoxEig L i • dBoxMode L i := funext (dBoxMode_eigen L i)
  have hH : (Matrix.of (rectLap true L)).IsSymm := by
    ext i j
    exact rectLap_symm true L j i
  have hle (i : Rect L) (_ : i ∈ univ.image f) : dBoxEig L r ≤ dBoxEig L i :=
    sum_le_sum fun j _ => (dEig_mono _).monotone (show r j ≤ i j from Nat.zero_le _)
  obtain ⟨u,hu,hz,_,_,hb⟩ := rotate_family _ hH _ _ (dBoxMode_orth L) he _ (sqrt_nonneg _)
    (dBoxMode_bound L) r _ hr hle
  refine ⟨u,hu,?_,fun i => hz (f i) (mem_image_of_mem _ (mem_univ i))⟩
  intro i x
  refine (hb i x).trans_eq ?_
  rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_coe,sizeC,
    show Fintype.card (Rect L) = V (rectBox L) from card_X (rectBox L),
    mul_div_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

lemma box_available {β : ℕ → ℝ} {m : ℕ → ℕ} {F r : ℝ} {p : ℕ}
    (hp : ∀ l, 0 < β l) (hβ : Tendsto β atTop atTop)
    (hm : Tendsto m atTop atTop) (hF : 0 < F)
    (hr : Tendsto (fun l => (m l:ℝ)/√(β l)) atTop (𝓝 F))
    (h : Available F p r) :
    ∀ᶠ l in atTop, Earn (rectBox (fun _ => m l)) (β l) p r := by
  obtain ⟨s,hs,he⟩ := h
  let L := fun l (_ : Fin 3) => m l
  let N := fun l => (V (rectBox (L l)):ℝ)
  have hL (i) : Tendsto (fun l => L l i) atTop atTop := hm
  have hv : Tendsto (fun l => V (rectBox (L l))) atTop atTop := by
    simpa only [show ∀ l, Fintype.card (Rect (L l)) = V (rectBox (L l)) from
      fun l => card_X (rectBox (L l))] using rect_volume_tendsto hL
  have hn : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hv
  have ht : Tendsto (fun l => β l / N l) atTop (𝓝 0) := by
    have h0 := ((hr.pow 2).inv₀ (by positivity)).div_atTop (tendsto_natCast_atTop_atTop.comp hm)
    refine h0.congr fun l => ?_
    have eq : N l = (m l:ℝ)^3 := by simp [N,V,rectBox,L]
    simp only [Function.comp_apply]
    rw [eq,div_pow,sq_sqrt (hp l).le,inv_div]
    ring
  have hR (i) : Tendsto (fun l => ((L l i:ℝ)+1)/√(β l)) atTop (𝓝 F) := by
    have h0 : Tendsto (fun l => 1/√(β l)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hβ)
    simpa only [← add_div,add_zero] using hr.add h0
  have hs' : Tendsto (fun l => ∑ k : Fin p → s, credit p (sizeC s) √(β l/N l)
      (β l) (N l) (∑ i, finiteCost (L l) (β l) (k i).val) (symWeight k)) atTop
      (𝓝 (bose s F p)) := by
    unfold bose
    simp only [sum_neg_distrib]
    refine tendsto_finsetSum _ fun k _ => ?_
    exact cred_limit p (sizeC s) (symWeight k) hn ht (tendsto_finsetSum _ fun i _ =>
      finiteCost_tendsto hF hp hL hR (k i).val)
  have hf : ∀ᶠ l in atTop, ∀ n : s, ∀ i, freqIndex n.val i < L l i :=
    eventually_all.mpr fun n => eventually_all.mpr fun i => hm.eventually (eventually_gt_atTop _)
  filter_upwards [hs'.eventually_const_lt he,hf,hm.eventually (eventually_gt_atTop 0),
    hv.eventually (eventually_ge_atTop (2*p)),hn.eventually (eventually_gt_atTop 0)]
    with l h1 h2 h3 h4 h5
  let _ : Nonempty (Rect (L l)) := ⟨fun i => ⟨0,h3⟩⟩
  obtain ⟨u,hu,hb,hz⟩ := choose_rot (L l) (fun _ => h3) hs h2
  refine local_credit (L l) p h4 (show 0 ≤ sizeC s by unfold sizeC; positivity)
    (sqrt_pos.mpr (div_pos (hp l) h5)) (hp l).le u hu hb _ hz ?_
  simp_rw [← finiteCost_embed]
  exact h1.le

def entropy (x : ℝ) := sInf {z : ℝ | ∃ b : ℝ, 0 ≤ b ∧ z = pressure b+b*x}

lemma entropy_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    entropy x ≤ pressure b + b*x := by
  refine csInf_le ⟨0,?_⟩ ⟨b,hb,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact add_nonneg (pressure_pos hz).le (mul_nonneg hz hx)

lemma entropy_zero : entropy 0 ≤ 0 := by
  have h0 : Tendsto (fun b : ℝ => exp (-b) * pressure 0) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (pressure 0)
  apply ge_of_tendsto h0
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  have h := entropy_le (le_refl 0) hb
  rw [mul_zero,add_zero] at h
  refine h.trans ?_
  rw [pressure_eq_series,pressure_eq_series,← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_moment hb (by norm_num) (by decide))
    ((summable_moment (le_refl 0) (by norm_num) (by decide)).mul_left _)
  unfold seriesMoment seriesWeight
  rw [← mul_assoc,← mul_div_assoc,neg_zero,zero_mul,exp_zero,mul_one]
  apply mul_le_mul_of_nonneg_right _ (by unfold freqIntegral; positivity)
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
    (by positivity)

lemma available_simple {F r : ℝ} (p : ℕ)
    (h : r < -(p:ℝ)*modeCost F (1,0,0)) : Available F p r := by
  let s : Finset Freq3 := {(1,0,0)}
  have h0 : baseline ∉ s := by simp [s,baseline]
  let n : s := ⟨(1,0,0),by simp [s]⟩
  let k := fun _ : Fin p => n
  have hw : wordWeight k = 1 := by
    have he (σ : Equiv.Perm (Fin p)) : k ∘ σ = k := rfl
    have hp : (p.factorial:ℝ) ≠ 0 := by positivity
    simp [wordWeight,he,Fintype.card_perm,hp]
  refine ⟨s,h0,lt_of_lt_of_le ?_ (single_le_sum (s := univ)
    (f := fun k : Fin p → s => wordWeight k * exp (∑ i, -modeCost F (k i).val))
    (fun j _ => mul_nonneg (wordWeight_nonneg _) (exp_pos _).le) (mem_univ k))⟩
  rw [hw,one_mul,exp_lt_exp]
  simpa [k,n] using h

lemma drop_occupancy {b F z : ℝ} (hb : 0 ≤ b) (hF : 0 < F)
    (hz : z < dirichletLogDrop b 1 F) :
    ∃ s : Finset Freq3, baseline ∉ s ∧ ∃ K, z < log (occupancyZ s K (modeExponent true b 1 F)) := by
  let f := modeLog true b 1 F
  have h : Tendsto (fun s : Finset Freq3 => ∑ n ∈ s, f n) atTop
      (𝓝 (dirichletLog b 1 F)) := (modeLog_hasSum true hb (by norm_num) hF).summable.hasSum
  rw [dirichletLogDrop_eq hb (by norm_num) hF] at hz
  obtain ⟨s,hs,hb'⟩ := ((h.eventually_const_lt (lt_sub_iff_add_lt.mp hz)).and
    (eventually_ge_atTop ({baseline} : Finset Freq3))).exists
  have hmem : baseline ∈ s := hb' (mem_singleton_self _)
  rw [← sum_erase_add _ _ hmem] at hs
  have hz' : z < ∑ n ∈ s.erase baseline, f n := lt_of_add_lt_add_right hs
  exact ⟨s.erase baseline,notMem_erase _ _,((log_occupancyZ_tendsto hb (by norm_num : (0:ℝ)<1)
    hF (s := s.erase baseline) (d := true) (by simp [omitMode])).eventually_const_lt hz').exists⟩

lemma tilt_one {b d F z : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hF : 0 < F)
    (hz : z + log (1-exp (-d))⁻¹ < dirichletLogDrop (b+d) 1 F) :
    ∃ p : ℕ, Available F p (z+b*p) := by
  obtain ⟨s,hs,K,hk⟩ := drop_occupancy (by positivity) hF hz
  rw [← exp_lt_exp,exp_log (occupancyZ_pos _ _ _),exp_add,
    exp_log (by have h := exp_lt_one_iff.mpr (neg_neg_of_pos hd); positivity)] at hk
  by_contra! hn
  let w := modeExponent true (b+d) 1 F
  let N := Fintype.card s * K
  apply hk.not_ge
  apply le_trans (occupancy_le_word_sum K (fun n : s => w n.val))
  have hg := hasSum_geometric_of_lt_one (exp_pos (-d)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have he := hg.summable.sum_le_tsum (range (N+1)) (fun i _ => pow_nonneg (exp_pos _).le i)
  rw [hg.tsum_eq] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos z).le)
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hh : bose s F p ≤ exp (z+b*p) := le_of_not_gt fun h => hn p ⟨s,hs,h⟩
  calc
    _ = bose s F p * exp (-(b+d)*p) := by
      rw [bose,sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_assoc,← exp_add]
      have hw (n : s) : w n.val = -modeCost F n.val + -(b+d) := by
        unfold w modeExponent modeCost; ring
      simp only [hw,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_comm (p:ℝ)]
    _ ≤ exp (z+b*p) * exp (-(b+d)*p) := mul_le_mul_of_nonneg_right hh (exp_pos _).le
    _ = _ := by rw [← exp_nat_mul,← exp_add,← exp_add]; congr 1; ring

lemma slope_event {x a d : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (ha : a + d*x < entropy x) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ F : ℝ in atTop, ∃ p : ℕ, Available F p (a*F^3 + b*((p:ℝ)-x*F^3)) := by
  have h := dirichletLogDrop_limit (add_nonneg hb hd.le) (by norm_num : (0:ℝ)<1)
  rw [one_rpow,one_mul] at h
  have h0 : Tendsto (fun F : ℝ => log (1-exp (-d))⁻¹ / F^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
  have h1 : a-b*x < pressure (b+d)-0 := by linarith [entropy_le hx (add_nonneg hb hd.le)]
  filter_upwards [(h.sub h0).eventually_const_lt h1,eventually_gt_atTop (0:ℝ)] with F hf hF
  rw [← sub_div,lt_div_iff₀ (by positivity : 0 < F^3)] at hf
  obtain ⟨p,hp⟩ := tilt_one (z := (a-b*x)*F^3) hb hd hF (by linarith)
  exact ⟨p,by convert hp using 1; ring⟩

lemma avail_mono {p : ℕ} {F r z : ℝ} (h : Available F p r) (hz : z ≤ r) :
    Available F p z := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,(exp_le_exp.mpr hz).trans_lt h⟩

/- Adjacent tilts bracket the prescribed density. One block absorbs rounding. -/
lemma cross_grid {F X A d : ℝ} (hx : 0 < X) (hne : ∀ p : ℕ, (p:ℝ) ≠ X)
    (hd : 0 < d) (hc : modeCost F (1,0,0) < d)
    (J : ℕ) (hj : A < J*d*X)
    (h : ∀ j : ℕ, j ≤ J → ∃ p : ℕ, Available F p (A+j*d*((p:ℝ)-X))) :
    ∃ (a b : ℕ) (v : ℝ), a < X ∧ X < b ∧
      Available F a (A-d*X + v*((a:ℝ)-X)) ∧ Available F b (A-d*X + v*((b:ℝ)-X)) := by
  let low := fun j : ℕ => ∃ p : ℕ, (p:ℝ)<X ∧ Available F p (A+j*d*((p:ℝ)-X))
  have hJ : low J := by
    refine ⟨0,by simpa,available_simple _ ?_⟩
    push_cast
    linarith
  have hl : ∃ j, low j := ⟨J,hJ⟩
  have hstep : ∀ j, j ≤ J → low j → (∀ i < j, ¬low i) →
      ∃ (a b : ℕ) (v : ℝ), a < X ∧ X < b ∧
      Available F a (A-d*X+v*((a:ℝ)-X)) ∧ Available F b (A-d*X+v*((b:ℝ)-X)) := by
    rintro j hj' ⟨a,ha,ha'⟩ hmin
    cases j with
    | zero =>
      obtain ⟨b,hb⟩ := exists_nat_gt (max X (A/(d-modeCost F (1,0,0))))
      obtain ⟨h1,h2⟩ := max_lt_iff.mp hb
      rw [div_lt_iff₀ (sub_pos.mpr hc)] at h2
      refine ⟨a,b,-d,ha,h1,avail_mono ha' ?_,available_simple _ ?_⟩
      · push_cast
        nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) a)]
      · linarith
    | succ i =>
      obtain ⟨b,hb⟩ := h i (by omega)
      have h1 : X < b := lt_of_le_of_ne (le_of_not_gt fun h => hmin i (by omega) ⟨b,h,hb⟩)
        (hne b).symm
      refine ⟨a,b,i*d,ha,h1,avail_mono ha' ?_,avail_mono hb ?_⟩
      · push_cast
        nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) a)]
      · linarith [mul_pos hd hx]
  exact hstep (Nat.find hl) (Nat.find_min' hl hJ) (Nat.find_spec hl) (fun _ hi => Nat.find_min hl hi)

lemma noninteger_scale {x : ℝ} (hx : 0 < x) (P : ℝ → Prop) (h : ∀ᶠ F in atTop, P F) :
    ∃ F, P F ∧ ∀ p : ℕ, (p:ℝ) ≠ x*F^3 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  obtain ⟨n,hn⟩ := exists_nat_gt (x * (max B 1)^3)
  let F := (((n:ℝ)+1/2)/x)^((3:ℝ)⁻¹)
  have he : F^3 = ((n:ℝ)+1/2)/x := by
    unfold F
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have he' : x * F^3 = n + 1/2 := by rw [he,mul_div_cancel₀ _ hx.ne']
  have hf : max B 1 ≤ F := by
    by_contra! hlt
    have hF : 0 ≤ F := by unfold F; positivity
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hlt.le 3) hx.le
    linarith
  refine ⟨F,hB _ ((le_max_left _ _).trans hf),fun p hp => ?_⟩
  rw [he'] at hp
  rcases le_or_gt p n with h|h
  · linarith [show (p:ℝ) ≤ n by exact_mod_cast h]
  · linarith [show (n:ℝ)+1 ≤ p by exact_mod_cast (Nat.succ_le_of_lt h)]

lemma endpoints {x a : ℝ} (hx : 0 < x) (ha : a < entropy x) :
    ∃ (F : ℝ) (p q : ℕ) (u v : ℝ), 0 < F ∧ p < x*F^3 ∧ x*F^3 < q ∧
      a < (1/F^3)*u + v*x ∧ Available F p (u+v*p) ∧ Available F q (u+v*q) := by
  let d := (entropy x-a)/(4*x)
  have hd : 0 < d := div_pos (sub_pos.mpr ha) (by positivity)
  let A := a + 2*d*x
  have hd' : d*x = (entropy x-a)/4 := by unfold d;field_simp
  have hA : A + d*x < entropy x := by unfold A; linarith
  obtain ⟨J,hj⟩ := exists_nat_gt (A/(d*x))
  rw [div_lt_iff₀ (by positivity)] at hj
  have hc : Tendsto (fun F : ℝ => modeCost F (1,0,0)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun F : ℝ => (1*π^2)/(2*F^2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
        (by norm_num : (0:ℝ) < 2))
    simpa [modeCost,spacing] using h0.mul_const (waveSq true (1,0,0))
  have hs : ∀ᶠ F in atTop, ∀ j : Fin (J+1),
      ∃ p : ℕ, Available F p (A*F^3 + (j.val:ℝ)*d*((p:ℝ)-x*F^3)) :=
    eventually_all.mpr fun j => slope_event hx.le hd hA (by positivity)
  obtain ⟨F,⟨hf,hc',hs'⟩,hne⟩ := noninteger_scale hx _
    ((eventually_gt_atTop (0:ℝ)).and ((hc.eventually_lt_const hd).and hs))
  obtain ⟨p,q,v,hp,hq,hp',hq'⟩ := cross_grid (by positivity) hne hd hc' J
    (show A*F^3 < _ by nlinarith only [mul_lt_mul_of_pos_right hj (pow_pos hf 3)])
    (fun j h => hs' ⟨j,by omega⟩)
  refine ⟨F,p,q,(A-d*x-v*x)*F^3,v,hf,hp,hq,?_,?_,?_⟩
  · rw [one_div,mul_left_comm (F^3)⁻¹,inv_mul_cancel₀ (by positivity : F^3 ≠ 0),mul_one]
    unfold A
    linarith
  · convert hp' using 1; ring
  · convert hq' using 1; ring

section Finish
open BoxCut Sizing

lemma choose_line {x y : ℝ} (hx : 0 ≤ x) (hy : y < entropy x) :
    ∃ (F : ℝ) (a b : ℕ) (u v : ℝ), 0 < F ∧ (a=0 ∨ a < x*F^3) ∧
      x*F^3 < b ∧ a ≤ b ∧ y < (1/F^3)*u + v*x ∧
      Available F a (u+v*a) ∧ Available F b (u+v*b) := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    have h := hy.trans_le entropy_zero
    refine ⟨1,0,1,y/2,-modeCost 1 (1,0,0),zero_lt_one,Or.inl rfl,by norm_num,
      by decide,by norm_num;linarith,available_simple _ ?_,available_simple _ ?_⟩ <;>
      push_cast <;> linarith
  obtain ⟨F,a,b,u,v,hF,ha,hb,hy',ha',hb'⟩ := endpoints hx hy
  exact ⟨F,a,b,u,v,hF,Or.inr ha,hb,by exact_mod_cast (ha.trans hb).le,hy',ha',hb'⟩

lemma line_pack {F u v : ℝ} {a b : ℕ} {β : ℕ → ℝ} {m : ℕ → ℕ}
    (hp : ∀ l, 0 < β l) (hβ : Tendsto β atTop atTop)
    (hm : Tendsto m atTop atTop) (hF : 0 < F)
    (hr : Tendsto (fun l => (m l:ℝ)/√(β l)) atTop (𝓝 F))
    (ha : Available F a (u+v*a)) (hb : Available F b (u+v*b)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ l in atTop, Pack (β l) u v D a b 1 (fun _ => m l) := by
  let C := modeCost F (1,0,0)
  let D := |u| + |v+C| * b + 1
  refine ⟨D,by unfold D; positivity,?_⟩
  have he : ∀ᶠ l in atTop, ∀ n : Fin (b+1),
      Earn (rectBox (fun _ => m l)) (β l) n.val (u+v*n.val-D) := by
    refine eventually_all.mpr fun n => box_available hp hβ hm hF hr (available_simple _ ?_)
    have hn : (n.val:ℝ) ≤ b := by exact_mod_cast (Nat.le_of_lt_succ n.isLt)
    have h1 := mul_le_mul (le_abs_self (v+C)) hn (by positivity) (abs_nonneg _)
    change _ < -(n.val:ℝ)*C
    unfold D
    linarith [le_abs_self u]
  filter_upwards [he,box_available hp hβ hm hF hr ha,box_available hp hβ hm hF hr hb]
    with l hl h1 h2 p _ hpb d hd
  simp only [one_mul] at hd hpb
  simp only [Nat.cast_one,one_mul]
  split at hd
  · rename_i h
    rcases h with rfl|rfl
    · exact earn_mono h1 (by linarith)
    · exact earn_mono h2 (by linarith)
  · exact earn_mono (hl ⟨p,by omega⟩) (sub_le_sub_left hd _)

def blocks (β : ℕ → ℝ) (F : ℝ) (l : ℕ) := q side β F l - 1

lemma block_ratio {β : ℕ → ℝ} {F : ℝ} (hp : ∀ l, 0 < β l)
    (hh : Tendsto (fun l => β l / R l^2) atTop (𝓝 0)) (hF : 0 < F) :
    Tendsto (fun l => ((blocks β F l ^ 3 : ℕ):ℝ) / Q β l) atTop (𝓝 (1/F^3)) := by
  have hR := side_ratio hp hh
  have h1 : Tendsto (fun l => 1 / ((side l : ℝ) / √(β l))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  have h := ((q_ratio hR hF).sub h1).pow 3
  rw [sub_zero,div_pow,one_pow] at h
  refine h.congr' ?_
  filter_upwards [(q_tendsto hR hF).eventually (eventually_ge_atTop 1)] with l hl
  rw [← sub_div,div_pow,Q_cube hp,blocks,Nat.cast_pow,Nat.cast_sub hl,Nat.cast_one,
    show R l = (side l:ℝ) by simp [side,R]]

lemma fixed_lower {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l^2) atTop (𝓝 0))
    {p : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) (hcap : ∀ l, 2*p l ≤ V (torus l))
    (hlim : Tendsto (fun l => (p l:ℝ)/Q β l) atTop (𝓝 x))
    (y : ℝ) (hy : y < entropy x) :
    ∀ᶠ l in atTop, y < log (W (torus l) (β l) (p l))/Q β l := by
  obtain ⟨F,a,b,u,v,hF,ha,hb,hab,hline,ha',hb'⟩ := choose_line hx hy
  have hR := side_ratio hp hh
  have hm := m_tendsto hβ hR hF
  have hr := m_ratio hβ hR hF
  obtain ⟨D,hd,hpack⟩ := line_pack hp hβ hm hF hr ha' hb'
  have hq := block_ratio hp hh hF
  let k := fun l => blocks β F l ^ 3
  have hL : ∀ᶠ l in atTop, k l * a ≤ p l := by
    rcases ha with rfl|ha
    · simp
    have h : (1/F^3)*a < x := by
      rw [one_div,inv_mul_eq_div,div_lt_iff₀ (by positivity)]
      exact ha
    filter_upwards [(hq.mul_const (a:ℝ)).eventually_lt hlim h] with l hl
    rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (Q_pos hp l)] at hl
    exact_mod_cast hl.le
  have hU : ∀ᶠ l in atTop, p l ≤ k l * b := by
    have h : x < (1/F^3)*b := by
      rw [one_div,inv_mul_eq_div,lt_div_iff₀ (by positivity)]
      exact hb
    filter_upwards [hlim.eventually_lt (hq.mul_const (b:ℝ)) h] with l hl
    rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (Q_pos hp l)] at hl
    exact_mod_cast hl.le
  have h0 : Tendsto (fun l => D / Q β l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Q_tendsto hp hh)
  have ht := ((hq.mul_const u).add (hlim.const_mul v)).sub h0
  rw [sub_zero] at ht
  filter_upwards [hL,hU,hpack,ht.eventually_const_lt hline,
    hm.eventually (eventually_gt_atTop 0),(q_tendsto hR hF).eventually (eventually_gt_atTop 1)]
    with l hl hu he hl' hm' hq'
  have hz : 0 < blocks β F l := by unfold blocks;omega
  have hsmall : blocks β F l * m side β F l < l+3 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show blocks β F l < q side β F l by
      unfold blocks;omega) hm') (q_mul_m_le side β F l)
  obtain ⟨φ,hi,hfit⟩ := torus_fit l _ hsmall
  have hE := pack_cube (hp l).le hd hab _ _ hz he (p l) hl hu D (by split <;> first | exact hd | exact le_rfl)
  have hW := earn_W (hp l).le (torus_wall l) (hcap l) (pad_embed (hp l).le hi (hfit _) hE)
  refine lt_of_lt_of_le hl' ?_
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hW (Q_pos hp l).le)

lemma fixed_term {G : Board} {p : ℕ} (hc : 2*p ≤ V G) (t b : ℝ) :
    exp (-b*p) * W G t p ≤ topZ G t b := by
  have hm : p ∈ Finset.range (V G / 2 + 1) := Finset.mem_range.mpr (by omega)
  have hn (q : ℕ) (hq : q ∈ Finset.range (V G / 2 + 1)) :
      0 ≤ exp (-b*(q:ℝ)) * W G t q := by
    rw [Finset.mem_range] at hq
    have hq' : 2*q ≤ V G := by omega
    exact mul_nonneg (exp_pos _).le (W_pos hq' t).le
  exact Finset.single_le_sum (f := fun q : ℕ => exp (-b*(q:ℝ)) * W G t q) hn hm

theorem canonical_limit {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l^2) atTop (𝓝 0))
    (p : ℕ → ℕ) (x : ℝ) (hx : 0 ≤ x) (hcap : ∀ l, 2*p l ≤ V (torus l))
    (hlim : Tendsto (fun l => (p l:ℝ)/Q β l) atTop (𝓝 x)) :
    Tendsto (fun l => log (W (torus l) (β l) (p l))/Q β l) atTop (𝓝 (entropy x)) := by
  refine tendsto_order.mpr ⟨fixed_lower hp hβ hh hx hcap hlim,?_⟩
  intro y hy
  unfold entropy at hy
  obtain ⟨_,⟨b,hb,rfl⟩,hby⟩ := exists_lt_of_csInf_lt
    (s := {z : ℝ | ∃ b : ℝ, 0 ≤ b ∧ z = pressure b+b*x})
    ⟨pressure 0+0*x,0,le_rfl,rfl⟩ hy
  have ht := (pressure_limits_of_bounds hp hh (upper_pressure hp hβ hh) (lower_pressure hp hβ hh)).1 b hb
  filter_upwards [(ht.add (hlim.const_mul b)).eventually_lt_const hby] with l hl
  have he := fixed_term (hcap l) (β l) b
  have hw := W_pos (hcap l) (β l)
  have h := log_le_log (mul_pos (exp_pos _) hw) he
  rw [log_mul (exp_pos _).ne' hw.ne',log_exp] at h
  refine lt_of_le_of_lt ?_ hl
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Q_pos hp l).le

end Finish

end
end Conjectures.EdgePublic.FerroSingleDeficitEntropy
