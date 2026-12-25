import Mathlib
import Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination

noncomputable section
open Finset SunD
namespace SunLow

abbrev Plane := ℝ × ℝ
def Supported (W : Plane → ℝ) : Prop := ∀ u, W u ≠ 0 →
  (1:ℝ)/10 < u.1 ∧ u.1 < (1:ℝ)/5 ∧ (1:ℝ)/10 < u.2 ∧ u.2 < (1:ℝ)/5

lemma supported_compact {W : Plane → ℝ} (hs : Supported W) : HasCompactSupport W := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=((0,0):Plane)) (b:=((1,1):Plane))) ?_
  intro x hx
  obtain ⟨h1,h2,h3,h4⟩ := hs x hx
  change (0 ≤ x.1 ∧ 0 ≤ x.2) ∧ x.1 ≤ 1 ∧ x.2 ≤ 1
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma shift_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Plane → V) (hf : Differentiable ℝ f) (M : ℝ)
    (hm : ∀ y, ‖fderiv ℝ f y‖ ≤ M) (x h : Plane) :
    ‖f (x+h) - f x‖ ≤ M * ‖h‖ := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=f)
    (fun t _ => hf t) (fun t _ => hm t) (convex_univ : Convex ℝ (Set.univ : Set Plane))
    (Set.mem_univ x) (Set.mem_univ (x+h))
  rwa [add_sub_cancel_left] at h1

lemma second_deriv {W : Plane → ℝ} (hd : Differentiable ℝ W)
    (hd' : Differentiable ℝ (fderiv ℝ W)) (M : ℝ)
    (hm : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ M) (x h : Plane) :
    ‖(W (x+h+h) - W (x+h)) - (W (x+h) - W x)‖ ≤ M * ‖h‖^2 := by
  have hv : Differentiable ℝ (fun y => W (y+h)) :=
    hd.comp (differentiable_id.add_const h)
  have hv' : Differentiable ℝ (fun y => W (y+h) - W y) := hv.sub hd
  rw [sq, ← mul_assoc]
  refine shift_bound (fun y => W (y+h) - W y) hv' _ ?_ x h
  intro y
  change ‖fderiv ℝ ((fun y => W (y+h)) - W) y‖ ≤ _
  rw [fderiv_sub (hv y) (hd y),fderiv_comp_add_right]
  exact shift_bound (fderiv ℝ W) hd' M hm y h

lemma derivative_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : E → F}
    (hc : HasCompactSupport W) (hw : ContDiff ℝ 1 W) :
    ∃ C, ∀ y, ‖fderiv ℝ W y‖ ≤ C :=
  (hc.fderiv ℝ).exists_bound_of_continuous (hw.continuous_fderiv one_ne_zero)

set_option maxHeartbeats 800000 in
lemma second {W : Plane → ℝ} (hw : ContDiff ℝ ⊤ W) (hs : Supported W) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, ‖W x‖ ≤ M) ∧ ∀ x h : Plane,
      ‖(W (x+h+h) - W (x+h)) - (W (x+h) - W x)‖ ≤ M * ‖h‖^2 := by
  have hc := supported_compact hs
  have hd' : ContDiff ℝ 1 (fderiv ℝ W) := hw.fderiv_right le_top
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hw.continuous
  obtain ⟨C,hC⟩ := derivative_bound (hc.fderiv ℝ) hd'
  refine ⟨max 1 (max B C), zero_lt_one.trans_le (le_max_left _ _),fun x =>
    (hB x).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  exact second_deriv (hw.differentiable (by simp)) (hd'.differentiable one_ne_zero) _
    (fun x => (hC x).trans ((le_max_right _ _).trans (le_max_right _ _)))

def diff (f : ℕ → ℂ) (i : ℕ) := f (i+L) - f i

lemma shift_sum {P : ℕ} (f : ℕ → ℂ) (x : ℂ)
    (h0 : ∀ i < L, f i = 0) (hP : ∀ i, P ≤ i → f i = 0) :
    (1-x^L) * ∑ i ∈ range P, f i * x^i =
      x^L * ∑ i ∈ range P, diff f i * x^i := by
  let g := fun i => f i * x^i
  have h1 : ∑ i ∈ range (P+L), g i = ∑ i ∈ range P, g i := by
    rw [sum_range_add, sum_eq_zero (s:=range L)
      (f:=fun i => g (P+i)) (by intro i _;simp [g,hP _ (Nat.le_add_right P i)]),add_zero]
  have h2 : ∑ i ∈ range L, g i = 0 :=
    sum_eq_zero fun i hi => by simp [g,h0 i (mem_range.mp hi)]
  rw [Nat.add_comm P L,sum_range_add,h2,zero_add] at h1
  have h3 : x^L * ∑ i ∈ range P, f (i+L) * x^i = ∑ i ∈ range P, g i := by
    rw [← h1,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    rw [pow_add,Nat.add_comm L i]
    ring
  simp only [diff,sub_mul,sum_sub_distrib,mul_sub,h3,one_mul,g]

lemma second_sum {P : ℕ} (f : ℕ → ℂ) {x : ℂ} (hx : ‖x‖ = 1) {M : ℝ}
    (h0 : ∀ i < 2*L, f i = 0) (hP : ∀ i, P ≤ i → f i = 0)
    (h : ∀ i, ‖diff (diff f) i‖ ≤ M) :
    ‖1-x^L‖^2 * ‖∑ i ∈ range P, f i * x^i‖ ≤ (P:ℝ) * M := by
  have h1 := shift_sum (P:=P) f x (fun i hi => h0 i (by omega)) hP
  have h2 := shift_sum (P:=P) (diff f) x
    (fun i hi => by rw [diff,h0 (i+L) (by omega),h0 i (by omega),sub_zero])
    (fun i hi => by rw [diff,hP _ (by omega),hP _ hi,sub_zero])
  have he : (1-x^L)^2 * (∑ i ∈ range P, f i * x^i) =
      (x^L)^2 * ∑ i ∈ range P, diff (diff f) i * x^i := by
    rw [sq,mul_assoc,h1,mul_left_comm,h2,sq,mul_assoc]
  rw [← norm_pow, ← norm_mul, he,norm_mul,norm_pow,norm_pow,hx,one_pow,one_pow,one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range P, M := sum_le_sum fun i _ => by simpa [norm_mul,hx] using h i
    _ = _ := by simp

def seg (P a : ℕ) := (Icc (P/10) (P/5)).filter (fun i => i % L = a)

def box (P a b : ℕ) := seg P a ×ˢ seg P b

lemma box_eq (P a b : ℕ) : box P a b =
    (Icc (P/10) (P/5) ×ˢ Icc (P/10) (P/5)).filter
      (fun z => z.1 % L = a ∧ z.2 % L = b) := by
  ext z
  simp only [box,seg,mem_product,mem_filter]
  tauto

lemma seg_sub {P : ℕ} (hp : 0 < P) (a : ℕ) : seg P a ⊆ range P := by
  intro i hi
  have := (mem_Icc.mp (mem_filter.mp hi).1).2
  exact mem_range.mpr (by omega)

def sample (W : Plane → ℝ) (P : ℕ) (z : Pt) : ℝ := W ((z.1:ℝ)/P,(z.2:ℝ)/P)

def transform (B : Finset Pt) (w : Pt → ℝ) (x y : ℂ) : ℂ :=
  ∑ z ∈ B, (w z:ℂ) * (x^z.1 * y^z.2)

def costW (M : ℝ) := 4 * ((20:ℝ)*L)^2 * M

set_option maxHeartbeats 700000 in
lemma row {W : Plane → ℝ} {M : ℝ} (hm : 0 < M) (h0 : ∀ x, ‖W x‖ ≤ M)
    (h1 : ∀ x h : Plane, ‖(W (x+h+h) - W (x+h)) - (W (x+h) - W x)‖ ≤ M * ‖h‖^2)
    (hs : Supported W) {P : ℕ} (hp : 0 < P) (a j : ℕ) {x : ℂ} (hx : ‖x‖ = 1) :
    ‖1-x^L‖^2 * ‖∑ i ∈ seg P a, (sample W P (i,j):ℂ) * x^i‖ ≤
      costW M / P := by
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have hL : 0 < L := by decide
  by_cases hB : 20*L ≤ P
  · let f := fun i : ℕ => if i % L = a then (sample W P (i,j):ℂ) else 0
    have hf (i : ℕ) (hi : f i ≠ 0) :
        (P:ℝ)/10 < i ∧ (i:ℝ) < (P:ℝ)/5 := by
      have he : W ((i:ℝ)/P,(j:ℝ)/P) ≠ 0 := by
        intro hz
        exact hi (by simp [f,sample,hz])
      obtain ⟨h,h',_⟩ := hs _ he
      dsimp at h h'
      rw [lt_div_iff₀ hp'] at h
      rw [div_lt_iff₀ hp'] at h'
      constructor <;> linarith
    have hleft (i : ℕ) (hi : i < 2*L) : f i = 0 := by
      by_contra he
      have h : (10:ℝ)*i ≤ P := by exact_mod_cast (show 10*i ≤ P by omega)
      linarith [(hf i he).1]
    have hright (i : ℕ) (hi : P ≤ i) : f i = 0 := by
      by_contra he
      have h : (P:ℝ) ≤ i := by exact_mod_cast hi
      linarith [(hf i he).2]
    have he : (∑ i ∈ seg P a, (sample W P (i,j):ℂ) * x^i) =
        ∑ i ∈ range P, f i * x^i := by
      refine (sum_congr rfl (g:=fun i => f i * x^i) ?_).trans
        (sum_subset (seg_sub hp a) ?_)
      · intro i hi
        simp only [f,ite_eq_left (mem_filter.mp hi).2]
      · intro i _ hnot
        suffices h : f i = 0 by rw [h,zero_mul]
        by_contra hn
        have hrs : i % L = a := by by_contra hc;exact hn (by simp [f,hc])
        obtain ⟨hi1,hi2⟩ := hf i hn
        have h3 : P < 10*i := by exact_mod_cast (show (P:ℝ) < 10*i by linarith)
        have h4 : 5*i < P := by exact_mod_cast (show (5:ℝ)*i < P by linarith)
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hrs⟩)
    rw [he]
    refine (second_sum f hx hleft hright (M:=M*((L:ℝ)/P)^2) ?_).trans ?_
    · intro i
      simp only [diff,f,Nat.add_mod_right]
      split
      · have h := h1 ((i:ℝ)/P,(j:ℝ)/P) ((L:ℝ)/P,0)
        simp only [sample,← Complex.ofReal_sub, Complex.norm_real, Nat.cast_add,add_div]
        simpa [Prod.mk_add_mk,max_eq_left (by positivity : (0:ℝ) ≤ (L:ℝ)/P),Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (L:ℝ)/P)] using h
      · simp; positivity
    · unfold costW
      field_simp
      nlinarith
  · have he : ‖1-x^L‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_pow,hx,one_pow];norm_num)
    have ht : ‖∑ i ∈ seg P a, (sample W P (i,j):ℂ) * x^i‖ ≤ (P:ℝ) * M := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ seg P a, M := sum_le_sum fun i _ => by
          rw [norm_mul, norm_pow,hx,one_pow,mul_one, Complex.norm_real]
          exact h0 _
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast
            (card_le_card (seg_sub hp a)).trans_eq (card_range P)) hm.le
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he 2) ht (norm_nonneg _)
      (by positivity)).trans ?_
    have h : (P:ℝ) ≤ 20*L := by exact_mod_cast (le_of_not_ge hB)
    rw [le_div_iff₀ hp']
    unfold costW
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp'.le h 2) hm.le]

lemma one_axis {W : Plane → ℝ} (hw : ContDiff ℝ ⊤ W) (hs : Supported W) :
    ∃ C : ℝ, 0 < C ∧ ∀ P a b : ℕ, 0 < P → ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖1-x^L‖^2 * ‖transform (box P a b) (sample W P) x y‖ ≤ C := by
  obtain ⟨M,hM,h0,h1⟩ := second hw hs
  have hL : 0 < L := by decide
  have hc : 0 < costW M := by unfold costW;positivity
  refine ⟨_,hc,?_⟩
  intro P a b hp x y hx hy
  rw [transform,box,sum_product,sum_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ seg P b, costW M / P := by
      refine sum_le_sum fun j _ => ?_
      dsimp only
      simp_rw [← mul_assoc]
      rw [← sum_mul,norm_mul,norm_pow,hy,one_pow,mul_one]
      exact row hM h0 h1 hs hp a j hx
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : ((seg P b).card:ℝ) ≤ P := by
        exact_mod_cast (card_le_card (seg_sub hp b)).trans_eq (card_range P)
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ costW M / (P:ℝ))).trans_eq
        (by field_simp)

theorem two_axes {W : Plane → ℝ} (hw : ContDiff ℝ ⊤ W) (hs : Supported W) :
    ∃ C : ℝ, 0 < C ∧ ∀ P a b : ℕ, 0 < P → ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 →
      ∀ z : ℂ, z = x ∨ z = y →
      ‖1-z^L‖^2 * ‖transform (box P a b) (sample W P) x y‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := one_axis hw hs
  let V := fun x : Plane => W (x.2,x.1)
  have hv : ContDiff ℝ ⊤ V := hw.comp (contDiff_snd.prodMk contDiff_fst)
  have hs' : Supported V := by
    intro x hx
    obtain ⟨h1,h2,h3,h4⟩ := hs (x.2,x.1) hx
    exact ⟨h3,h4,h1,h2⟩
  obtain ⟨D,hD,h'⟩ := one_axis hv hs'
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  intro P a b hp x y hx hy z hz
  rcases hz with rfl|rfl
  · exact (h P a b hp _ _ hx hy).trans (le_max_left _ _)
  · have e : transform (box P a b) (sample W P) x z =
        transform (box P b a) (sample V P) z x := by
      unfold transform box
      rw [sum_product,sum_product,sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => congrArg
        ((sample W P (i,j):ℂ) * ·) (mul_comm _ _)
    rw [e]
    exact (h' P b a hp _ _ hy hx).trans (le_max_right _ _)

end SunLow
