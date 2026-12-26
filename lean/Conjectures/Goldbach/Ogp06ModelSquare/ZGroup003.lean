import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup002
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Bridge

-- Labels
noncomputable section
open scoped MatrixGroups UpperHalfPlane Classical
namespace DM
open Grid Finset UpperHalfPlane Matrix

abbrev SL := SL(2, ℤ)
abbrev reduce (n : ℕ) : SL →* SL(2,ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)
abbrev Label (n : ℕ) := (reduce n).range
abbrev label (n : ℕ) : SL →* Label n := (reduce n).rangeRestrict

variable {n : ℕ}

def lift (q : Label n) : SL := ((reduce n).rangeRestrict_surjective q).choose

lemma label_lift (q : Label n) : label n (lift q) = q :=
  ((reduce n).rangeRestrict_surjective q).choose_spec

def bottom (q : Label n) : Pair n := (q.val 1 0,q.val 1 1)

lemma reduce_apply (n : ℕ) (g : SL) (i j : Fin 2) :
    reduce n g i j = (g i j : ZMod n) := rfl

lemma bottom_label (n : ℕ) (g : SL) :
    bottom (label n g) = red n (g 1 0,g 1 1) := rfl

lemma bottom_prim (q : Label n) : IsCoprime (bottom q).1 (bottom q).2 := by
  have e := q.val.property
  rw [Matrix.det_fin_two] at e
  refine ⟨-q.val 0 1,q.val 0 0,?_⟩
  simp only [bottom]
  linear_combination e

lemma label_card (n : ℕ) [NeZero n] : Fintype.card (Label n) ≤ n^4 := by
  let f (g : Label n) (i : Fin 2) (j : Fin 2) := g.val i j
  have hf : Function.Injective f := by
    intro g h e
    exact Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun (congrFun e i) j))
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul] using
    Fintype.card_le_of_injective f hf

def trans (i : ℤ) : SL := ModularGroup.T ^ i

lemma trans_eq (i : ℤ) : (trans i).val = !![1,i;0,1] := ModularGroup.coe_T_zpow i

lemma trans_z (i : ℤ) (z : ℍ) : trans i • z = (i:ℝ) +ᵥ z := modular_T_zpow_smul _ _

lemma bottom_trans (g : SL) (i : ℤ) :
    (trans i * g) 1 0 = g 1 0 ∧ (trans i * g) 1 1 = g 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two,trans_eq]

lemma label_trans (g : SL) (i : ℤ) (n : ℕ) :
    bottom (label n (trans i * g)) = bottom (label n g) := by
  rw [bottom_label,bottom_label,(bottom_trans _ _).1,(bottom_trans _ _).2]

lemma trans_iff (n : ℕ) (a b : ℤ) :
    label n (trans a) = label n (trans b) ↔ (a:ZMod n) = b := by
  constructor
  · intro e
    have t : reduce n (trans a) = reduce n (trans b) := congrArg Subtype.val e
    have f := congrArg (fun g : SL(2,ZMod n) => g 0 1) t
    change reduce n (trans a) 0 1 = reduce n (trans b) 0 1 at f
    rw [reduce_apply, reduce_apply, trans_eq, trans_eq] at f
    exact f
  · intro e
    apply Subtype.ext
    change reduce n _ = reduce n _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trans_eq,e]

lemma translate_to [NeZero n] (g : SL) (q : Label n) (h : bottom q = bottom (label n g)) :
    ∃ i ∈ range n, label n (trans i * g) = q := by
  let m := q.val * (reduce n g)⁻¹
  have e0 : q.val 1 0 = reduce n g 1 0 := congrArg Prod.fst h
  have e1 : q.val 1 1 = reduce n g 1 1 := congrArg Prod.snd h
  have det := (reduce n g).property
  rw [Matrix.det_fin_two] at det
  have u : m 1 0 = 0 := by
    simp [m,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,e0,e1]
    ring
  have v : m 1 1 = 1 := by
    simp only [m,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,e0,e1]
    simp at det ⊢
    linear_combination det
  have w : m 0 0 = 1 := by
    have hh := m.property
    rw [Matrix.det_fin_two,u,v,mul_one,mul_zero,sub_zero] at hh
    exact hh
  refine ⟨(m 0 1).val,mem_range.mpr (ZMod.val_lt _),?_⟩
  have et : reduce n (trans (m 0 1).val) = m := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trans_eq,u,v,w]
  apply Subtype.ext
  change reduce n _ = q.val
  rw [map_mul,et]
  exact inv_mul_cancel_right _ _

end DM
end

-- Radial
noncomputable section
namespace DM
open Real
open scoped ComplexConjugate

def turn (u : ℂ) := u / conj u
def tent (T x : ℝ) := max 0 (1 - T * |x - 1|)
def radial (T : ℝ) (u : ℂ) := tent T (‖u‖^2)
def stamp (F : ℂ → ℂ) (T : ℝ) (u : ℂ) : ℂ := (radial T u : ℂ) * F (turn u)

lemma turn_zero : turn 0 = 0 := by simp [turn]

lemma turn_norm {u : ℂ} (h : u ≠ 0) : ‖turn u‖ = 1 := by
  rw [turn,norm_div,RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr h)]

lemma turn_bd (u : ℂ) : ‖turn u‖ ≤ 1 := by
  by_cases h : u = 0
  · simp [h,turn_zero]
  exact (turn_norm h).le

lemma turn_mul (u v : ℂ) : turn (u*v) = turn u * turn v := by
  simp only [turn,map_mul,div_mul_div_comm]

lemma turn_real {u : ℝ} (hu : u ≠ 0) : turn u = 1 := by
  rw [turn,Complex.conj_ofReal,div_self (by exact_mod_cast hu)]

lemma turn_lip {u v : ℂ} (h : 1/2 ≤ ‖u‖) :
    ‖turn u - turn v‖ ≤ 4 * ‖u-v‖ := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have he (w : ℂ) : turn w * conj w = w := by
    by_cases hw : w = 0
    · simp [hw]
    exact div_mul_cancel₀ _ (by simpa using hw)
  have ha : ‖turn u - turn v‖ * ‖u‖ ≤ 2 * ‖u-v‖ := by
    rw [← RCLike.norm_conj (K := ℂ) u, ← norm_mul,sub_mul,he]
    have e : u - turn v * conj u = (u-v) - turn v * conj (u-v) := by
      rw [map_sub,mul_sub,he]
      ring
    rw [e]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,RCLike.norm_conj]
    linarith only [mul_le_of_le_one_left (norm_nonneg (u-v)) (turn_bd v)]
  nlinarith only [ha,mul_le_mul_of_nonneg_left h (norm_nonneg (turn u - turn v))]

lemma tent_pos (T x : ℝ) : 0 ≤ tent T x := le_max_left _ _
lemma tent_bd {T : ℝ} (ht : 0 ≤ T) (x : ℝ) : tent T x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tent_ne {T x : ℝ} (ht : 2 ≤ T) (h : tent T x ≠ 0) :
    1/2 < x ∧ x < 3/2 := by
  have e : 0 < 1 - T * |x-1| := by
    by_contra! a
    exact h (max_eq_left a)
  have b := abs_lt.mp (show |x-1| < 1/2 by nlinarith [abs_nonneg (x-1)])
  constructor <;> linarith

lemma radial_ne {T : ℝ} (ht : 2 ≤ T) {u : ℂ} (h : radial T u ≠ 0) :
    1/2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3/2 := by
  obtain ⟨h1,h2⟩ := tent_ne ht h
  constructor <;> nlinarith [norm_nonneg u]

lemma radial_zero {T : ℝ} (ht : 2 ≤ T) : radial T 0 = 0 := by
  by_contra h
  have := (radial_ne ht h).1
  rw [norm_zero] at this
  linarith

lemma tent_lip {T : ℝ} (ht : 0 ≤ T) (x y : ℝ) :
    |tent T x - tent T y| ≤ T * |x-y| := by
  have aux (x y : ℝ) : tent T x - tent T y ≤ T * |x-y| := by
    apply sub_le_iff_le_add.mpr
    refine max_le (add_nonneg (by positivity) (tent_pos _ _)) ?_
    refine le_trans ?_ (add_le_add (le_refl _) (le_max_right _ _))
    have h := abs_sub_le y x 1
    rw [abs_sub_comm y x] at h
    linarith [mul_le_mul_of_nonneg_left h ht]
  rw [abs_sub_le_iff]
  exact ⟨aux x y,by rw [abs_sub_comm x y]; exact aux y x⟩

lemma radial_lip {T : ℝ} (ht : 2 ≤ T) {u v : ℂ} (h : radial T u ≠ 0) :
    |radial T u - radial T v| ≤ 4*T * ‖u-v‖ := by
  have hu := (radial_ne ht h).2
  have hp : 0 ≤ T := by linarith
  by_cases hv : ‖v‖ ≤ 2
  · refine (tent_lip hp (‖u‖^2) (‖v‖^2)).trans ?_
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)),
      show 4*T * ‖u-v‖ = T * (4 * ‖u-v‖) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _)
      (abs_nonneg _) (by norm_num)) hp
  have he : 1/2 ≤ ‖u-v‖ := by linarith [norm_sub_norm_le v u,norm_sub_rev u v]
  have h1 : |radial T u - radial T v| ≤ 1 := by
    rw [radial,radial,abs_le]
    constructor <;> linarith [tent_bd hp (‖u‖^2),tent_bd hp (‖v‖^2),
      tent_pos T (‖u‖^2),tent_pos T (‖v‖^2)]
  exact h1.trans (by nlinarith)

structure Pattern (C : ℝ) (F : ℂ → ℂ) : Prop where
  one : 1 ≤ C
  bd : ∀ w, ‖w‖ ≤ 1 → ‖F w‖ ≤ C
  lip : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖F u - F v‖ ≤ C * ‖u-v‖

variable {F : ℂ → ℂ} {C T : ℝ} (h : Pattern C F) (ht : 2 ≤ T)
include h ht

lemma Pattern.stamp_bd (u : ℂ) : ‖stamp F T u‖ ≤ C := by
  rw [stamp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ radial T u from tent_pos _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (tent_bd (show 0 ≤ T by linarith) (‖u‖^2))).trans
    (h.bd _ (turn_bd _))

lemma Pattern.stamp_aux {u v : ℂ} (hu : radial T u ≠ 0) :
    ‖stamp F T u - stamp F T v‖ ≤ 8*T*C * ‖u-v‖ := by
  have hp := zero_lt_one.trans_le h.one
  have hT : 0 < T := by linarith
  have e : stamp F T u - stamp F T v =
      ((radial T u:ℂ) - radial T v) * F (turn v) +
        (radial T u:ℂ) * (F (turn u) - F (turn v)) := by unfold stamp; ring
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ radial T u from tent_pos _ _)]
  refine (add_le_add (mul_le_mul (radial_lip ht hu) (h.bd _ (turn_bd v)) (norm_nonneg _)
    (by positivity)) ((mul_le_of_le_one_left (norm_nonneg _) (tent_bd hT.le (‖u‖^2))).trans
      ((h.lip _ _ (turn_bd u) (turn_bd v)).trans (mul_le_mul_of_nonneg_left
        (turn_lip (radial_ne ht hu).1) hp.le)))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ T by linarith)
    (mul_nonneg hp.le (norm_nonneg (u-v)))]

lemma Pattern.stamp_lip (u v : ℂ) : ‖stamp F T u - stamp F T v‖ ≤ 8*T*C * ‖u-v‖ := by
  by_cases hu : radial T u = 0
  · by_cases hv : radial T v = 0
    · rw [stamp,stamp,hu,hv,Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,norm_zero]
      have := h.one
      positivity
    rw [norm_sub_rev,norm_sub_rev u]
    exact h.stamp_aux ht hv
  exact h.stamp_aux ht hu

end DM
end

-- Shape
noncomputable section
namespace DM
open Grid UpperHalfPlane
open scoped UpperHalfPlane

def arrow (z : ℍ) (x : Pt) := ((x.1:ℂ)*z + x.2) / (Real.sqrt z.im:ℂ)

def shape (F : ℂ → ℂ) (T : ℝ) (z : ℍ) (x : Pt) := stamp F T (arrow z x)

variable {z : ℍ} {T C B : ℝ} {F : ℂ → ℂ}

lemma min_height (hz : z ∈ ModularGroup.fdo) : 1/2 ≤ z.im := by
  have h := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
  by_contra! hn
  nlinarith [z.im_pos]

lemma min_root (hz : z ∈ ModularGroup.fdo) : 1/2 ≤ Real.sqrt z.im := by
  nlinarith [Real.sqrt_nonneg z.im,Real.sq_sqrt z.im_pos.le,min_height hz]

lemma arrow_norm (z : ℍ) (x : Pt) :
    ‖arrow z x‖ = ‖(x.1:ℂ)*z + x.2‖ / Real.sqrt z.im := by
  rw [arrow,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma arrow_box (hz : z ∈ ModularGroup.fdo) {x : Pt} (ha : ‖arrow z x‖ ≤ 2) :
    |x.1| ≤ 2 / Real.sqrt z.im ∧ |x.2| ≤ 4 * Real.sqrt z.im := by
  rw [arrow_norm,div_le_iff₀ (Real.sqrt_pos.mpr z.im_pos)] at ha
  have h1 := (Complex.abs_im_le_norm _).trans ha
  have h2 := (Complex.abs_re_le_norm _).trans ha
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,coe_im,abs_mul,abs_of_pos z.im_pos] at h1
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,coe_re] at h2
  have hs : |x.1*z.re| ≤ 2 * Real.sqrt z.im := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hz.2.le.trans (min_height hz)) (abs_nonneg _)).trans h1
  constructor
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr z.im_pos)]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr z.im_pos)
    rwa [mul_assoc,← sq, Real.sq_sqrt z.im_pos.le]
  calc
    |x.2| = |(x.1*z.re+x.2) - x.1*z.re| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

lemma arrow_diff (hz : z ∈ ModularGroup.fdo) (hB : 2 ≤ B) (hy : z.im ≤ B)
    (x y : Pt) (δ : ℝ) (h1 : |x.1-y.1| ≤ δ) (h2 : |x.2-y.2| ≤ δ) :
    ‖arrow z x - arrow z y‖ ≤ 8 * B * δ := by
  have h0 := (abs_nonneg _).trans h1
  have e : arrow z x - arrow z y =
      (((x.1-y.1:ℝ):ℂ) * z + ((x.2-y.2:ℝ):ℂ)) / (Real.sqrt z.im:ℂ) := by
    rw [arrow,arrow,← sub_div]
    push_cast
    ring
  rw [e,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.mpr z.im_pos)]
  have h : ‖(z:ℂ)‖ ≤ 2*B := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [coe_re,coe_im,abs_of_pos z.im_pos]
    linarith [hz.2]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul h1 h (norm_nonneg _) h0) h2).trans ?_
  linarith only [h0,mul_le_mul_of_nonneg_right hB h0,
    mul_le_mul_of_nonneg_left (min_root hz) (show 0 ≤ B*δ by positivity)]

lemma Pattern.test (h : Pattern C F) (ht : 2 ≤ T) (hz : z ∈ ModularGroup.fdo)
    (hT : T ≤ B) (hC : C ≤ B) (hy : z.im ≤ B) :
    Test (64 * B^3) (shape F T z) := by
  have h1 := h.one
  have hB : 1 ≤ B := h1.trans hC
  have hbig : B ≤ B^3 := le_self_pow₀ hB (by decide)
  have hv (x y : Pt) (δ : ℝ) (hx : |x.1-y.1| ≤ δ) (hy' : |x.2-y.2| ≤ δ) :
      ‖shape F T z x - shape F T z y‖ ≤ 64*B^3 * δ := by
    have hδ := (abs_nonneg _).trans hx
    refine (h.stamp_lip ht _ _).trans ?_
    refine (mul_le_mul (show 8*T*C ≤ 8*B*B by gcongr)
      (arrow_diff hz (ht.trans hT) hy _ _ _ hx hy') (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine ⟨by linarith, ?_, ?_, fun x => (h.stamp_bd ht _).trans (by linarith), ?_, hv⟩
  · suffices LipschitzWith ⟨64*B^3,by positivity⟩ (shape F T z) from this.continuous
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm]
    exact hv x y (dist x y) (by rw [← Real.dist_eq]; exact le_max_left _ _)
      (by rw [← Real.dist_eq]; exact le_max_right _ _)
  · simp [shape,stamp,arrow,radial_zero ht]
  · intro x hx
    have hr : radial T (arrow z x) ≠ 0 := fun he => hx (by simp [shape,stamp,he])
    obtain ⟨ha,hb⟩ := arrow_box hz ((radial_ne ht hr).2.trans (by norm_num))
    have hm : Real.sqrt z.im ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith,hy.trans (le_self_pow₀ hB (by decide))⟩
    exact ⟨ha.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) (min_root hz)).trans
      (by linarith)), hb.trans (by linarith)⟩

end DM
end
