import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup003

-- Frame
noncomputable section
namespace DM
open Grid UpperHalfPlane Finset
open scoped UpperHalfPlane MatrixGroups Classical

def angle (g : SL) (z : ℍ) := turn (denom g z)

lemma angle_norm (g : SL) (z : ℍ) : ‖angle g z‖ = 1 := turn_norm (denom_ne_zero _ _)
lemma angle_ne (g : SL) (z : ℍ) : angle g z ≠ 0 := norm_ne_zero_iff.mp (by rw [angle_norm]; exact one_ne_zero)

lemma denom_mul (g h : SL) (z : ℍ) : denom (g*h : SL) z = denom g ((h • z : ℍ):ℂ) * denom h z := by
  have e := denom_cocycle (Matrix.SpecialLinearGroup.mapGL ℝ g) (Matrix.SpecialLinearGroup.mapGL ℝ h)
    z.im_ne_zero
  change denom (Matrix.SpecialLinearGroup.mapGL ℝ (g*h)) z = _
  rw [map_mul,e, MulAction.compHom_smul_def,coe_smul_of_det_pos (by simp)]
  rfl

lemma angle_mul (g h : SL) (z : ℍ) : angle (g*h) z = angle g (h • z) * angle h z := by
  rw [angle,denom_mul,turn_mul]
  rfl

lemma angle_trans (b : ℤ) (z : ℍ) : angle (trans b) z = 1 := by
  simp [angle,ModularGroup.denom_apply,trans_eq,turn]

abbrev View := ℍ → ℂ → ℂ

structure Frame (n : ℕ) (C : ℝ) (P : View) : Prop where
  pat : ∀ z, Pattern C (P z)
  cont : Continuous (fun z => P z 1)
  action : ∀ g, label n g = 1 → ∀ z : ℍ, ∀ w, ‖w‖ ≤ 1 →
    P (g • z) w = P z (angle g z * w)

variable {P : View} {n : ℕ} {C T : ℝ}

def pull (P : View) (g : SL) (z : ℍ) (w : ℂ) := P (g • z) (w / angle g z)

def sample (P : View) (z : ℍ) (q : Label n) := pull P (lift q) z

lemma pull_bound (g : SL) (z : ℍ) (w : ℂ) : ‖w / angle g z‖ = ‖w‖ := by
  rw [norm_div,angle_norm,div_one]

lemma pull_pattern (h : ∀ z, Pattern C (P z)) (g : SL) (z : ℍ) :
    Pattern C (pull P g z) := by
  refine ⟨(h z).one, fun w hw => (h _).bd _ (by rwa [pull_bound]),fun u v hu hv => ?_⟩
  unfold pull
  have he := (h (g • z)).lip _ _ ((pull_bound g z u).le.trans hu) ((pull_bound g z v).le.trans hv)
  rwa [← sub_div,pull_bound] at he

lemma pull_mul (P : View) (g h : SL) : pull P (g*h) = pull (pull P g) h := by
  ext z u
  rw [pull,pull,pull,mul_smul,angle_mul,div_div,mul_comm (angle h z)]

lemma Frame.sample_same (h : Frame n C P) (g j : SL) (e : label n g = label n j)
    (z : ℍ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    pull P g z w = pull P j z w := by
  have he := h.action (g*j⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  conv_lhs => rw [← inv_mul_cancel_right g j,pull_mul,pull,pull]
  rw [he _ _ (by rwa [pull_bound,pull_bound]),mul_div_cancel₀ _ (angle_ne _ _)]
  rfl

lemma Frame.matches (h : Frame n C P) (g : SL) (z : ℍ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    sample P z (label n g) w = pull P g z w :=
  h.sample_same _ _ (label_lift _) z w hw

lemma Frame.translate (h : Frame n C P) (z : ℍ) (i j : ℤ)
    (e : (i:ZMod n) = j) : P ((i:ℝ) +ᵥ z) 1 = P ((j:ℝ) +ᵥ z) 1 := by
  simpa only [pull,angle_trans,div_one,trans_z] using h.sample_same _ _
    ((trans_iff n i j).mpr e) z 1 (by simp)

def cut (R : ℝ) := (R^2)⁻¹

def pixel (T R : ℝ) (P : View) (z : ℍ) : ℂ :=
  ((cut R * tent T (cut R/z.im)):ℝ) • P z 1

lemma cut_pos {R : ℝ} (hr : 0 < R) : 0 < cut R := by unfold cut; positivity

lemma angle_arrow {R : ℝ} (hr : 0 < R) (g : SL) (z : ℍ) :
    turn (arrow z (point R (g 1 0,g 1 1))) = angle g z ∧
    ‖arrow z (point R (g 1 0,g 1 1))‖^2 = cut R / (g • z).im := by
  have h0 := z.im_pos
  have ee : arrow z (point R (g 1 0,g 1 1)) =
      denom g z * (↑((R*Real.sqrt z.im)⁻¹):ℂ) := by
    simp only [arrow,point,ModularGroup.denom_apply,Complex.ofReal_div,
      Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_mul]
    field_simp
  rw [ee,turn_mul,turn_real (by positivity : (R*Real.sqrt z.im)⁻¹ ≠ 0),mul_one]
  refine ⟨rfl,?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (R*Real.sqrt z.im)⁻¹),
    ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,mul_pow,inv_pow,mul_pow,
    Real.sq_sqrt h0.le,cut]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma Frame.pixel_eq (h : Frame n C P) {R : ℝ} (hr : 0 < R) (T : ℝ) (g : SL) (z : ℍ) :
    pixel T R P (g • z) =
      cut R • shape (sample P z (label n g)) T z (point R (g 1 0,g 1 1)) := by
  obtain ⟨ha,hb⟩ := angle_arrow hr g z
  rw [shape,stamp,radial,ha,hb,h.matches g z _ (angle_norm g z).le,pull,
    div_self (angle_ne _ _),pixel,mul_smul,← Complex.real_smul]

end DM
end

-- Row
noncomputable section
namespace DM
open Grid UpperHalfPlane Finset DRMeasure DeltaRankin
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane MatrixGroups Classical

variable {P : View} {n : ℕ} {C T R : ℝ}

def sweep (n : ℕ) (P : View) (z : ℍ) : ℂ :=
  ∑ i ∈ range n, P ((i:ℝ) +ᵥ z) 1

lemma Frame.period (h : Frame n C P) (z : ℍ) :
    sweep n P ((1:ℝ) +ᵥ z) = sweep n P z := by
  let f (i : ℕ) := P ((i:ℝ) +ᵥ z) 1
  have e : f 0 = f n := by
    simpa only [f,Int.cast_natCast,Nat.cast_zero,Int.cast_zero] using h.translate z 0 n (by simp)
  have a := (sum_range_succ f n).symm.trans (sum_range_succ' f n)
  rw [e] at a
  simp only [sweep,vadd_vadd]
  simpa only [f,Nat.cast_add,Nat.cast_one] using (add_right_cancel a).symm

lemma Frame.continuous (h : Frame n C P) : Continuous (sweep n P) := by
  unfold sweep
  refine continuous_finsetSum _ fun i _ => ?_
  have c : Continuous (fun z : ℍ => (i:ℝ) +ᵥ z) := by
    rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
    simp only [Function.comp_def,coe_vadd]
    fun_prop
  exact h.cont.comp c

def seed (n : ℕ) (P : View) (T R : ℝ) (z : ℍ) :=
  (cut R * tent T (cut R / z.im)) • sweep n P z

lemma seed_trans (n : ℕ) (P : View) (T R : ℝ) (g : SL) (z : ℍ) :
    seed n P T R (g • z) = ∑ i ∈ range n, pixel T R P ((trans i * g : SL) • z) := by
  simp only [seed,pixel,sweep,mul_smul,trans_z,vadd_im,Int.cast_natCast,smul_sum]

lemma Frame.seed_period (h : Frame n C P) (T R : ℝ) (z : ℍ) :
    seed n P T R ((1:ℝ) +ᵥ z) = seed n P T R z := by
  rw [seed,seed,vadd_im,h.period]

lemma Frame.seed_cont (h : Frame n C P) (T R : ℝ) : Continuous (seed n P T R) := by
  have he : Continuous (fun z : ℍ => cut R * tent T (cut R / z.im)) := by
    unfold tent
    fun_prop (disch := exact fun z => z.im_ne_zero)
  exact he.smul h.continuous

variable [NeZero n]

lemma fibre (g : SL) (F : Label n → ℂ) :
    (∑ i ∈ range n, F (label n (trans i * g))) =
      ∑ q : Label n, if red n (g 1 0, g 1 1) = bottom q then F q else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => label n (trans i * g))
    (fun i _ => mem_filter.mpr ⟨mem_univ _,(label_trans g i n).symm⟩) ?_ ?_ (by intros; rfl)
  · intro i hi j hj he
    rw [map_mul,map_mul,mul_left_inj,trans_iff,Int.cast_natCast,Int.cast_natCast] at he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val he
  · intro q hq
    obtain ⟨i,hi,ei⟩ := translate_to g q (mem_filter.mp hq).2.symm
    exact ⟨i,hi,ei⟩

def spot (n : ℕ) [NeZero n] (P : View) (z : ℍ) (T R : ℝ) (p : Ix) :=
  ∑ q : Label n, if red n p = bottom q then
    cut R • shape (sample P z q) T z (point R p) else 0

lemma Frame.spot_eq (h : Frame n C P) (hr : 0 < R) (T : ℝ) (z : ℍ) (g : SL) :
    spot n P z T R (g 1 0,g 1 1) = seed n P T R (g • z) := by
  rw [spot,← fibre,seed_trans]
  refine sum_congr rfl fun i _ => ?_
  rw [h.pixel_eq hr,(bottom_trans _ _).1,(bottom_trans _ _).2]

abbrev matrix (r : CosetIdx) := gamma0CuspRepresentative 1 1 r

lemma act (r : CosetIdx) (z : ℍ) : matrix r • z = r.out⁻¹ • z := by
  simpa only [one_smul] using gamma0_cusp_representative_smul 1 1 r z

def marked (n : ℕ) (P : View) (z : ℍ) (T R : ℝ) (q : Label n) :=
  unitRows (shape (sample P z q) T z) R (bottom q)

end DM
end

-- Transport
noncomputable section
namespace DM
open Grid UpperHalfPlane Finset DRMeasure DeltaRankin
open scoped UpperHalfPlane MatrixGroups Classical

def signed (r : CosetIdx) (b : Bool) := if b then matrix r else -matrix r
def vec₀ (v : CosetIdx × Bool) : Ix := vec (v.1,0,v.2)

lemma signed_vec (r : CosetIdx) (b : Bool) :
    vec₀ (r,b) = (signed r b 1 0, signed r b 1 1) := by
  cases b <;> simp only [signed,vec₀,vec,signN,Bool.false_eq_true,↓reduceIte,
    Nat.cast_zero,zero_add,neg_mul,one_mul] <;> rfl

lemma signed_act (r : CosetIdx) (b : Bool) (z : ℍ) :
    signed r b • z = r.out⁻¹ • z := by
  cases b
  · rw [signed,ite_eq_right (by decide),ModularGroup.SL_neg_smul,act]
  · exact act r _

lemma vec_prim (v : CosetIdx × Bool) : factor (vec₀ v) = 1 :=
  vg _ 0 _

lemma vec_inj : Function.Injective vec₀ := by
  intro v u h
  have hh := vinj (a₁ := (v.1,0,v.2)) (a₂ := (u.1,0,u.2)) h
  simp only [Prod.mk.injEq] at hh
  exact Prod.ext hh.1 hh.2.2

lemma vec_exists (p : Ix) (hp : factor p = 1) : ∃ v, vec₀ v = p := by
  have hn : p ≠ 0 := by
    intro he
    have h := (factor_eq_zero p).mpr he
    omega
  obtain ⟨⟨r,n,b⟩,rfl⟩ := vsurj p hn
  rw [factor,vg] at hp
  have : n = 0 := by omega
  subst n
  exact ⟨(r,b),rfl⟩

lemma repr_sum (F : Ix → ℂ) (hF : Summable (fun p => if factor p = 1 then F p else 0)) :
    (∑' p, if factor p = 1 then F p else 0) =
      ∑' r : CosetIdx, ∑ b, F (vec₀ (r,b)) := by
  have hs : Summable (F ∘ vec₀) := by
    simpa only [Function.comp_def,vec_prim,ite_true] using hF.comp_injective vec_inj
  refine Eq.trans ?_ (hs.tsum_prod.trans (tsum_congr fun r => tsum_fintype _))
  apply tsum_eq_tsum_of_ne_zero_bij (fun v => vec₀ v.val)
  · exact vec_inj.comp Subtype.val_injective
  · intro p hp
    have e : factor p = 1 := of_not_not fun h => hp (ite_eq_right h)
    obtain ⟨v,rfl⟩ := vec_exists p e
    exact ⟨⟨v,by simpa only [Function.mem_support,Function.comp_apply,vec_prim,ite_true] using hp⟩,rfl⟩
  · rintro ⟨v,_⟩
    exact ite_eq_left (vec_prim v)

variable {n : ℕ} [NeZero n] {P : View} {C T R : ℝ} {z : ℍ}

def item (P : View) (z : ℍ) (T R : ℝ) (q : Label n) (p : Ix) :=
  if red n p = bottom q ∧ factor p = 1 then cut R • shape (sample P z q) T z (point R p) else 0

omit [NeZero n] in
lemma Frame.item_sum (h : Frame n C P) (ht : 2 ≤ T) (hr : 0 < R)
    (hz : z ∈ ModularGroup.fdo) (q : Label n) :
    Summable (item P z T R q) := by
  have a := (pull_pattern h.pat (lift q) z).test ht hz
    (le_max_left T (max C z.im)) (le_max_left _ _ |>.trans (le_max_right _ _))
      (le_max_right _ _ |>.trans (le_max_right _ _))
  apply summable_of_hasFiniteSupport
  apply (a.finite hr).subset
  intro p hp he
  exact hp (by simp [item,sample,he])

lemma Frame.expansion (h : Frame n C P) (ht : 2 ≤ T) (hr : 0 < R)
    (hz : z ∈ ModularGroup.fdo) :
    (∑ q : Label n, marked n P z T R q) = 2 * folded (seed n P T R) z := by
  have hs : ∀ q ∈ (univ : Finset (Label n)), Summable (item P z T R q) :=
    fun q _ => h.item_sum ht hr hz q
  have e : (fun p => ∑ q : Label n, item P z T R q p) =
      fun p => if factor p = 1 then spot n P z T R p else (0:ℂ) := by
    funext p
    by_cases he : factor p = 1 <;> simp [item,spot,he]
  have a := summable_sum hs
  have b := Summable.tsum_finsetSum hs
  rw [e] at a b
  refine b.symm.trans ((repr_sum _ a).trans ?_)
  rw [folded,← tsum_mul_left]
  apply tsum_congr
  intro r
  have ht' (i : Bool) : spot n P z T R (vec₀ (r,i)) = seed n P T R (r.out⁻¹ • z) := by
    rw [signed_vec,h.spot_eq hr,signed_act]
  rw [Fintype.sum_bool,ht',ht',two_mul]

end DM
end
