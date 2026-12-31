import Conjectures.Liuxiv.FunctionFieldColumnTransform
import Conjectures.Liuxiv.GeneralLinearRectangularRadical

/-!
# Rectangular constant terms on GL over a function field

Liu, 2612.0205v1, p. 63, Type A. Integrate the upper-right
r by (n-r) rectangle, removing the last column first. Each column
uses the full vector average projected to its first r entries.
The remaining entries contribute probability one. Characterize
the recursion by normalized invariance and prove independence of
the normalized vector averages on smooth rationally invariant data.
-/

noncomputable section
namespace Liuxiv.FunctionFieldRectangularAverage
open Matrix GeneralLinearLastColumn GeneralLinearRectangularRadical
open FunctionFieldVectorFourier FunctionFieldColumnTransform
open UnipotentPeriodAverage UnipotentGroupExtension

abbrev Means (k F : Type*) [Field k] [Field F] [Algebra k F] :=
  ∀ n : ℕ, (Vec k F n → ℂ) → ℂ

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (J : Means k F)
    (hJ : ∀ n, Normalized (points h n) (J n)) (r n : ℕ)

def fixed (f : G k F n → ℂ) : Prop :=
  ∀ a : GL (Fin n) F, inside r a → ∀ g, f (embed h n a * g) = f g

theorem of_mirabolic (f : G k F n → ℂ) (hf : mirabolic h n f) : fixed h r n f :=
  fun a ha => hf a (fixed_tip r _ (inside_map r _ _ ha))

theorem fixed_translate (f : G k F n → ℂ) (hf : fixed h r n f) (t : G k F n) :
    fixed h r n (fun g => f (g*t)) := by
  intro a ha g
  simp only [mul_assoc,hf a ha]

theorem head_rational (x : Vec k F n) (hx : x ∈ points h n) : head r x ∈ points h n := by
  obtain ⟨a,rfl⟩ := (rational_iff h n x).mp hx
  exact (rational_iff h n _).mpr ⟨(fun i => if i.val < r then a i else 0),by
    funext i
    by_cases hi : i.val < r <;> simp [rationalVector,head_apply,hi]⟩

def strip (f : G k F (n+1) → ℂ) (g : G k F n) (x : Vec k F n) :=
  f (insertCol (head r x) * grow g)

def step (f : G k F (n+1) → ℂ) (g : G k F n) : ℂ := J n (strip r n f g)

def rect (J : Means k F) (r : ℕ) : (n : ℕ) → (G k F n → ℂ) → ℂ :=
  Nat.rec (motive := fun n => (G k F n → ℂ) → ℂ) (fun f => f 1)
    (fun m prev f => if r ≤ m then prev (step J r m f) else f 1)

omit [Algebra (RatFunc k) F] in
theorem rect_le (hr : n ≤ r) (f : G k F n → ℂ) : rect J r n f = f 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    change (if r ≤ m then _ else _) = _
    rw [ite_eq_right (by omega)]

omit [Algebra (RatFunc k) F] in
theorem rect_succ (hr : r ≤ n) (f : G k F (n+1) → ℂ) :
    rect J r (n+1) f = rect J r n (step J r n f) := by
  change (if r ≤ n then _ else _) = _
  rw [ite_eq_left hr]
  rfl

omit [Algebra (RatFunc k) F] in
theorem rect_column (f : G k F (n+1) → ℂ) :
    rect J n (n+1) f = J n (slice n f 1) := by
  rw [rect_succ _ _ _ le_rfl,rect_le _ _ _ le_rfl]
  apply congrArg (J n)
  funext x
  rw [strip,slice,head_eq n _ le_rfl,map_one]

omit [Algebra (RatFunc k) F] in
theorem rect_congr (f v : G k F n → ℂ) (he : ∀ g, inside r g → f g = v g) :
    rect J r n f = rect J r n v := by
  induction n with
  | zero => exact he 1 (inside_one _)
  | succ m ih =>
    by_cases hr : r ≤ m
    · rw [rect_succ J r m hr,rect_succ J r m hr]
      apply ih
      intro a ha
      exact congrArg (J m) (funext fun x =>
        he _ (inside_mul r _ _ (inside_insert r x hr) (inside_grow r _ ha)))
    rw [rect_le J r _ (by omega),rect_le J r _ (by omega)]
    exact he 1 (inside_one _)

include hJ in
theorem rect_const (c : ℂ) : rect J r n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    by_cases hr : r ≤ m
    · rw [rect_succ J r m hr]
      exact (congrArg (rect J r m) (show step J r m (fun _ => c) = (fun _ => c) from
        funext fun _ => (hJ m).const c)).trans ih
    exact rect_le J r _ (by omega) _

section Column
variable (f : G k F (n+1) → ℂ) (hf : fixed h r (n+1) f) (hl : IsLocallyConstant f)
    (hr : r ≤ n)

include hf hr in
theorem top_left (x : Vec k F n) (hx : x ∈ points h n) (g : G k F (n+1)) :
    f (insertCol (head r x) * g) = f g := by
  obtain ⟨a,rfl⟩ := (rational_iff h n x).mp hx
  let y : V n F := fun i => Multiplicative.ofAdd (a i)
  change f (insertCol (head r (onColumn (diagonalEmbedding h) y)) * g) = _
  rw [head_map,insert_map]
  exact hf _ (inside_insert r y hr) g

include hf hr hl in
theorem strip_smooth (g : G k F n) : Smooth (points h n) (strip r n f g) := by
  refine ⟨hl.comp_continuous
    ((insert_continuous.comp (head_continuous r)).mul continuous_const),?_⟩
  intro x hx y
  rw [strip,strip,map_mul,map_mul,mul_assoc,top_left h r n f hf hr x hx]

include hf hr hl in
theorem step_lc : IsLocallyConstant (step J r n f) := by
  refine (family_lc h n (strip r n f) ?_ (fun a =>
    (strip_smooth h r n f hf hl hr a).2)).comp (J n)
  exact hl.comp_continuous
    ((insert_continuous.comp ((head_continuous r).comp continuous_snd)).mul
      (grow_continuous.comp continuous_fst))

include hf in
theorem step_fixed : fixed h r n (step J r n f) := by
  intro a ha g
  apply congrArg (J n)
  funext x
  rw [strip,strip,map_mul,← mul_assoc,← central_head r (embed h n a) (inside_map r _ _ ha),
    mul_assoc,← embed_grow,hf _ (inside_grow r a ha)]

end Column

section Normalize
variable (f : G k F n → ℂ) (hf : fixed h r n f) (hl : IsLocallyConstant f)

include hf hl hJ in
theorem rect_scalar (c : ℂ) :
    rect J r n (fun g => c * f g) = c * rect J r n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    by_cases hr : r ≤ m
    · rw [rect_succ J _ _ hr,rect_succ J _ _ hr]
      refine Eq.trans ?_ (ih _ (step_fixed h J r m f hf) (step_lc h J r m f hf hl hr))
      exact congrArg (rect J r m) (funext fun g =>
        mul_mean h m _ (J m) (strip_smooth h r m f hf hl hr g) (hJ m) c)
    rw [rect_le J r _ (by omega),rect_le J r _ (by omega)]

include hf hl hJ in
theorem rect_add (v : G k F n → ℂ) (hv : fixed h r n v) (hc : IsLocallyConstant v) :
    rect J r n (fun g => f g + v g) = rect J r n f + rect J r n v := by
  induction n with
  | zero => rfl
  | succ m ih =>
    by_cases hr : r ≤ m
    · rw [rect_succ J _ _ hr,rect_succ J _ _ hr,rect_succ J _ _ hr]
      refine Eq.trans ?_ (ih _ (step_fixed h J r m f hf) (step_lc h J r m f hf hl hr)
        _ (step_fixed h J r m v hv) (step_lc h J r m v hv hc hr))
      exact congrArg (rect J r m) (funext fun g =>
        (hJ m).add _ _ (strip_smooth h r m f hf hl hr g) (strip_smooth h r m v hv hc hr g))
    rw [rect_le J r _ (by omega),rect_le J r _ (by omega),rect_le J r _ (by omega)]

include hf hl hJ in
theorem rect_unique (L : Means k F) (hL : ∀ m, Normalized (points h m) (L m)) :
    rect J r n f = rect L r n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    by_cases hr : r ≤ m
    · rw [rect_succ J _ _ hr,rect_succ L _ _ hr]
      refine (ih _ (step_fixed h J r m f hf) (step_lc h J r m f hf hl hr)).trans ?_
      have := FunctionFieldVectorFourier.quotient_compact h m
      exact congrArg (rect L r m) (funext fun g =>
        Normalized.unique (points h m) _ (pi_exhaustion (Fin m) (adele_exhaustion h))
          (strip_smooth h r m f hf hl hr g) (hJ m) (hL m))
    rw [rect_le J r _ (by omega),rect_le L r _ (by omega)]

include hf hl hJ in
theorem rect_shift (t : G k F n) (ht : inside r t) :
    rect J r n (fun g => f (g*t)) = rect J r n f := by
  induction n with
  | zero =>
    rw [inside_eq r _ ht (Nat.zero_le r)]
    simp
  | succ m ih =>
    by_cases hr : r ≤ m
    · obtain ⟨a,y,ha,rfl⟩ := factor r t ht
      rw [rect_succ J _ _ hr,rect_succ J _ _ hr]
      refine Eq.trans ?_ (ih _ (step_fixed h J r m f hf) (step_lc h J r m f hf hl hr) a ha)
      apply rect_congr
      intro g hg
      refine Eq.trans ?_ ((hJ m).shift _ (strip_smooth h r m f hf hl hr (g*a)) y)
      apply congrArg (J m)
      funext x
      simp only [strip,map_mul,mul_assoc]
      rw [← mul_assoc (grow g),central_head r g hg, mul_assoc]
    rw [inside_eq r _ ht (by omega)]
    simp

end Normalize

def cusp (J : Means k F) (n : ℕ) (f : G k F n → ℂ) : Prop :=
  ∀ r : ℕ, 0 < r → r < n → ∀ t, rect J r n (fun g => f (g*t)) = 0

omit [Algebra (RatFunc k) F] in
theorem cusp_shift (f : G k F n → ℂ) (hc : cusp J n f) (t : G k F n) :
    cusp J n (fun x => f (x*t)) := by
  intro s hs hsn g
  simpa only [mul_assoc] using hc s hs hsn (g*t)

omit [Algebra (RatFunc k) F] in
theorem cusp_small (f : G k F n → ℂ) (hn : n ≤ 1) : cusp J n f := by
  intro s hs hsn
  omega

omit [Algebra (RatFunc k) F] in
theorem column_zero (hn : 0 < n) (f : G k F (n+1) → ℂ) (hc : cusp J (n+1) f)
    (t : G k F (n+1)) : J n (slice n f t) = 0 := by
  have hv := hc n hn (Nat.lt_succ_self n) t
  rw [rect_column] at hv
  refine Eq.trans ?_ hv
  apply congrArg (J n)
  funext x
  simp [slice]

include hJ in
theorem cusp_iff (f : G k F n → ℂ) (hf : mirabolic h n f) (hl : IsLocallyConstant f)
    (L : Means k F) (hL : ∀ m, Normalized (points h m) (L m)) :
    cusp J n f ↔ cusp L n f := by
  have he (s : ℕ) (t : G k F n) :
      rect J s n (fun g => f (g*t)) = rect L s n (fun g => f (g*t)) :=
    rect_unique h J hJ s n _ (fixed_translate h s n f (of_mirabolic h s n f hf) t)
      (hl.comp_continuous (continuous_id.mul continuous_const)) L hL
  unfold cusp
  simp_rw [he]

end Liuxiv.FunctionFieldRectangularAverage
