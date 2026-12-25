import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1

noncomputable section

namespace Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.Mod

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter

section Defs
variable {S X Y : Type}

def Small (k : ℕ) (x : ℚ) : Prop :=
  |x| ≤ 2 ^ k ∧ ∃ a : ℤ, x * 2 ^ k = a

def Pure (k : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
    ∀ x, t x = ∏ᶠ s, f s x

def Mixture (k r : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → X → ℚ),
    Fintype.card I ≤ 2 ^ r ∧ (∀ i, Pure k L (z i)) ∧
      ∀ x, t x = ∑ i, z i x

def Error (b : ℕ) (e : ℚ) : Prop :=
  ∃ z : ℤ, |e - 2 ^ b * z| ≤ (2 ^ b)⁻¹

def applyK (f : X × Y → ℚ) (u : Y → ℚ) (x : X) : ℚ :=
  ∑ᶠ y, f (x, y) * u y

def Approx (b k r : ℕ) (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∃ f : X × Y → ℚ, Mixture k r (L.prod M) f ∧
    ∀ x, Error b (t x - applyK f u x)

def Comparison (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    Approx (c * n) (k * n) (n / c) (L.pow n) (tpow t n) (M.pow n) (tpow u n)

end Defs

-- === RankCircuits/Modular/Binary.lean ===





variable {k l b : ℕ} {x y : ℚ} {ι : Type*}

def Whole (x : ℚ) : Prop := ∃ z : ℤ, x = z

namespace Whole

lemma zero : Whole 0 := ⟨0, by simp⟩
lemma one : Whole 1 := ⟨1, by simp⟩
lemma natCast (n : ℕ) : Whole n := ⟨n, by simp⟩
lemma two_pow (k : ℕ) : Whole (2 ^ k) := ⟨2 ^ k, by simp⟩

lemma add (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, by simp⟩

lemma sub (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by simp⟩

lemma mul (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by simp⟩

lemma sum {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Whole (f i)) :
    Whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i h => hf i (by simp [h]))

lemma prod {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Whole (f i)) :
    Whole (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i h => hf i (by simp [h]))

lemma clear [Finite ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, Whole (f i * d) := by
  let := Fintype.ofFinite ι
  refine ⟨∏ i, (f i).den, Finset.prod_pos (fun _ _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨d,e⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  rw [e, Nat.cast_mul, ← mul_assoc, (f i).mul_den_eq_num]
  exact ⟨(f i).num * d, by simp⟩

lemma relax (hx : Whole (x * 2 ^ k)) (h : k ≤ l) : Whole (x * 2 ^ l) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← mul_assoc]
  exact hx.mul (two_pow l)

lemma small (hx : Whole x) (h : |x| ≤ 2 ^ k) : Small k x :=
  ⟨h, hx.mul (two_pow k)⟩

end Whole

lemma abs_sum_bound {s : Finset ι} {f : ι → ℚ} {a : ℚ}
    (hf : ∀ i ∈ s, |f i| ≤ a) (ha : 0 ≤ a)
    (hs : s.card ≤ 2 ^ k) :
    |∑ i ∈ s, f i| ≤ 2 ^ k * a := by
  apply (Finset.abs_sum_le_sum_abs f s).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hf).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha

lemma abs_prod_bound {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, |f i| ≤ 2 ^ k) :
    |∏ i ∈ s, f i| ≤ 2 ^ (k * s.card) := by
  rw [Finset.abs_prod, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf

lemma abs_tpow_bound {X : Type} {f : X → ℚ} (hf : ∀ x, |f x| ≤ 2 ^ k)
    {n : ℕ} (x : Fin n → X) :
    |tpow f n x| ≤ 2 ^ (k * n) :=
  (abs_prod_bound (f := fun i => f (x i)) (s := Finset.univ)
    fun _ _ => hf _).trans (by simp)

lemma bound_exists [Finite ι] (f : ι → ℚ) : ∃ k : ℕ, ∀ i, |f i| ≤ 2 ^ k := by
  let := Fintype.ofFinite ι
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (∑ i, |f i|) one_lt_two
  exact ⟨k, fun i => (Finset.single_le_sum (f := fun j => |f j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans h.le⟩

namespace Small

lemma whole (hx : Small k x) : Whole (x * 2 ^ k) := hx.2

lemma zero : Small k 0 := Whole.zero.small (by rw [abs_zero]; positivity)

lemma one : Small k 1 := Whole.one.small (by rw [abs_one]; exact one_le_pow₀ one_le_two)

lemma mono (hx : Small k x) (h : k ≤ l) : Small l x :=
  ⟨hx.1.trans (pow_le_pow_right₀ one_le_two h), hx.whole.relax h⟩

lemma mul (hx : Small k x) (hy : Small l y) : Small (k+l) (x*y) := by
  constructor
  · rw [abs_mul, pow_add]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity)
  · rw [pow_add, mul_mul_mul_comm]
    exact hx.whole.mul hy.whole

lemma sum {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Small k (f i))
    (hs : s.card ≤ 2 ^ b) : Small (k+b) (∑ i ∈ s, f i) := by
  constructor
  · rw [pow_add, mul_comm]
    exact abs_sum_bound (fun i h => (hf i h).1) (by positivity) hs
  · rw [Finset.sum_mul]
    exact Whole.sum fun i h => (hf i h).whole.relax (by omega)

lemma prod {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Small k (f i)) :
    Small (k * s.card) (∏ i ∈ s, f i) := by
  refine ⟨abs_prod_bound (fun i h => (hf i h).1), ?_⟩
  rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Whole.prod fun i h => (hf i h).whole

lemma round_unit (b : ℕ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    ∃ y : ℚ, Small b y ∧ |x - y| ≤ (2 ^ b)⁻¹ := by
  have p : 0 < (2:ℚ) ^ b := by positivity
  let y : ℚ := ⌊x * 2 ^ b⌋ / (2 ^ b : ℚ)
  have e : y * 2 ^ b = ⌊x * 2 ^ b⌋ := div_mul_cancel₀ _ p.ne'
  have yle : y ≤ x := (div_le_iff₀ p).mpr (Int.floor_le _)
  have yp : 0 ≤ y := div_nonneg
      (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg h₀ p.le))) p.le
  refine ⟨y, ⟨?_, _, e⟩, ?_⟩
  · rw [abs_of_nonneg yp]
    exact yle.trans (h₁.trans (one_le_pow₀ one_le_two))
  rw [abs_of_nonneg (sub_nonneg.mpr yle), ← one_div, le_div_iff₀ p,
    sub_mul, e, sub_le_iff_le_add']
  exact (Int.lt_floor_add_one _).le

lemma exists_forall [Finite ι] {f : ι → ℚ} (hf : ∀ i, Whole (f i)) :
    ∃ k, ∀ i, Small k (f i) := by
  obtain ⟨k,h⟩ := bound_exists f
  exact ⟨k, fun i => (hf i).small (h i)⟩

lemma pow_entries {X : Type} {f : X → ℚ} (hf : ∀ x, Small k (f x))
    {n : ℕ} (x : Fin n → X) :
    Small (k * n) (tpow f n x) := by
  simpa using prod (f := fun i => f (x i)) (s := Finset.univ) (fun i _ => hf _)

end Small

lemma cancel_weight (k b : ℕ) :
    (2:ℚ) ^ k * (2 ^ (b+k))⁻¹ = (2 ^ b)⁻¹ := by
  rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma abs_mul_tiny (hx : |x| ≤ 2 ^ k) (hy : |y| ≤ (2 ^ (b+k))⁻¹) :
    |x * y| ≤ (2 ^ b)⁻¹ := by
  rw [abs_mul, ← cancel_weight k]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

namespace Error

lemma of_abs (hx : |x| ≤ (2 ^ b)⁻¹) : Error b x :=
  ⟨0, by simpa⟩

lemma zero : Error b 0 := of_abs (by rw [abs_zero]; positivity)

lemma mul_left (hx : Small k x) (hy : Error (b+k) y) : Error b (x*y) := by
  obtain ⟨a,ha⟩ := hx.2
  obtain ⟨z,hz⟩ := hy
  refine ⟨a*z, ?_⟩
  rw [Int.cast_mul, ← ha, mul_assoc, mul_left_comm, ← mul_sub, ← mul_assoc, ← pow_add]
  exact abs_mul_tiny hx.1 hz

lemma mono (hx : Error k x) (h : b ≤ k) : Error b x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using mul_left Small.one hx

lemma add (hx : Error (b+1) x) (hy : Error (b+1) y) : Error b (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨z,hz⟩ := hy
  refine ⟨2 * (a+z), ?_⟩
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_add, ← mul_assoc, ← pow_succ, mul_add, add_sub_add_comm, ← cancel_weight 1 b, pow_one, two_mul]
  exact (abs_add_le ..).trans (add_le_add ha hz)

lemma sum [Fintype ι] {f : ι → ℚ} (hf : ∀ i, Error (b+k) (f i))
    (hc : Fintype.card ι ≤ 2 ^ k) : Error b (∑ i, f i) := by
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice hf
  refine ⟨2^k * ∑ i, z i, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum, ← mul_assoc,
    ← pow_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← cancel_weight k b]
  exact abs_sum_bound (fun i _ => hz i) (by positivity) (by simpa)

end Error


-- === RankCircuits/Modular/Mixture.lean ===




variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

namespace Pure

lemma mono (h : Pure k L t) (hk : k ≤ k') : Pure k' L t := by
  obtain ⟨f,loc,sm,e⟩ := h
  exact ⟨f, loc, fun s x => (sm s x).mono hk, e⟩

lemma pull {a : Y → X} (h : Pure k L t) (ha : M.Local L a) :
    Pure k M (fun y => t (a y)) := by
  obtain ⟨f,loc,sm,e⟩ := h
  exact ⟨fun s y => f s (a y), fun s => (loc s).pull ha,
    fun s _ => sm s _, fun _ => e _⟩

lemma mix (h : Pure k L t) : Mixture k 0 L t :=
  ⟨Unit, inferInstance, fun _ => t, by simp, fun _ => h, by simp⟩

variable [Fintype S]

lemma iff : Pure k L t ↔
    ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
      ∀ x, t x = ∏ s, f s x := by
  simp only [Pure, finprod_eq_prod_of_fintype]

lemma const [Nonempty S] (L : Layout S X) {a : ℚ} (h : Small k a) :
    Pure k L (fun _ => a) := by
  classical
  let s := Classical.arbitrary S
  refine iff.mpr ⟨fun j _ => if s = j then a else 1, fun _ _ _ _ => rfl,
    fun j _ => ?_, fun x => (Fintype.prod_ite_eq s (fun _ => a)).symm⟩
  dsimp only
  split
  · exact h
  · exact Small.one

lemma eq [DecidableEq Y] {a a' : X → Y} (ha : L.Local M a) (ha' : L.Local M a') :
    Pure 0 L (fun x => if a x = a' x then 1 else 0) := by
  classical
  refine iff.mpr ⟨fun s x => if M.rel s (a x) (a' x) then 1 else 0, ?_, ?_, ?_⟩
  · intro s x y he
    exact if_congr
      ⟨fun h => M.trans (M.symm (ha s he)) (M.trans h (ha' s he)),
       fun h => M.trans (ha s he) (M.trans h (M.symm (ha' s he)))⟩ rfl rfl
  · intro s x
    dsimp only
    split
    · exact Small.one
    · exact Small.zero
  · intro x
    have h : a x = a' x ↔ ∀ s, M.rel s (a x) (a' x) :=
      ⟨fun e s => by rw [e]; exact M.refl .., fun e => M.separate e⟩
    simp only [Finset.prod_boole, Finset.mem_univ, forall_true_left, h]

lemma entry (h : Pure k L t) (x : X) : Small (k * Fintype.card S) (t x) := by
  obtain ⟨f,_,sm,e⟩ := iff.mp h
  rw [e, ← Finset.card_univ]
  exact Small.prod (fun s _ => sm s x)

lemma mul (h : Pure k L t) (h' : Pure k' L t') :
    Pure (k+k') L (fun x => t x * t' x) := by
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  obtain ⟨g,loc',sm',e'⟩ := iff.mp h'
  exact iff.mpr ⟨fun s x => f s x * g s x,
    fun s x y h => congrArg₂ _ (loc s x y h) (loc' s x y h),
    fun s x => (sm s x).mul (sm' s x),
    fun x => by rw [e, e', Finset.prod_mul_distrib]⟩

lemma pow (h : Pure k L t) (n : ℕ) : Pure (k*n) (L.pow n) (tpow t n) := by
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  exact iff.mpr ⟨fun s => tpow (f s) n,
    fun s _ _ h => Finset.prod_congr rfl (fun i _ => loc s _ _ (h i)),
    fun s => Small.pow_entries (sm s),
    fun x => by simp only [tpow_apply, e]; rw [Finset.prod_comm]⟩

lemma map [Fintype S'] (h : Pure k L t) (a : S → S') :
    Pure (k * Fintype.card S) (L.map a) t := by
  classical
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  refine iff.mpr ⟨fun j x => ∏ s : {s // a s = j}, f s x,
    fun j x y h => Finset.prod_congr rfl (fun s _ => loc s x y (h s s.property)),
    fun j x => ?_, fun x => (e x).trans (Fintype.prod_fiberwise a (fun s => f s x)).symm⟩
  dsimp only
  refine Small.mono (Small.prod (k := k) ?_) (Nat.mul_le_mul_left k ?_)
  · exact fun s _ => sm s x
  rw [Finset.card_univ]
  exact Fintype.card_subtype_le _

lemma contract [Nonempty S] [Fintype Y] {z : X × Y → ℚ}
    (h : Pure k (L.prod M) z) (hc : Fintype.card Y ≤ 2 ^ b) :
    Pure (k+b) L (fun x => ∑ y, z (x,y)) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simpa using const (k := k+b) L Small.zero
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  let (s : S) := Fintype.ofFinite (M.Leg s)
  refine iff.mpr ⟨fun s x => ∑ᶠ y : M.Leg s, f s (x,y.out),
    fun s _ _ h => finsum_congr (fun y => loc s _ _ ⟨h,M.refl ..⟩), ?_, ?_⟩
  · intro s x
    dsimp only
    rw [finsum_eq_sum_of_fintype]
    refine Small.sum (fun _ _ => sm _ _) ?_
    rw [Finset.card_univ]
    exact (Fintype.card_le_of_surjective (M.coord s)
      (fun y => ⟨_,M.coord_out s y⟩)).trans hc
  · intro x
    simp only [e]
    exact M.sum_factor _ (by simp) (fun s y => f s (x,y))
      fun s _ _ h => loc s _ _ ⟨L.refl ..,h⟩

end Pure

namespace Mixture

lemma mono (h : Mixture k r L t) (hk : k ≤ k') (hr : r ≤ r') : Mixture k' r' L t := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, z, c.trans (pow_le_pow_right₀ one_le_two hr),
    fun i => (p i).mono hk, e⟩

lemma pull {a : Y → X} (h : Mixture k r L t) (ha : M.Local L a) :
    Mixture k r M (fun y => t (a y)) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, _, c, fun i => (p i).pull ha, fun _ => e _⟩

variable [Fintype S]

lemma entry (h : Mixture k r L t) (x : X) :
    Small (k * Fintype.card S + r) (t x) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  rw [e]
  exact Small.sum (fun i _ => (p i).entry x) (by simpa)

lemma mul (h : Mixture k r L t) (h' : Mixture k' r' L t') :
    Mixture (k+k') (r+r') L (fun x => t x * t' x) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  obtain ⟨J,_,z',c',p',e'⟩ := h'
  refine ⟨I × J, inferInstance, _, ?_, fun a => (p a.1).mul (p' a.2), ?_⟩
  · rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul c c'
  · intro x
    dsimp only
    rw [e, e', Finset.sum_mul]
    simp only [Finset.mul_sum, Fintype.sum_prod_type]

lemma map [Fintype S'] (h : Mixture k r L t) (a : S → S') :
    Mixture (k * Fintype.card S) r (L.map a) t := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, z, c, fun i => (p i).map a, e⟩

variable [Nonempty S]

lemma contract [Fintype Y] {f : X × Y → ℚ} (h : Mixture k r (L.prod M) f)
    (hc : Fintype.card Y ≤ 2 ^ b) :
    Mixture (k+b) r L (fun x => ∑ y, f (x,y)) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  refine ⟨I, inferInstance, _, c, fun i => (p i).contract hc, fun x => ?_⟩
  simp only [e]
  exact Finset.sum_comm

lemma padded (h : Mixture k r L t) :
    ∃ z : Fin (2 ^ r) → X → ℚ, (∀ i, Pure k L (z i)) ∧ ∀ x, t x = ∑ i, z i x := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  obtain ⟨a⟩ : Nonempty (I ↪ Fin (2 ^ r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨Function.extend a z (fun _ _ => 0), fun i => ?_, ?_⟩
  · by_cases hi : ∃ j, a j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [a.injective.extend_apply]
      exact p j
    · rw [Function.extend_apply' _ _ _ hi]
      exact Pure.const L Small.zero
  · intro x
    apply (e x).trans
    refine Fintype.sum_of_injective a a.injective _ _ ?_ ?_
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi]
    · intro i
      rw [a.injective.extend_apply]

end Mixture


-- === RankCircuits/Modular/Approx.lean ===





variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

lemma applyK_eq [Fintype Y] (f : X × Y → ℚ) (u : Y → ℚ) (x : X) :
    applyK f u x = ∑ y, f (x,y) * u y := by
  rw [applyK, finsum_eq_sum_of_fintype]

namespace Approx

lemma mono (h : Approx b k r L t M u) (hb : b' ≤ b) (hk : k ≤ k') (hr : r ≤ r') :
    Approx b' k' r' L t M u := by
  obtain ⟨f,m,e⟩ := h
  exact ⟨f, m.mono hk hr, fun x => (e x).mono hb⟩

variable {X' Y' : Type} {L' : Layout S X'} {M' : Layout S Y'}

lemma pull [Finite Y] [Finite Y'] {a : X' → X}
    (h : Approx b k r L t M u) (ha : L'.Local L a)
    (e : Y' ≃ Y) (he : M'.Local M e) :
    Approx b k r L' (t ∘ a) M' (u ∘ e) := by
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Y'
  obtain ⟨f,m,h⟩ := h
  have hh : (L'.prod M').Local (L.prod M) (fun p => (a p.1, e p.2)) :=
    fun s _ _ h => ⟨ha s h.1, he s h.2⟩
  refine ⟨_, m.pull hh, fun x => ?_⟩
  simpa only [Function.comp_apply, applyK_eq, ← e.sum_comp] using h (a x)

lemma pull_eq [Finite Y] [Finite Y'] {t' : X' → ℚ} {u' : Y' → ℚ}
    (h : Approx b k r L t M u)
    (a : X' → X) (ha : L'.Local L a) (e : Y' ≃ Y) (he : M'.Local M e)
    (ht : ∀ x, t' x = t (a x)) (hu : ∀ y, u' y = u (e y)) :
    Approx b k r L' t' M' u' := by
  rw [funext ht, funext hu]
  exact h.pull ha e he

lemma map [Fintype S] [Fintype S'] (h : Approx b k r L t M u)
    (a : S → S') :
    Approx b (k * Fintype.card S) r (L.map a) t (M.map a) u := by
  obtain ⟨f,m,h⟩ := h
  exact ⟨f, by rw [← Layout.map_prod]; exact m.map a, h⟩

variable [Fintype S] [Fintype Y]

lemma spectator [Fintype Z] {d : ℕ} (h : Approx (b + d) k r L t M u)
    (N : Layout S Z) (hv : ∀ z, Small d (v z)) :
    Approx b k r (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  classical
  obtain ⟨f,m,e⟩ := h
  let A := (L.prod N).prod (M.prod N)
  have h₀ : A.Local (L.prod M) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have h₁ : A.Local N (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have h₂ : A.Local N (fun p => p.2.2) := fun _ _ _ h => h.2.2
  refine ⟨_, (m.pull h₀).mul (Pure.eq h₁ h₂).mix, ?_⟩
  rintro ⟨x,z⟩
  rw [applyK_eq, Fintype.sum_prod_type]
  simp only [tmul_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Fintype.sum_ite_eq,
    ← mul_assoc, ← Finset.sum_mul]
  rw [← sub_mul, mul_comm, ← applyK_eq]
  exact Error.mul_left (hv z) (e x)

lemma spectator_left [Fintype Z] {d : ℕ} (h : Approx (b + d) k r L t M u)
    (N : Layout S Z) (hv : ∀ z, Small d (v z)) :
    Approx b k r (N.prod L) (tmul v t) (N.prod M) (tmul v u) :=
  (h.spectator N hv).pull_eq Prod.swap (fun _ _ _ h => ⟨h.2,h.1⟩)
    (Equiv.prodComm Z Y) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => mul_comm ..)

variable [Nonempty S] [Fintype Z]

lemma trans {d : ℕ} (h : Approx (b+1) k r L t M u)
    (h' : Approx (b+1+d+(k*Fintype.card S+r)) k' r' M u N v)
    (hc : Fintype.card Y ≤ 2 ^ d) :
    Approx b (k+k'+d) (r+r') L t N v := by
  obtain ⟨f,m,e⟩ := h
  obtain ⟨g,m',e'⟩ := h'
  have h₁ : ((L.prod N).prod M).Local (L.prod M) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1,h.2⟩
  have h₂ : ((L.prod N).prod M).Local (M.prod N) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((m.pull h₁).mul (m'.pull h₂)).contract hc, fun x => ?_⟩
  rw [← sub_add_sub_cancel (t x) (applyK f u x)]
  apply (e x).add
  rw [applyK_eq, applyK_eq]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun z y => f (x,y) * (g (y,z) * v z)),
    ← Finset.sum_sub_distrib]
  apply Error.sum _ hc
  intro y
  rw [← Finset.mul_sum, ← applyK_eq, ← mul_sub]
  exact Error.mul_left (m.entry _) (e' y)

lemma trans_scale {n c d : ℕ} (hn : 0 < n)
    (h : Approx ((b+1)*n) (k*n) (n/(c*2)) L t M u)
    (h' : Approx ((b+d+k*Fintype.card S+2)*n) (k'*n) (n/(c*2)) M u N v)
    (hc : Fintype.card Y ≤ 2 ^ (d*n)) :
    Approx (b*n) ((k+k'+d)*n) (n/c) L t N v := by
  rw [add_mul, add_mul]
  exact (trans (b := b*n)
    (h.mono (by rw [add_mul]; omega) le_rfl le_rfl)
    (h'.mono (by
      rw [mul_right_comm k, add_mul, add_mul, add_mul]
      have := Nat.div_le_self n (c*2)
      omega) le_rfl le_rfl)
    hc).mono le_rfl le_rfl (by rw [← Nat.div_div_eq_div_mul]; omega)

end Approx


-- === RankCircuits/Modular/Calculus.lean ===





open Filter

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

lemma card_words (X : Type*) [Fintype X] (n : ℕ) :
    Fintype.card (Fin n → X) ≤ 2 ^ (Fintype.card X * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

namespace Comparison

lemma get (h : Comparison L t M u) (b : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      Approx (b*n) (k*n) (n/c) (L.pow n) (tpow t n) (M.pow n) (tpow u n) := by
  obtain ⟨k,h⟩ := h (max b c) (lt_of_lt_of_le hc (le_max_right ..))
  exact ⟨k, h.mono fun _ a => a.mono (Nat.mul_le_mul_right _ (le_max_left ..)) le_rfl
    (Nat.div_le_div_left (le_max_right ..) hc)⟩

variable [Finite S]

lemma map [Finite S'] (h : Comparison L t M u) (a : S → S') :
    Comparison (L.map a) t (M.map a) u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite S'
  intro c hc
  obtain ⟨k,h⟩ := h c hc
  refine ⟨k * Fintype.card S, h.mono fun n hn => ?_⟩
  simpa only [Layout.pow, Layout.map_pi, mul_right_comm k n] using hn.map a

lemma of_pure [Finite Y] (u : Y → ℚ) {f : X × Y → ℚ}
    (hf : Pure k (L.prod M) f) :
    Comparison L (applyK f u) M u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  intro c _
  refine ⟨k, Eventually.of_forall fun n => ?_⟩
  have ha : ((L.pow n).prod (M.pow n)).Local ((L.prod M).pow n)
      (fun p i => (p.1 i, p.2 i)) :=
    fun _ _ _ h i => ⟨h.1 i,h.2 i⟩
  refine ⟨_, ((hf.pow n).pull ha).mix.mono le_rfl (Nat.zero_le _), fun x => ?_⟩
  simp only [tpow_apply, applyK_eq, Fintype.prod_sum, Finset.prod_mul_distrib, sub_self]
  exact Error.zero

variable [Nonempty S]

lemma trans [Finite Y] [Finite Z] (h : Comparison L t M u) (h' : Comparison M u N v) :
    Comparison L t N v := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  intro c hc
  have hc' : 0 < c*2 := by positivity
  obtain ⟨k,h⟩ := h.get (c+1) hc'
  obtain ⟨k',h'⟩ := h'.get (c+Fintype.card Y+k*Fintype.card S+2) hc'
  refine ⟨k+k'+Fintype.card Y, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h, h'] with n hn a a'
  exact Approx.trans_scale hn a a' (card_words Y n)

variable [Finite X]

private lemma scale_down (L : Layout S X) (t : X → ℚ)
    {a : ℚ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    Comparison L (fun x => t x * a) L t := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite X
  obtain ⟨k,hk⟩ := bound_exists t
  intro c _
  refine ⟨c+k, Eventually.of_forall fun n => ?_⟩
  obtain ⟨z,hz,e⟩ := Small.round_unit ((c+k)*n)
    (pow_nonneg h₀ n) (pow_le_one₀ h₀ h₁)
  let A := L.pow n
  refine ⟨_, ((Pure.const _ hz).mul (Pure.eq (A.local_fst A) (A.local_snd A))).mix.mono
    le_rfl (Nat.zero_le _), fun x => ?_⟩
  simp only [applyK_eq, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Fintype.sum_ite_eq,
    tpow_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm z, ← mul_sub]
  rw [add_mul] at e
  exact Error.of_abs (abs_mul_tiny (abs_tpow_bound hk x) e)

lemma of_res [Finite Y] (h : M.Res u L t) : Comparison L t M u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,loc,eg⟩ := hf.factor_all
  obtain ⟨d,hd,hw⟩ := Whole.clear (fun z : S × (Y × X) => g z.1 z.2)
  obtain ⟨k,hk⟩ := Small.exists_forall hw
  let D := (d : ℚ) ^ Fintype.card S
  have hD : 1 ≤ D := one_le_pow₀ (by exact_mod_cast hd)
  have pD : 0 < D := zero_lt_one.trans_le hD
  let f' (p : X × Y) := f p.swap * D
  have hf' : Pure k (L.prod M) f' := Pure.iff.mpr
    ⟨fun s p => g s p.swap * d,
      fun s _ _ h => congrArg₂ _ (loc s _ _ ⟨h.2,h.1⟩) rfl,
      fun s p => hk (s,p.swap),
      fun p => by simp only [f', D, eg, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ]⟩
  have eqt : t = fun x => applyK f' u x * D⁻¹ := by
    funext x
    rw [e, finsum_eq_sum_of_fintype, applyK_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp only [f', Prod.swap]
    rw [mul_comm _ (u y), ← mul_assoc, mul_inv_cancel_right₀ pD.ne']
  rw [eqt]
  exact trans (scale_down L _ (inv_nonneg.mpr pD.le) (inv_le_one_of_one_le₀ hD))
    (of_pure u hf')

lemma refl (L : Layout S X) (t : X → ℚ) : Comparison L t L t :=
  of_res (L.res_refl t)

lemma scalar (L : Layout S X) (t : X → ℚ) (d : ℚ) :
    Comparison L (fun x => t x * d) L t :=
  of_res (Layout.res_mul t (L.pure_const d))

lemma unscale (L : Layout S X) (t : X → ℚ) {d : ℚ} (hd : d ≠ 0) :
    Comparison L t L (fun x => t x * d) := by
  simpa only [mul_inv_cancel_right₀ hd] using scalar L (fun x => t x * d) d⁻¹

variable [Finite Y] [Finite Z]

lemma swap (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (u : Y → ℚ) :
    Comparison (L.prod M) (tmul t u) (M.prod L) (tmul u t) := by
  have e : tmul t u = fun p => tmul u t p.swap := funext fun _ => mul_comm ..
  rw [e]
  exact of_res (Layout.res_pull _ (fun _ _ _ h => ⟨h.2,h.1⟩))

omit [Nonempty S] [Finite X] in
private lemma spectator_small (h : Comparison L t M u) (N : Layout S Z)
    (hv : ∀ z, Small k (v z)) :
    Comparison (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  intro c hc
  obtain ⟨d,h⟩ := h.get (c+k) hc
  refine ⟨d, h.mono fun n hn => ?_⟩
  rw [add_mul] at hn
  refine (hn.spectator (N.pow n) (Small.pow_entries hv)).pull_eq
    (Equiv.arrowProdEquivProdArrow (Fin n) _ _)
    (fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩)
    (Equiv.arrowProdEquivProdArrow (Fin n) _ _)
    (fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩)
    (fun _ => Finset.prod_mul_distrib)
    (fun _ => Finset.prod_mul_distrib)

lemma spectator (h : Comparison L t M u) (N : Layout S Z) (v : Z → ℚ) :
    Comparison (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  obtain ⟨d,hd,hw⟩ := Whole.clear v
  obtain ⟨k,hk⟩ := Small.exists_forall hw
  refine (unscale _ _ (show (d : ℚ) ≠ 0 by positivity)).trans
    (trans ?_ (scalar _ _ d))
  simp only [tmul_apply, mul_assoc]
  exact h.spectator_small (v := fun z => v z * d) N hk

lemma spectator_left (h : Comparison L t M u) (N : Layout S Z) (v : Z → ℚ) :
    Comparison (N.prod L) (tmul v t) (N.prod M) (tmul v u) :=
  (swap _ _ _ _).trans ((h.spectator N v).trans (swap _ _ _ _))

lemma tmul {A : Type} [Finite A] {P : Layout S A} {w : A → ℚ}
    (h : Comparison L t M u) (h' : Comparison N v P w) :
    Comparison (L.prod N) (tmul t v) (M.prod P) (tmul u w) :=
  (h.spectator N v).trans (h'.spectator_left M u)

end Comparison


-- === Comparison.ne_zero ===
lemma Comparison.ne_zero [Finite S] [Nonempty S] [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y} {t : X → ℚ} {u : Y → ℚ}
    (h : Comparison L t M u) (ht : t ≠ 0) : u ≠ 0 := by
  let := Fintype.ofFinite Y
  rintro rfl
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨_,a⟩ := ((Comparison.scalar L t (t x)⁻¹).trans h) 1 Nat.zero_lt_one
  obtain ⟨n,hn,f,_,e⟩ := ((eventually_ge_atTop 1).and a).exists
  have : NeZero n := ⟨by omega⟩
  have hz (y : Fin n → Y) : tpow (0 : Y → ℚ) n y = 0 := by
    simp [NeZero.ne n]
  have hbad : Error 1 1 := by
    simpa only [applyK_eq, hz, mul_zero, Finset.sum_const_zero, sub_zero,
      tpow_apply, mul_inv_cancel₀ (show t x ≠ 0 from hx), Finset.prod_const_one]
      using (e (fun _ => x)).mono (show 1 ≤ 1*n by omega)
  obtain ⟨z,hz⟩ := hbad
  rw [pow_one, abs_le] at hz
  have lo : (0:ℚ) < z := by linarith only [hz]
  have hi : (z:ℚ) < 1 := by linarith only [hz]
  norm_cast at lo hi
  omega


end Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.Mod