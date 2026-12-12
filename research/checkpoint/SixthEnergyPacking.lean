import Mathlib

/-!
对任意有限自然数指标集及任意自然数值函数，给出从两项、三项取值表到
六阶加法能量的估计。两个输入分别控制重复指标行和七个已知位置的补全数。
主结论见 `control`，其余位置可任意跨越等号两侧。
-/

namespace SixthEnergyPacking

open Finset
open scoped Classical

abbrev Slot := Fin 6 ⊕ Fin 6
abbrev Row (P : Finset ℕ) := (Fin 6 → ↥P) × (Fin 6 → ↥P)

variable {P Q : Finset ℕ} {X : ℕ → ℕ} {L R C m k : ℕ} {s : Finset Slot}

def entry (x : Row P) : Slot → ↥P := Sum.elim x.1 x.2

def project (s : Finset Slot) (x : Row P) (j : ↥s) := entry x j

def collisions (P : Finset ℕ) (X : ℕ → ℕ) : Finset (Row P) :=
  univ.filter fun x => (∑ i, X (x.1 i)) = ∑ i, X (x.2 i)

def Valid (P : Finset ℕ) (X : ℕ → ℕ) (D : Finset (Row P)) : Prop :=
  ∀ x ∈ D, x ∈ collisions P X ∧ Function.Injective (entry x)

/-- R 控制有重复指标的行数。C 控制十二个指标互异时任意七位置的补全数。 -/
structure Bounds (P : Finset ℕ) (X : ℕ → ℕ) (R C : ℕ) : Prop where
  repeated : ((collisions P X).filter fun x => ¬ Function.Injective (entry x)).card ≤ R
  seventh : ∀ {D : Finset (Row P)}, Valid P X D → ∀ s : Finset Slot, s.card = 6 →
    ∀ (x : Row P) (j : Slot), j ∉ s → ∀ p : ↥P,
      (D.filter fun y => project s y = project s x ∧ entry y j = p).card ≤ C

section Fourier

/-- 指定的若干位置限制到同一子集，其余位置仍能从整个指标集中选取。 -/
def restricted (P Q : Finset ℕ) (X : ℕ → ℕ) (s : Finset Slot) : Finset (Row P) := by
  classical
  exact (collisions P X).filter (fun x => ∀ i ∈ s, (entry x i : ℕ) ∈ Q)

variable [NeZero L]

private def signed {L : ℕ} (X : ℕ → ℕ) (i : Slot) (p : ℕ) : ZMod L :=
  Sum.elim (fun _ => ((X p : ℕ) : ZMod L)) (fun _ => -((X p : ℕ) : ZMod L)) i

noncomputable def wave (P : Finset ℕ) (X : ℕ → ℕ) (t : ZMod L) : ℂ :=
  ∑ p ∈ P, ZMod.stdAddChar (((X p : ℕ):ZMod L)*t)

private noncomputable def factor (P : Finset ℕ) (X : ℕ → ℕ) (t : ZMod L) (i : Slot) : ℂ :=
  ∑ p ∈ P, ZMod.stdAddChar (signed X i p*t)

private theorem factor_cases (P : Finset ℕ) (X : ℕ → ℕ) (t : ZMod L) (i : Fin 6) :
    factor P X t (Sum.inl i) = wave P X t ∧
    factor P X t (Sum.inr i) = (starRingEnd ℂ) (wave P X t) := by
  refine ⟨rfl, ?_⟩
  simp only [factor, signed, Sum.elim_inr, neg_mul, AddChar.map_neg_eq_conj, wave, map_sum]

private theorem factor_norm (P : Finset ℕ) (X : ℕ → ℕ) (t : ZMod L) (i : Slot) :
    ‖factor P X t i‖ = ‖wave P X t‖ := by
  cases i with
  | inl j => rw [(factor_cases P X t j).1]
  | inr j => rw [(factor_cases P X t j).2, Complex.norm_conj]

private theorem phase_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod L) :
    ∏ i ∈ s, ZMod.stdAddChar (f i) = ZMod.stdAddChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, AddChar.map_add_eq_mul]

private theorem delta (a : ZMod L) :
    (∑ t : ZMod L, ZMod.stdAddChar (a*t)) = if a = 0 then (L:ℂ) else 0 := by
  by_cases h : a = 0
  · simp [h, ZMod.card]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L h)

omit [NeZero L] in
private theorem no_wrap (x : Row P) (hl : 6*P.sup X < L) :
    (∑ i : Slot, (signed X i (entry x i) : ZMod L)) = 0 ↔ x ∈ collisions P X := by
  let u (v : Fin 6 → ↥P) := ∑ i, X (v i)
  have h (v : Fin 6 → ↥P) : u v < L := by
    calc
      _ ≤ ∑ _i : Fin 6, P.sup X := sum_le_sum fun i _ => le_sup (f := X) (v i).property
      _ = 6*P.sup X := by simp
      _ < _ := hl
  simp only [Fintype.sum_sum_type, signed, entry, Sum.elim_inl, Sum.elim_inr,
    sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero, ← Nat.cast_sum, collisions,
    mem_filter, mem_univ, true_and]
  change ((u x.1 : ℕ):ZMod L) = (u x.2 : ZMod L) ↔ u x.1 = u x.2
  constructor
  · intro he
    simpa only [ZMod.val_natCast_of_lt (h _)] using congrArg ZMod.val he
  · exact fun he => congrArg (Nat.cast : ℕ → ZMod L) he

private theorem expanded (hsub : Q ⊆ P) (s : Finset Slot) (t : ZMod L) :
    (∏ i : Slot, if i ∈ s then factor Q X t i else factor P X t i) =
      ∑ x : Row P, if ∀ i ∈ s, (entry x i : ℕ) ∈ Q then
        ZMod.stdAddChar ((∑ i : Slot, signed X i (entry x i))*t) else 0 := by
  classical
  let f (i : Slot) (p : ℕ) :=
    if i ∈ s → p ∈ Q then ZMod.stdAddChar (signed X i p*t) else 0
  have hfac (i : Slot) : (if i ∈ s then factor Q X t i else factor P X t i) =
      ∑ p : ↥P, f i p := by
    rw [sum_coe_sort P (f i)]
    by_cases hi : i ∈ s
    · simp only [hi, ite_true, f, true_implies, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr hsub, factor]
    · simp [hi, f, factor]
  simp_rw [hfac]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 6) (↥P)) _ _ ?_
  intro y
  let x : Row P := Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 6) (↥P) y
  have he (i : Slot) : entry x i = y i := by cases i <;> rfl
  change (∏ i, f i (y i)) = if ∀ i ∈ s, (entry x i : ℕ) ∈ Q then
    ZMod.stdAddChar ((∑ i : Slot, signed X i (entry x i))*t) else 0
  simp only [he]
  split
  · rename_i h
    rw [sum_mul, ← phase_prod]
    refine prod_congr rfl fun i _ => ?_
    exact ite_eq_left (h i)
  · rename_i h
    push Not at h
    obtain ⟨i, hi, hq⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [f, hi, hq])

private theorem orthogonality (hsub : Q ⊆ P) (s : Finset Slot) (hl : 6*P.sup X < L) :
    (L:ℂ)*(restricted P Q X s).card =
      ∑ t : ZMod L, ∏ i : Slot, if i ∈ s then factor Q X t i else factor P X t i := by
  classical
  simp_rw [expanded hsub s]
  rw [sum_comm]
  let T := restricted P Q X s
  have ht : (L:ℂ)*T.card = ∑ x : Row P, if x ∈ T then (L:ℂ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  rw [ht]
  refine sum_congr rfl fun x _ => ?_
  simp only [T, restricted, mem_filter]
  by_cases h : ∀ i ∈ s, (entry x i : ℕ) ∈ Q
  · simp only [and_iff_left h, ite_eq_left h, delta, no_wrap x hl]
  · rw [ite_eq_right (fun hh => h hh.2)]
    simp only [ite_eq_right h, sum_const_zero]

/-- 离散字符的完整十二阶矩恰好等于碰撞数乘模数。 -/
theorem full (P : Finset ℕ) (hl : 6*P.sup X < L) :
    (L:ℝ)*(collisions P X).card = ∑ t : ZMod L, ‖wave P X t‖^12 := by
  have h := orthogonality (P := P) Subset.rfl ∅ hl
  have he : restricted P P X ∅ = collisions P X := by simp [restricted]
  rw [he] at h
  apply Complex.ofReal_injective
  push_cast
  rw [h]
  refine sum_congr rfl fun t _ => ?_
  simp only [notMem_empty, ite_false, Fintype.prod_sum_type, (factor_cases P X t _).1,
    (factor_cases P X t _).2, prod_const, card_univ, Fintype.card_fin]
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  ring

/-- 在循环群中指定若干项带符号和可以落入的值。 -/
noncomputable def bucket (P : Finset ℕ) (X : ℕ → ℕ) (s : Finset Slot) (T : Finset (ZMod L)) :=
  (univ : Finset (↥s → ↥P)).filter fun u =>
    (∑ i : ↥s, (signed X i (u i) : ZMod L)) ∈ T

noncomputable def series (T : Finset (ZMod L)) (t : ZMod L) : ℂ :=
  ∑ b ∈ T, ZMod.stdAddChar ((-b)*t)

private theorem match_one (T : Finset (ZMod L)) (a : ZMod L) :
    (∑ t : ZMod L, series T t * ZMod.stdAddChar (a*t)) =
    if a ∈ T then (L:ℂ) else 0 := by
  simp only [series,sum_mul,← AddChar.map_add_eq_mul,← add_mul]
  rw [sum_comm]
  simp only [delta,neg_add_eq_zero]
  simp

theorem orthogonal (P : Finset ℕ) (X : ℕ → ℕ) (s : Finset Slot) (T : Finset (ZMod L)) :
    (L:ℂ)*(bucket P X s T).card =
      ∑ t : ZMod L, series T t * ∏ i : ↥s, factor P X t i := by
  let key (u : ↥s → ↥P) := ∑ i : ↥s, (signed X i (u i) : ZMod L)
  have hex (t : ZMod L) : (∏ i : ↥s, factor P X t i) =
      ∑ u : ↥s → ↥P, ZMod.stdAddChar (key u*t) := by
    have hf (i : ↥s) : factor P X t i =
        ∑ p : ↥P, ZMod.stdAddChar (signed X i p*t) :=
      (sum_coe_sort P (fun p => ZMod.stdAddChar (signed X i p*t))).symm
    simp_rw [hf]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [phase_prod]
    simp only [key,sum_mul]
  simp_rw [hex,mul_sum]
  rw [sum_comm]
  simp only [match_one]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

end Fourier

/-- 指定若干位置的一行取值，保留这些位置原有的正负号。 -/
def key (X : ℕ → ℕ) (L : ℕ) (u : ↥s → ↥P) : ZMod L :=
  ∑ i : ↥s, signed X i (u i)

variable {T : Finset (↥s → ↥P)}

abbrev Letters (T : Finset (↥s → ↥P)) (m : ℕ) := Fin m → ↥T

def total (X : ℕ → ℕ) (L : ℕ) (U : Letters T m) : ZMod L := ∑ b, key X L (U b).val

def pairs (T : Finset (↥s → ↥P)) (m : ℕ) (X : ℕ → ℕ) (L : ℕ) :=
  (univ : Finset (Letters T m × Letters T m)).filter fun z =>
    total X L z.1 = total X L z.2

private def flat (e : Fin 6 ≃ Fin m × ↥s) (U : Letters T m) (i : Fin 6) : ↥P :=
  (U (e i).1).val (e i).2

private theorem flat_inj (e : Fin 6 ≃ Fin m × ↥s) :
    Function.Injective (flat (T := T) e) := by
  intro U V h
  funext b
  apply Subtype.ext
  funext j
  simpa only [flat,Equiv.apply_symm_apply] using congrFun h (e.symm (b,j))

private def keep (e : Fin 6 ≃ Fin m × ↥s) (i : Fin 6) := (e i).2.val.isLeft

/-- 负号位置在两个副本之间交换，使等式仍然有六个正项、六个负项。 -/
private def arrange (e : Fin 6 ≃ Fin m × ↥s) (z : Letters T m × Letters T m) : Row P :=
  (fun i => if keep e i then flat e z.1 i else flat e z.2 i,
   fun i => if keep e i then flat e z.2 i else flat e z.1 i)

private theorem arrange_inj (e : Fin 6 ≃ Fin m × ↥s) :
    Function.Injective (arrange (T := T) e) := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  apply Prod.ext <;> apply flat_inj e <;> funext i
  · by_cases hi : keep e i
    · simpa only [ite_eq_left hi] using congrFun h₁ i
    · simpa only [ite_eq_right hi] using congrFun h₂ i
  · by_cases hi : keep e i
    · simpa only [ite_eq_left hi] using congrFun h₂ i
    · simpa only [ite_eq_right hi] using congrFun h₁ i

private theorem arrange_mem (hl : 6*P.sup X < L) (e : Fin 6 ≃ Fin m × ↥s)
    {z : Letters T m × Letters T m} (hz : z ∈ pairs T m X L) :
    arrange e z ∈ collisions P X := by
  apply (no_wrap _ hl).mp
  refine Eq.trans ?_ (sub_eq_zero.mpr (mem_filter.mp hz).2)
  let f (v : Letters T m) (p : Fin m × ↥s) : ZMod L :=
    signed X p.2 ((v p.1).val p.2)
  have hf (v : Letters T m) : total X L v = ∑ i, f v (e i) := by
    rw [Equiv.sum_comp e (f v),Fintype.sum_prod_type]
    rfl
  rw [hf,hf,Fintype.sum_sum_type,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases h : (e i).2 with ⟨a|a,_⟩ <;>
    simp [entry,arrange,keep,flat,f,signed,h] <;> abel

private def side (e : Fin 6 ≃ Fin m × ↥s) (i : Fin 6) : Slot :=
  if keep e i then Sum.inl i else Sum.inr i

private def mask (e : Fin 6 ≃ Fin m × ↥s) := univ.image (side e)

private theorem mask_card (e : Fin 6 ≃ Fin m × ↥s) : (mask e).card = 6 := by
  have h : Function.LeftInverse (Sum.elim id id) (side e) := by
    intro i
    unfold side
    split <;> rfl
  rw [mask,card_image_of_injective _ h.injective]
  simp

private theorem fixed (e : Fin 6 ≃ Fin m × ↥s) (z : Letters T m × Letters T m) :
    project (mask e) (arrange e z) = project (mask e) (arrange e (z.1,z.1)) := by
  funext i
  obtain ⟨j,_,hj⟩ := mem_image.mp i.property
  simp only [project,← hj,side,arrange,entry]
  by_cases h : keep e j <;> simp [h]

/-- 知道六个位置的投影落在表 B 内，另外指定一个指标后最多有 C 种补全。 -/
theorem six_choice (bounds : Bounds P X R C)
    {D : Finset (Row P)} (hv : Valid P X D) (hs : s.card = 6)
    (B : Finset (↥s → ↥P)) (hb : ∀ y ∈ D, project s y ∈ B) :
    D.card ≤ C*P.card*B.card := by
  have hc : 0 < sᶜ.card := by rw [card_compl,hs]; simp [Slot]
  obtain ⟨j,hj⟩ := card_pos.mp hc
  refine card_le_mul_card_image_of_maps_to (f := project s) hb _ ?_
  intro u _
  let A := D.filter fun y => project s y = u
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with he|⟨x,hx'⟩
  · simp [he]
  rw [show P.card = (univ : Finset ↥P).card by simp]
  refine card_le_mul_card_image_of_maps_to (f := fun y => entry y j) (fun _ _ => mem_univ _) C ?_
  intro p _
  refine (card_le_card ?_).trans (bounds.seventh hv s hs x j (mem_compl.mp hj) p)
  intro y hy
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  obtain ⟨hd,hyu⟩ := mem_filter.mp hy'
  exact mem_filter.mpr ⟨hd,hyu.trans (mem_filter.mp hx').2.symm,he⟩

/-- 每份名单含任意多个有序取值。重复 m 次后共有六项。
即使这些位置跨等号两侧，仍只损失一个自由指标。 -/
theorem pairs_le (bounds : Bounds P X R C)
    (hl : 6*P.sup X < L) (hm : m*s.card = 6) (T : Finset (↥s → ↥P)) :
    (pairs T m X L).card ≤ R + C*P.card*T.card^m := by
  let e : Fin 6 ≃ Fin m × ↥s := Fintype.equivOfCardEq (by simp [hm])
  let S := (pairs T m X L).image (arrange e)
  let D := S.filter fun y => Function.Injective (entry y)
  have hS : S ⊆ collisions P X := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact arrange_mem hl e hz
  have hv : Valid P X D := fun _ h => ⟨hS (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  let B := (univ : Finset (Letters T m)).image fun u => project (mask e) (arrange e (u,u))
  have hb : ∀ y ∈ D, project (mask e) y ∈ B := by
    intro y h
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
    exact mem_image.mpr ⟨z.1,mem_univ _,(fixed e z).symm⟩
  have hc : B.card ≤ T.card^m := card_image_le.trans_eq (by simp [Letters])
  have hd := (six_choice bounds hv (mask_card e) B hb).trans (Nat.mul_le_mul_left _ hc)
  have hr : (S.filter fun x => ¬ Function.Injective (entry x)).card ≤ R :=
    (card_le_card (filter_subset_filter _ hS)).trans (bounds.repeated)
  have hcard : S.card = (pairs T m X L).card := card_image_of_injective _ (arrange_inj e)
  rw [← hcard,← card_filter_add_card_filter_not (s := S) (fun x => Function.Injective (entry x)),
    add_comm]
  exact Nat.add_le_add hr hd

section Moment

variable [NeZero L]

noncomputable def signal (X : ℕ → ℕ) (T : Finset (↥s → ↥P)) (t : ZMod L) : ℂ :=
  ∑ u : ↥T, ZMod.stdAddChar (key X L u.val*t)

private theorem expand (X : ℕ → ℕ) (m : ℕ) (T : Finset (↥s → ↥P)) (t : ZMod L) :
    signal X T t ^ m = ∑ u : Letters T m, ZMod.stdAddChar (total X L u*t) := by
  have h : signal X T t ^ m = ∏ _b : Fin m, signal X T t := by simp
  rw [h]
  unfold signal
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [phase_prod]
  simp only [total,sum_mul]

/-- 两项名单取六阶矩，三项名单取四阶矩。重数由名单中的有序取值保留。 -/
theorem moment (X : ℕ → ℕ) (L m : ℕ) [NeZero L] (T : Finset (↥s → ↥P)) :
    (∑ t : ZMod L, ‖signal X T t‖^(2*m)) = (L:ℝ)*(pairs T m X L).card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have h (t : ZMod L) : ((‖signal X T t‖^(2*m) : ℝ):ℂ) =
      ∑ z : Letters T m × Letters T m,
        ZMod.stdAddChar ((total X L z.1 - total X L z.2)*t) := by
    rw [Nat.mul_comm 2 m,pow_mul,← norm_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
      expand,Fintype.sum_prod_type,map_sum,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,sub_mul,sub_eq_add_neg]
  simp_rw [h]
  rw [sum_comm]
  simp only [delta,sub_eq_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

omit [NeZero L] in
private theorem count_on (hl : 6*P.sup X < L) (T : Finset (↥s → ↥P))
    {D : Finset (Row P)} (hd : D ⊆ collisions P X)
    (ht : ∀ x ∈ D, project s x ∈ T) :
    D.card ≤ ∑ u : ↥T, (bucket P X sᶜ {-(key X L u.val)}).card := by
  rw [sum_coe_sort T (fun u => (bucket P X sᶜ {-(key X L u)}).card),
    card_eq_sum_card_fiberwise (f := project s) ht]
  refine sum_le_sum fun u _ => ?_
  refine card_le_card_of_injOn (project sᶜ) ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr ?_⟩
    rw [← h₂]
    let f (i : Slot) : ZMod L := signed X i (entry x i)
    change ∑ i : ↥sᶜ, f i = -(∑ i : ↥s, f i)
    have hz : ∑ i, f i = 0 := (no_wrap x hl).mpr (hd h₁)
    rw [← sum_add_sum_compl s f] at hz
    rw [sum_coe_sort s f,sum_coe_sort sᶜ f]
    exact (neg_eq_of_add_eq_zero_right hz).symm
  intro x hx y hy hxy
  have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have he (i : Slot) : entry x i = entry y i := by
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · exact congrFun hxy ⟨i,mem_compl.mpr hi⟩
  exact Prod.ext (funext fun i => he (.inl i)) (funext fun i => he (.inr i))

/-- 任意表的指标函数和其余位置的字符和相乘，再对频率求和。 -/
theorem restricted_count (hl : 6*P.sup X < L) (T : Finset (↥s → ↥P))
    {D : Finset (Row P)} (hd : D ⊆ collisions P X)
    (ht : ∀ x ∈ D, project s x ∈ T) :
    (L:ℝ)*D.card ≤ ∑ t : ZMod L, ‖signal X T t‖ * ‖wave P X t‖^(12-s.card) := by
  let n (u : ↥T) := (bucket P X sᶜ {-(key X L u.val)}).card
  have hh : (L:ℂ)*(∑ u : ↥T, n u) =
      ∑ t : ZMod L, signal X T t * ∏ i : ↥sᶜ, factor P X t i := by
    simp only [n,Nat.cast_sum,mul_sum,orthogonal,series,sum_singleton,neg_neg]
    rw [sum_comm]
    simp only [signal,sum_mul]
  have h := congrArg (fun z : ℂ => ‖z‖) hh
  simp only [norm_mul,Complex.norm_natCast] at h
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count_on hl T hd ht))
    (Nat.cast_nonneg L : (0:ℝ) ≤ L)).trans (h.trans_le ((norm_sum_le _ _).trans_eq ?_))
  exact sum_congr rfl fun t _ => by
    simp [norm_prod,factor_norm,card_compl,Slot]

private theorem balance {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m*k = 6) :
    b*a^(12-k) ≤ a^12 + b^(2*m) := by
  have hmk : k*(2*m) = 12 := by
    rw [← mul_assoc,mul_comm k, mul_assoc, mul_comm k m,hm]
    decide
  have hm' : 1 ≤ 2*m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
  have he : 12-k = k*(2*m-1) := by rw [Nat.mul_sub,hmk,mul_one]
  rw [he,pow_mul]
  rcases le_total b (a^k) with h|h
  · refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
    rw [← pow_succ',Nat.sub_add_cancel hm',← pow_mul,hmk]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hb) ?_
  rw [← pow_succ',Nat.sub_add_cancel hm']
  exact le_add_of_nonneg_left (by positivity)

/-- 表的大小不需要逐个坐标分解。对任意整数放大系数，得到碰撞数的可吸收上界。 -/
theorem list_bound (bounds : Bounds P X R C)
    (hm : m*s.card = 6) (T : Finset (↥s → ↥P)) (r : ℕ)
    {D : Finset (Row P)} (hd : D ⊆ collisions P X)
    (ht : ∀ x ∈ D, project s x ∈ T) :
    r*D.card ≤ (collisions P X).card +
      r^(2*m)*(R + C*P.card*T.card^m) := by
  let q := 6*P.sup X+1
  have hq : 6*P.sup X < q := Nat.lt_succ_self _
  let _ : NeZero q := ⟨by omega⟩
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (pairs_le bounds hq hm T)) _)
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h : (q:ℝ)*(r*D.card) ≤
      (q:ℝ)*((collisions P X).card + (r:ℝ)^(2*m)*(pairs T m X q).card) := by
    calc
      _ = r*((q:ℝ)*D.card) := by ring
      _ ≤ (r:ℝ)*∑ t : ZMod q, ‖signal X T t‖ * ‖wave P X t‖^(12-s.card) :=
        mul_le_mul_of_nonneg_left (restricted_count hq T hd ht) (by positivity)
      _ ≤ ∑ t : ZMod q, (‖wave P X t‖^12 + (r:ℝ)^(2*m)*‖signal X T t‖^(2*m)) := by
        rw [mul_sum]
        refine sum_le_sum fun t _ => ?_
        rw [← mul_assoc,← mul_pow]
        exact balance (norm_nonneg _) (by positivity) hm
      _ = _ := by rw [sum_add_distrib,← mul_sum,moment,← full P hq]; ring
  exact_mod_cast (le_of_mul_le_mul_left h hq')

end Moment

/-- 行中出现的指标集合。计算交集时不区分两侧和各自的排列。 -/
def support (y : Row P) := univ.image (entry y)

private noncomputable def table (F : Finset (Row P)) (t : Finset Slot) :
    Finset (↥t → ↥P) :=
  F.biUnion fun z => (univ : Finset (↥t → Slot)).image (fun v i => entry z (v i))

/-- 任意两行共享的指标少于 k 枚。位置和符号可以不同。 -/
def Sparse (k : ℕ) (F : Finset (Row P)) : Prop :=
  ∀ y ∈ F, ∀ z ∈ F, y ≠ z → (support y ∩ support z).card < k

private theorem table_size (F : Finset (Row P)) (t : Finset Slot) :
    (table F t).card ≤ F.card*12^t.card := by
  unfold table
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _z ∈ F, 12^t.card := by
      refine sum_le_sum fun _ _ => card_image_le.trans_eq ?_
      simp [Slot]
    _ = _ := by rw [sum_const,smul_eq_mul]

private theorem overlap {x z : Row P} (h : k ≤ (support x ∩ support z).card)
    {F : Finset (Row P)} (hz : z ∈ F) :
    ∃ t : Finset Slot, t.card = k ∧ project t x ∈ table F t := by
  let A := univ.filter fun i => entry x i ∈ support z
  have hi : support x ∩ support z ⊆ A.image (entry x) := by
    intro p hp
    obtain ⟨hx,hz'⟩ := mem_inter.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hz'⟩)
  obtain ⟨t,ht,hcard⟩ := exists_subset_card_eq (h.trans ((card_le_card hi).trans card_image_le))
  have he (i : ↥t) : ∃ j : Slot, entry z j = entry x i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp (ht i.property)).2
    exact ⟨j,hj⟩
  choose v hv using he
  exact ⟨t,hcard,mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨v,mem_univ _,funext hv⟩⟩⟩

private theorem cover (hk : k ≤ 12) {D F : Finset (Row P)} (hv : Valid P X D)
    (hf : F ⊆ D) (hs : Sparse k F) (hm : ∀ U ⊆ D, Sparse k U → U.card ≤ F.card) :
    D ⊆ ((univ : Finset Slot).powersetCard k).biUnion fun t =>
      D.filter fun x => project t x ∈ table F t := by
  intro x hx
  have hex : ∃ z ∈ F, k ≤ (support x ∩ support z).card := by
    by_contra! hn
    have hnx : x ∉ F := by
      intro h
      have h' := hn x h
      rw [inter_self,support,card_image_of_injective _ (hv _ hx).2] at h'
      simp [Slot] at h'
      omega
    have hnew : Sparse k (insert x F) := by
      intro w hw z hz hwz
      rcases mem_insert.mp hw with rfl|hw' <;> rcases mem_insert.mp hz with rfl|hz'
      · exact (hwz rfl).elim
      · exact hn z hz'
      · rw [inter_comm]
        exact hn w hw'
      · exact hs w hw' z hz' hwz
    have h := hm _ (insert_subset hx hf) hnew
    rw [card_insert_of_notMem hnx] at h
    omega
  obtain ⟨_,hz,h⟩ := hex
  obtain ⟨t,ht,hm'⟩ := overlap h hz
  exact mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨subset_univ _,ht⟩,mem_filter.mpr ⟨hx,hm'⟩⟩

/-- 在任意指定的十二个指标互异的碰撞子族中抽取低交叠的子族。
可先对原族施加其他限制，再使用本界。 -/
theorem pack_subset (bounds : Bounds P X R C)
    (hm : m*k = 6) (r : ℕ) {D : Finset (Row P)} (hv : Valid P X D) :
    ∃ F ⊆ D, Sparse k F ∧
      r*D.card ≤ 4096*((collisions P X).card +
        r^(2*m)*(R + C*P.card*(F.card*12^k)^m)) := by
  let G := D.powerset.filter (Sparse k)
  obtain ⟨F,hF,hmax⟩ := exists_max_image G Finset.card ⟨∅,by simp [G,Sparse]⟩
  have hf := mem_powerset.mp (mem_filter.mp hF).1
  have hs := (mem_filter.mp hF).2
  refine ⟨F,hf,hs,?_⟩
  have hk' : k ≤ 12 := by
    have h : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
    have := Nat.le_mul_of_pos_left k h
    omega
  let I := (univ : Finset Slot).powersetCard k
  have hi : I.card ≤ 4096 := by
    refine (card_le_univ _).trans_eq ?_
    simp [Slot]
  let W := fun t => D.filter fun x => project t x ∈ table F t
  have hsub : D ⊆ I.biUnion W := cover hk' hv hf hs
    (fun U hu ht => hmax U (mem_filter.mpr ⟨mem_powerset.mpr hu,ht⟩))
  let B := (collisions P X).card +
    r^(2*m)*(R + C*P.card*(F.card*12^k)^m)
  have hb (t) (ht : t ∈ I) : r*(W t).card ≤ B := by
    have ht' := (mem_powersetCard.mp ht).2
    have hm' : m*t.card = 6 := ht' ▸ hm
    refine (list_bound bounds hm' (table F t) r
      (D := W t) (fun _ h => (hv _ (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)).trans ?_
    unfold B
    have hsize := table_size F t
    rw [ht'] at hsize
    gcongr
  refine (Nat.mul_le_mul_left r ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hi

/-- 六阶能量的上界。m k = 6，特别可取 (m,k) = (3,2) 或 (2,3)。 -/
theorem control (bounds : Bounds P X R C) (hm : m*k = 6) :
    ∃ F : Finset (Row P), Valid P X F ∧ Sparse k F ∧
      (collisions P X).card ≤ 2*R + 8192^(2*m)*(R + C*P.card*(F.card*12^k)^m) := by
  let D := (collisions P X).filter fun x => Function.Injective (entry x)
  have hv : Valid P X D := fun _ h => mem_filter.mp h
  obtain ⟨F,hf,hs,h⟩ := pack_subset bounds hm 8192 hv
  refine ⟨F,fun x hx => hv x (hf hx),hs,?_⟩
  have he : (collisions P X).card ≤ D.card + R := by
    rw [← card_filter_add_card_filter_not (s := collisions P X) (fun x => Function.Injective (entry x))]
    exact Nat.add_le_add_left bounds.repeated _
  omega

end SixthEnergyPacking
