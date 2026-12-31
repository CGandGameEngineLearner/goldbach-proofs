import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Sign

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

abbrev Word (q n : ℕ) := Fin n → ZMod q

variable {q n : ℕ} [NeZero q]

def weight {X : Type} [Fintype X] (f : X → ℂ) : ℕ :=
  ∑ x, if f x ≠ 0 then 1 else 0

theorem weight_eq_card {X : Type} [Fintype X] (f : X → ℂ) :
    weight f = #{x | f x ≠ 0} := by
  simp only [weight, sum_boole, Nat.cast_id]

def wave (a x : Word q n) : ℂ := ZMod.stdAddChar (∑ i, a i * x i)

def synth (c : Word q n → ℂ) (x : Word q n) : ℂ := ∑ a, c a * wave a x

def box (a : Word q n) : ℕ := ∏ i, (q - (a i).val)

theorem one_variable (b : ZMod q → ℂ) (i : ZMod q)
    (hi : b i ≠ 0) (ht : ∀ j, b j ≠ 0 → j.val ≤ i.val) :
    q - i.val ≤ weight (fun u => ∑ j, b j * ZMod.stdAddChar (j * u)) := by
  let P : Polynomial ℂ := ∑ j, Polynomial.monomial j.val (b j)
  have hp : P ≠ 0 := by
    have hc : Polynomial.lcoeff ℂ i.val P = b i := by
      unfold P
      rw [map_sum, sum_eq_single i]
      · change (Polynomial.monomial i.val (b i)).coeff i.val = _
        simp [Polynomial.coeff_monomial]
      · intro j _ h
        change (Polynomial.monomial j.val (b j)).coeff i.val = 0
        have hij : j.val ≠ i.val := fun e => h (ZMod.val_injective q e)
        simp [Polynomial.coeff_monomial, Ne.symm hij]
      · simp
    intro h
    exact hi (by rw [← hc, h, map_zero])
  have hd : P.natDegree ≤ i.val := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    by_cases h : b j = 0
    · simp [h]
    exact (Polynomial.natDegree_monomial_le (b j)).trans (ht j h)
  have he (u : ZMod q) :
      P.eval (ZMod.stdAddChar u) = ∑ j, b j * ZMod.stdAddChar (j * u) := by
    unfold P
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  let f (u : ZMod q) := ∑ j, b j * ZMod.stdAddChar (j * u)
  let S := univ.filter fun u => ¬ f u ≠ 0
  have hs : S.card ≤ i.val := by
    rw [← card_image_of_injOn (f := ZMod.stdAddChar) ZMod.injective_stdAddChar.injOn]
    refine (Polynomial.card_le_degree_of_subset_roots (p := P) ?_).trans hd
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, he]
    exact not_not.mp (mem_filter.mp hu).2
  have h := card_filter_add_card_filter_not (s := univ) (fun u => f u ≠ 0)
  rw [card_univ, ZMod.card] at h
  change q - i.val ≤ weight f
  rw [weight_eq_card]
  change _ + S.card = q at h
  omega

def prepend (a : ZMod q) (b : Word q n) : Word q (n+1) := Fin.cons a b

private theorem split_synth (c : Word q (n+1) → ℂ) (x : Word q n) (u : ZMod q) :
    synth c (prepend u x) =
      ∑ j, synth (fun b => c (prepend j b)) x * ZMod.stdAddChar (j * u) := by
  unfold synth
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => ZMod q), Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro b _
  change c (prepend j b) * wave (prepend j b) (prepend u x) = _
  simp only [wave, prepend, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, AddChar.map_add_eq_mul]
  ring

theorem footprint (c : Word q n → ℂ) (hc : ∃ a, c a ≠ 0) :
    ∃ a, c a ≠ 0 ∧ box a ≤ weight (synth c) := by
  induction n with
  | zero =>
    obtain ⟨a,ha⟩ := hc
    refine ⟨a, ha, ?_⟩
    simp [box, weight, synth, wave]
    split
    · rename_i hz
      exact (ha ((congrArg c (Subsingleton.elim _ _)).trans hz)).elim
    · exact le_rfl
  | succ n ih =>
    let d (i : ZMod q) (b : Word q n) := c (prepend i b)
    let I := univ.filter fun i => ∃ b, d i b ≠ 0
    have hI : I.Nonempty := by
      obtain ⟨a,ha⟩ := hc
      refine ⟨a 0, mem_filter.mpr ⟨mem_univ _, Fin.tail a, ?_⟩⟩
      simpa [d, prepend] using ha
    obtain ⟨i,hi,hmax⟩ := exists_max_image I ZMod.val hI
    obtain ⟨b,hb,hbox⟩ := ih (d i) (mem_filter.mp hi).2
    refine ⟨prepend i b, hb, ?_⟩
    have hb' : box (prepend i b) = (q - i.val) * box b := by
      simp only [box, prepend, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hb']
    refine (Nat.mul_le_mul_left _ hbox).trans ?_
    unfold weight
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => ZMod q), Fintype.sum_prod_type,
      sum_comm, mul_sum]
    refine sum_le_sum ?_
    intro x _
    change _ ≤ weight (fun u => synth c (prepend u x))
    by_cases hx : synth (d i) x ≠ 0
    · rw [ite_eq_left hx, mul_one]
      have he : (fun u => synth c (prepend u x)) =
          (fun u => ∑ j, synth (d j) x * ZMod.stdAddChar (j * u)) :=
        funext (split_synth c x)
      rw [he]
      apply one_variable (fun j => synth (d j) x) i hx
      intro j hj
      apply hmax j
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! hf
      exact hj (by simp [synth, hf])
    · rw [ite_eq_right hx, mul_zero]
      exact Nat.zero_le _

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q]

def readout (f : Word q n → ℂ) (a : Word q n) : ℂ :=
  ∑ x, f x * wave a (-x)

theorem wave_add (a x y : Word q n) : wave a (x+y) = wave a x * wave a y := by
  simp only [wave, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

theorem wave_add_left (a b x : Word q n) : wave (a+b) x = wave a x * wave b x := by
  simp only [wave, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]

theorem char_ne_zero (x : ZMod q) : ZMod.stdAddChar x ≠ 0 := by
  intro h
  have hh := AddChar.map_add_eq_mul ZMod.stdAddChar x (-x)
  simp [h] at hh

private theorem wave_prod (s : Finset (Fin n)) (a x : Word q n) :
    ZMod.stdAddChar (∑ i ∈ s, a i * x i) =
      ∏ i ∈ s, ZMod.stdAddChar (a i * x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h, prod_insert h, AddChar.map_add_eq_mul, ih]

theorem orthogonal (x : Word q n) :
    ∑ a, wave a x = if x = 0 then (q : ℂ)^n else 0 := by
  simp only [wave, wave_prod]
  rw [← Fintype.prod_sum (fun i : Fin n => fun j : ZMod q => ZMod.stdAddChar (j * x i))]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem inversion (f : Word q n → ℂ) (x : Word q n) :
    synth (readout f) x = f x * (q : ℂ)^n := by
  simp only [synth, readout, sum_mul, mul_assoc, ← wave_add]
  rw [sum_comm]
  simp only [← mul_sum, orthogonal, neg_add_eq_zero, mul_ite, mul_zero]
  simp

theorem qpow_ne_zero : (q : ℂ)^n ≠ 0 := by
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))

theorem nonzero_readout {f : Word q n → ℂ} (h : ∃ x, f x ≠ 0) :
    ∃ a, readout f a ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  by_contra! hc
  exact mul_ne_zero hx qpow_ne_zero ((inversion f x).symm.trans (by simp [synth, hc]))

theorem fourier_bound (f : Word q n → ℂ) (hf : ∃ x, f x ≠ 0) :
    ∃ a, readout f a ≠ 0 ∧ box a ≤ weight f := by
  obtain ⟨a,ha,h⟩ := footprint (readout f) (nonzero_readout hf)
  refine ⟨a,ha,?_⟩
  have hq : (q : ℂ)^n ≠ 0 := qpow_ne_zero
  simpa only [weight, inversion, ne_eq, mul_eq_zero, hq, or_false] using h

theorem shift_sum (f : Word q n → ℂ) (c : ZMod q) (hc : ∀ x, f x ≠ 0 → ∑ i, x i = c)
    (a : Word q n) (t : ZMod q) :
    readout f (a + fun _ => t) = readout f a * ZMod.stdAddChar (t * (-c)) := by
  unfold readout
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : f x = 0
  · simp [h]
  rw [wave_add_left, mul_assoc]
  have e : wave (fun _ => t) (-x) = ZMod.stdAddChar (t * (-c)) := by
    simp only [wave, Pi.neg_apply, ← mul_sum, sum_neg_distrib, hc x h]
  rw [e]

end CyclicSupport
end
end

section
open Finset Equiv
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q]

def naturalWord (q n : ℕ) : Word q n := fun i => (i.val : ZMod q)

omit [NeZero q] in
theorem naturalWord_injective (hn : n ≤ q) : Function.Injective (naturalWord q n) := by
  intro i j h
  unfold naturalWord at h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hn),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] at he
  exact Fin.ext he

def parity (p : Perm (Fin n)) : ℂ := ((Perm.sign p : ℤ) : ℂ)

theorem parity_ne_zero (p : Perm (Fin n)) : parity p ≠ 0 := by
  unfold parity
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

def alternating (b : Word q n) (y : Word q n) : ℂ :=
  ∑ p : Perm (Fin n), if y = b ∘ p then parity p else 0

omit [NeZero q] in
theorem alternating_imp {b y : Word q n} (h : alternating b y ≠ 0) :
    ∃ p : Perm (Fin n), y = b ∘ p := by
  by_contra! h'
  exact h (by simp [alternating,h'])

omit [NeZero q] in
theorem alternating_sum {b y : Word q n} (h : alternating b y ≠ 0) :
    ∑ i, y i = ∑ i, b i := by
  obtain ⟨p,rfl⟩ := alternating_imp h
  exact Equiv.sum_comp p b

omit [NeZero q] in
theorem alternating_value {b : Word q n} (hb : Function.Injective b) (p : Perm (Fin n)) :
    alternating b (b ∘ p) = parity p := by
  unfold alternating
  have hi : Function.Injective (fun r : Perm (Fin n) => b ∘ r) := by
    intro u v h
    exact Perm.ext (fun i => hb (congrFun h i))
  simp only [show ∀ r : Perm (Fin n), (b ∘ p = b ∘ r) ↔ (p = r) from fun r => hi.eq_iff,
    sum_ite_eq, mem_univ, ↓reduceIte]

theorem alternating_weight {b : Word q n} (hb : Function.Injective b) :
    weight (alternating b) = n.factorial := by
  let e := fun p : Perm (Fin n) => b ∘ p
  have hi : Function.Injective e := by
    intro u v h
    exact Perm.ext (fun i => hb (congrFun h i))
  have he : ({y | alternating b y ≠ 0} : Finset _) = univ.image e := by
    ext y
    rw [mem_filter, and_iff_right (mem_univ y), mem_image]
    constructor
    · intro h
      obtain ⟨p,rfl⟩ := alternating_imp h
      exact ⟨p,mem_univ _,rfl⟩
    · rintro ⟨p,_,rfl⟩
      change alternating b (b ∘ p) ≠ 0
      rw [alternating_value hb]
      exact parity_ne_zero p
  rw [weight_eq_card, he, card_image_of_injective _ hi, card_univ, Fintype.card_perm,
      Fintype.card_fin]

theorem alternating_readout (b a : Word q n) :
    readout (alternating b) a = ∑ p : Perm (Fin n), parity p * wave a (-(b ∘ p)) := by
  simp only [readout, alternating, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem repeated_vanish {a : Word q n} (b : Word q n) (ha : ¬ Function.Injective a) :
    readout (alternating b) a = 0 := by
  obtain ⟨i,j,hij,hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
    by_contra! h
    exact ha (fun _ _ e => h _ _ e)
  let s := Equiv.swap i j
  have hs (k : Fin n) : a (s k) = a k := by
    simp only [s, Equiv.swap_apply_def]
    split_ifs <;> grind
  let v := fun p : Perm (Fin n) => parity p * wave a (-(b ∘ p))
  have hv (p : Perm (Fin n)) : v (p * s) = -v p := by
    have he : wave a (-(b ∘ (p * s))) = wave a (-(b ∘ p)) := by
      unfold wave
      congr 1
      conv => rhs; rw [← Equiv.sum_comp s (fun k => a k * (-(b ∘ p)) k)]
      simp only [hs, Pi.neg_apply, Function.comp_apply, Perm.mul_apply]
    have hp : parity (p * s) = -parity p := by
      simp [parity, s, Perm.sign_mul, Perm.sign_swap hne]
    simp only [v, he, hp, neg_mul]
  have hsum := Equiv.sum_comp (Equiv.mulRight s) v
  change ∑ p, v (p * s) = ∑ p, v p at hsum
  simp only [hv, sum_neg_distrib] at hsum
  rw [alternating_readout]
  exact neg_eq_self.mp hsum

theorem readout_translate (f : Word q n → ℂ) (a u : Word q n) :
    readout (fun y => f (y + u)) a = readout f a * wave a u := by
  unfold readout
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun y => f y * wave a (-y)), sum_mul]
  apply sum_congr rfl
  intro x _
  change _ = f (x + u) * wave a (-(x + u)) * _
  rw [mul_assoc, ← wave_add, show -(x + u) + u = -x by abel]

theorem weight_translate (f : Word q n → ℂ) (u : Word q n) :
    weight (fun y => f (y + u)) = weight f :=
  Equiv.sum_comp (Equiv.addRight u) (fun y => if f y ≠ 0 then (1 : ℕ) else 0)

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

theorem factorial_le_product {ι : Type} (s : Finset ι) (v : ι → ℕ)
    (hp : ∀ i ∈ s, 0 < v i) (hi : Set.InjOn v ↑s) :
    s.card.factorial ≤ ∏ i ∈ s, v i := by
  induction s using strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i,his,hmax⟩ := s.exists_max_image v h
    have hcard : s.card ≤ v i := by
      rw [← card_range (v i)]
      apply card_le_card_of_injOn (fun j => v j - 1)
      · intro j hj
        exact mem_range.mpr ((Nat.sub_lt (hp j hj) Nat.one_pos).trans_le (hmax j hj))
      · intro j hj k hk he
        have hj' := hp j hj
        have hk' := hp k hk
        apply hi hj hk
        dsimp at he
        omega
    have hsub := erase_subset i s
    have he := ih (s.erase i) (erase_ssubset his) (fun j hj => hp j (hsub hj))
      (hi.mono (by exact_mod_cast hsub))
    have hc : s.card = (s.erase i).card + 1 := by
      rw [card_erase_of_mem his]
      have := card_pos.mpr h
      omega
    calc
      _ = (s.erase i).card.factorial * s.card := by
        conv => lhs; rw [hc, Nat.factorial_succ, mul_comm]
        rw [← hc]
      _ ≤ _ := Nat.mul_le_mul he hcard
      _ = _ := prod_erase_mul s v his

variable {q n : ℕ} [NeZero q]

private theorem digit_injective :
    Function.Injective (fun t : ZMod q => q - t.val) := by
  intro a b h
  have ha := a.val_lt
  have hb := b.val_lt
  apply ZMod.val_injective q
  dsimp at h
  omega

theorem box_factorial (a : Word q n) :
    (univ.image a).card.factorial ≤ box a := by
  let v := fun t : ZMod q => q - t.val
  have hp : ∀ t, 1 ≤ v t := fun t => Nat.sub_pos_of_lt t.val_lt
  refine (factorial_le_product (univ.image a) v (fun t _ => hp t) digit_injective.injOn).trans ?_
  have hm : ∀ i ∈ (univ : Finset (Fin n)), a i ∈ univ.image a :=
    fun i hi => mem_image_of_mem a hi
  unfold box
  rw [← prod_fiberwise_of_maps_to hm (fun i => q - (a i).val)]
  apply prod_le_prod (by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact single_le_prod (fun j _ => hp (a j)) (mem_filter.mpr ⟨hi,rfl⟩))

theorem product_factorial_le_box {κ : Type} [Fintype κ] [DecidableEq κ]
    (a : Word q n) (g : Fin n → κ)
    (hg : ∀ i j, g i = g j → a i = a j → i = j) :
    ∏ j, (#{i | g i = j}).factorial ≤ box a := by
  unfold box
  rw [← prod_fiberwise univ g (fun i => q - (a i).val)]
  apply prod_le_prod
  intro j _
  apply factorial_le_product _ _ (fun i _ => Nat.sub_pos_of_lt (a i).val_lt)
  intro x hx y hy h
  exact hg x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (digit_injective h)

def occurrence (a : Word q n) (i : Fin n) : ℕ :=
  #{j | j < i ∧ a j = a i}

section
omit [NeZero q]

private theorem occurrence_lt (a : Word q n) {i j : Fin n} (h : i < j) (e : a i = a j) :
    occurrence a i < occurrence a j := by
  apply card_lt_card
  refine ⟨fun k hk => ?_, fun hs => ?_⟩
  · obtain ⟨hu,hki,hk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hu,hki.trans h,hk.trans e⟩
  · exact lt_irrefl i (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,h,e⟩))).2.1

theorem occurrence_unique (a : Word q n) (i j : Fin n)
    (h : occurrence a i = occurrence a j) (e : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hl | rfl | hl
  · exact False.elim ((occurrence_lt a hl e).ne h)
  · rfl
  · exact False.elim ((occurrence_lt a hl e.symm).ne h.symm)

def multiplicity (a : Word q n) (t : ZMod q) : ℕ := #{i | a i = t}

theorem occurrence_bound (a : Word q n) (i : Fin n) :
    occurrence a i < multiplicity a (a i) := by
  apply card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ k,(mem_filter.mp hk).2.2⟩, fun hs => ?_⟩
  exact lt_irrefl i (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,rfl⟩))).2.1

theorem occurrence_image (a : Word q n) (t : ZMod q) :
    ({i | a i = t} : Finset _).image (occurrence a) = range (multiplicity a t) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr ((mem_filter.mp hi).2 ▸ occurrence_bound a i)
  · rw [card_range, card_image_iff.mpr]
    · exact le_rfl
    · intro i hi j hj e
      exact occurrence_unique a i j e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end

def height (a : Word q n) (k : ℕ) : ℕ := #{t | k < multiplicity a t}

theorem layer_size (a : Word q n) (k : ℕ) :
    #{i | occurrence a i = k} = height a k := by
  have he : ({i | occurrence a i = k} : Finset _).image a = ({t | k < multiplicity a t} : Finset _) := by
    ext t
    rw [mem_image, mem_filter, and_iff_right (mem_univ t), ← mem_range, ← occurrence_image,
      mem_image]
    simp only [mem_filter, mem_univ, true_and, and_comm]
  unfold height
  rw [← he, card_image_iff.mpr]
  intro i hi j hj e
  exact occurrence_unique a i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e

def cost (a : Word q n) : ℕ := ∏ k : Fin n, (height a k.val).factorial

theorem cost_le_box (a : Word q n) : cost a ≤ box a := by
  have h (i : Fin n) : occurrence a i < n := by
    have hc : multiplicity a (a i) ≤ n := by
      simpa [multiplicity] using card_filter_le (s := univ) (fun j => a j = a i)
    exact (occurrence_bound a i).trans_le hc
  let g (i : Fin n) : Fin n := ⟨occurrence a i, h i⟩
  have he (k : Fin n) : #{i | g i = k} = height a k.val := by
    rw [← layer_size]
    simp only [g, Fin.ext_iff]
  have hh := product_factorial_le_box a g
    (fun i j hij => occurrence_unique a i j (congrArg Fin.val hij))
  simpa only [he, cost] using hh

theorem spectral_bound (f : Word q n → ℂ) (hf : ∃ x, f x ≠ 0) {d : ℕ}
    (h : ∀ a, readout f a ≠ 0 → d ≤ cost a) : d ≤ weight f := by
  obtain ⟨a,ha,hw⟩ := fourier_bound f hf
  exact (h a ha).trans ((cost_le_box a).trans hw)

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ]

def width (g : Fin n → κ) (k : κ) : ℕ := #{i | g i = k}

def positions (g : Fin n → κ) (k : κ) : Fin (width g k) ≃ {i // g i = k} :=
  (Fintype.equivFinOfCardEq (Fintype.card_subtype (fun i => g i = k))).symm

def place (g : Fin n → κ) : (Σ k, Fin (width g k)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (positions g)).trans (Equiv.sigmaFiberEquiv g)

def splitWord (g : Fin n → κ) : Word q n ≃ ((k : κ) → Word q (width g k)) :=
  ((place g).symm.arrowCongr (Equiv.refl (ZMod q))).trans
    (Equiv.piCurry (fun k (_ : Fin (width g k)) => ZMod q))

omit [NeZero q] [Fintype κ] in
theorem split_apply (g : Fin n → κ) (a : Word q n) (k : κ) (j : Fin (width g k)) :
    splitWord g a k j = a (place g ⟨k,j⟩) := rfl

omit [NeZero q] in
theorem split_sum (g : Fin n → κ) (a : Word q n) :
    ∑ i, a i = ∑ k, ∑ j, splitWord g a k j := by
  rw [← Equiv.sum_comp (place g) a, Fintype.sum_sigma]
  rfl

omit [Fintype κ] in
private theorem char_sum (s : Finset κ) (u : κ → ZMod q) :
    ZMod.stdAddChar (∑ k ∈ s, u k) = ∏ k ∈ s, ZMod.stdAddChar (u k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h, prod_insert h, AddChar.map_add_eq_mul, ih]

theorem split_wave (g : Fin n → κ) (a y : Word q n) :
    wave a (-y) = ∏ k, wave (splitWord g a k) (-(splitWord g y k)) := by
  unfold wave
  rw [split_sum g (fun i => a i * (-y) i), char_sum]
  rfl

def tensor (g : Fin n → κ) (f : (k : κ) → Word q (width g k) → ℂ) (y : Word q n) : ℂ :=
  ∏ k, f k (splitWord g y k)

theorem tensor_readout (g : Fin n → κ) (f : (k : κ) → Word q (width g k) → ℂ)
    (a : Word q n) : readout (tensor g f) a = ∏ k, readout (f k) (splitWord g a k) := by
  unfold readout
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (splitWord g)
  intro y
  rw [tensor, split_wave g, prod_mul_distrib]

theorem tensor_weight (g : Fin n → κ) (f : (k : κ) → Word q (width g k) → ℂ) :
    weight (tensor g f) = ∏ k, weight (f k) := by
  unfold weight
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (splitWord g)
  intro y
  by_cases h : tensor g f y ≠ 0
  · rw [ite_eq_left h]
    symm
    exact prod_eq_one (fun i hi => ite_eq_left ((prod_ne_zero_iff.mp h) i hi))
  · obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp (not_not.mp h)
    rw [ite_eq_right h]
    symm
    exact prod_eq_zero hi (ite_eq_right (not_not.mpr he))

omit [NeZero q] in
theorem tensor_sum (g : Fin n → κ) (f : (k : κ) → Word q (width g k) → ℂ)
    (s : κ → ZMod q) (hs : ∀ k y, f k y ≠ 0 → ∑ j, y j = s k)
    {x : Word q n} (h : tensor g f x ≠ 0) : ∑ i, x i = ∑ k, s k := by
  rw [split_sum g]
  exact sum_congr rfl (fun k hk => hs _ _ (prod_ne_zero_iff.mp h k hk))

def DistinctIn (g : Fin n → κ) (a : Word q n) : Prop :=
  ∀ i j, g i = g j → a i = a j → i = j

omit [NeZero q] [Fintype κ] in
theorem split_distinct (g : Fin n → κ) (a : Word q n) :
    DistinctIn g a ↔ ∀ k, Function.Injective (splitWord g a k) := by
  constructor
  · intro h k i j hij
    have he : place g ⟨k,i⟩ = place g ⟨k,j⟩ :=
      h _ _ ((positions g k i).property.trans (positions g k j).property.symm) hij
    exact (positions g k).injective (Subtype.ext he)
  · intro h i j h₁ h₂
    let k := g i
    let x : {z // g z = k} := ⟨i,rfl⟩
    let y : {z // g z = k} := ⟨j,h₁.symm⟩
    obtain ⟨u,hu⟩ := (positions g k).surjective x
    obtain ⟨v,hv⟩ := (positions g k).surjective y
    have eu : place g ⟨k,u⟩ = i := congrArg Subtype.val hu
    have ev : place g ⟨k,v⟩ = j := congrArg Subtype.val hv
    have he : u = v := h k (by rw [split_apply, split_apply, eu, ev, h₂])
    subst v
    exact eu.symm.trans ev

def tiles (q : ℕ) [NeZero q] (g : Fin n → κ) : Word q n → ℂ :=
  tensor g (fun k => alternating (naturalWord q (width g k)))

theorem tiles_weight (g : Fin n → κ) (hg : ∀ k, width g k ≤ q) :
    weight (tiles q g) = ∏ k, (width g k).factorial := by
  unfold tiles
  rw [tensor_weight]
  exact prod_congr rfl (fun k _ => alternating_weight (naturalWord_injective (hg k)))

theorem tiles_sum (q : ℕ) [NeZero q] (g : Fin n → κ) :
    ∃ s, ∀ x, tiles q g x ≠ 0 → ∑ i, x i = s := by
  refine ⟨∑ k, ∑ j, naturalWord q (width g k) j,?_⟩
  exact fun _ h => tensor_sum g _ _ (fun _ _ => alternating_sum) h

theorem tiles_spectrum (g : Fin n → κ) {a : Word q n} (ha : readout (tiles q g) a ≠ 0) :
    DistinctIn g a := by
  rw [tiles, tensor_readout] at ha
  rw [split_distinct]
  intro k
  by_contra h
  exact prod_ne_zero_iff.mp ha k (mem_univ _) (repeated_vanish _ h)

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q]

def levels (a : Word q n) (i : Fin n) : Fin n :=
  ⟨occurrence a i, by
    have h : multiplicity a (a i) ≤ n := by
      simpa [multiplicity] using card_filter_le (s := univ) (fun j => a j = a i)
    exact (occurrence_bound a i).trans_le h⟩

theorem width_levels (a : Word q n) (k : Fin n) : width (levels a) k = height a k.val := by
  rw [← layer_size]
  simp only [width, levels, Fin.ext_iff]

def Stable (P : Word q n → Prop) : Prop :=
  ∀ a, P a → ∀ b, DistinctIn (levels a) b → P b

def Admissible (P : Word q n → Prop) (c : ZMod q) (f : Word q n → ℂ) : Prop :=
  (∀ x, f x ≠ 0 → ∑ i, x i = c) ∧ (∀ a, readout f a ≠ 0 → P a)

omit [NeZero q] in
theorem translate_to_sum (hn : 0 < n) (c : ZMod q) {s : ZMod q}
    {f : Word q n → ℂ} (hf : ∀ x, f x ≠ 0 → ∑ i, x i = s) :
    ∃ u : Word q n, ∀ x, f (x + u) ≠ 0 → ∑ i, x i = c := by
  let i : Fin n := ⟨0,hn⟩
  let u : Word q n := fun j => if j = i then s - c else 0
  have hu : ∑ j, u j = s - c := by simp [u]
  refine ⟨u, fun x hx => ?_⟩
  have he := hf _ hx
  simp only [Pi.add_apply, sum_add_distrib, hu] at he
  exact add_right_cancel (he.trans (add_sub_cancel _ _).symm)

theorem witness_of_frequency (hn : 0 < n) (c : ZMod q) {P : Word q n → Prop}
    (hs : Stable P) {a : Word q n} (ha : P a) :
    ∃ f, Admissible P c f ∧ f ≠ 0 ∧ weight f = cost a := by
  let g := levels a
  have hg (k) : width g k ≤ q := by
    rw [width_levels, height]
    simpa only [card_univ, ZMod.card] using
      card_filter_le (s := univ) (fun t => k.val < multiplicity a t)
  obtain ⟨s,hst⟩ := tiles_sum q g
  obtain ⟨u,hu⟩ := translate_to_sum hn c hst
  let f := fun x => tiles q g (x + u)
  have hw : weight f = cost a := by
    rw [show weight f = weight (tiles q g) from weight_translate _ u, tiles_weight g hg]
    exact prod_congr rfl (fun k _ => congrArg Nat.factorial (width_levels a k))
  refine ⟨f,⟨hu,?_⟩,?_,hw⟩
  · intro b hb
    rw [show readout f b = _ from readout_translate (tiles q g) b u] at hb
    exact hs a ha b (tiles_spectrum _ (left_ne_zero_of_mul hb))
  · intro h
    have hp : 0 < cost a := prod_pos (fun _ _ => Nat.factorial_pos _)
    rw [← hw, h] at hp
    simp [weight] at hp

theorem spectrum_exact (hn : 0 < n) (c : ZMod q) {P : Word q n → Prop}
    (hs : Stable P) {a : Word q n} (ha : P a) (hmin : ∀ b, P b → cost a ≤ cost b) :
    IsLeast {d : ℕ | ∃ f, Admissible P c f ∧ f ≠ 0 ∧ weight f = d} (cost a) := by
  refine ⟨witness_of_frequency hn c hs ha,?_⟩
  rintro _ ⟨f,hf,hne,rfl⟩
  have h : ∃ x, f x ≠ 0 := by
    by_contra! hh
    exact hne (funext hh)
  exact spectral_bound f h (fun b hb => hmin _ (hf.2 b hb))

private theorem monotone_sum_min {ι : Type} (s : Finset ι) (w : ℕ → ℕ)
    (p : ι → ℕ) (hw : Monotone w) (hi : Set.InjOn p ↑s) :
    ∑ j ∈ range s.card, w j ≤ ∑ i ∈ s, w (p i) := by
  induction s using strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i,his,hmax⟩ := s.exists_max_image p h
    have hcard : s.card ≤ p i + 1 := by
      rw [← card_range (p i + 1)]
      exact card_le_card_of_injOn p (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hmax j hj))) hi
    have he := ih (s.erase i) (erase_ssubset his) (hi.mono (by exact_mod_cast erase_subset i s))
    have hc : s.card = (s.erase i).card + 1 := by
      rw [card_erase_of_mem his]
      have := card_pos.mpr h
      omega
    conv => lhs; rw [hc, sum_range_succ]
    exact (Nat.add_le_add he (hw (by omega : (s.erase i).card ≤ p i))).trans_eq
      (sum_erase_add _ (fun j => w (p j)) his)

def penalty (w : ℕ → ℕ) (a : Word q n) : ℕ := ∑ i, w (occurrence a i)

theorem penalty_histogram (w : ℕ → ℕ) (a : Word q n) :
    penalty w a = ∑ t : ZMod q, ∑ k ∈ range (multiplicity a t), w k := by
  unfold penalty
  rw [← sum_fiberwise univ a (fun i => w (occurrence a i))]
  apply sum_congr rfl
  intro t _
  rw [← occurrence_image, sum_image]
  intro i hi j hj he
  exact occurrence_unique a i j he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem penalty_le {a b : Word q n} (hd : DistinctIn (levels a) b)
    {w : ℕ → ℕ} (hw : Monotone w) : penalty w b ≤ penalty w a := by
  rw [penalty_histogram, penalty, ← sum_fiberwise univ b (fun i => w (occurrence a i))]
  apply sum_le_sum
  intro t _
  apply monotone_sum_min {i | b i = t} w (occurrence a) hw
  intro i hi j hj he
  exact hd i j (Fin.ext he) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem penalty_stable {w : ℕ → ℕ} (hw : Monotone w) (B : ℕ) :
    Stable (fun a : Word q n => penalty w a ≤ B) :=
  fun _ ha _ hd => (penalty_le hd hw).trans ha

def collisions (a : Word q n) : ℕ := ∑ t, (multiplicity a t).choose 2

theorem collisions_eq (a : Word q n) : collisions a = penalty id a := by
  rw [penalty_histogram]
  simp only [collisions, id_eq, sum_range_id, Nat.choose_two_right]

theorem collision_stable (B : ℕ) : Stable (fun a : Word q n => collisions a ≤ B) := by
  simp only [collisions_eq]
  exact penalty_stable monotone_id B

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q] {X : Type}

def phase (c : X → ZMod q) (t : ZMod q) (g : X → ℂ) : X → ℂ :=
  fun x => g x * ZMod.stdAddChar (t * (-c x))

theorem phase_add (c : X → ZMod q) (s t : ZMod q) (g : X → ℂ) :
    phase c s (phase c t g) = phase c (s+t) g := by
  funext x
  simp only [phase, mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul, add_comm t s]

theorem phase_ne_zero (c : X → ZMod q) (t : ZMod q) {g : X → ℂ} (h : g ≠ 0) :
    phase c t g ≠ 0 := by
  intro e
  apply h
  funext x
  exact (mul_eq_zero.mp (congrFun e x)).resolve_right (char_ne_zero _)

def Separated (C : (X → ℂ) → Prop) (c : X → ZMod q) : Prop :=
  ∀ t, t ≠ 0 → ∀ g, C g → C (phase c t g) → g = 0

def column (F : X → Word q n → ℂ) (a : Word q n) (x : X) : ℂ := readout (F x) a

def Extension (C : (X → ℂ) → Prop) (c : X → ZMod q) (F : X → Word q n → ℂ) : Prop :=
  (∀ x y, F x y ≠ 0 → ∑ i, y i = c x) ∧
  (∀ a, (∀ i, a i ≠ 0) → C (column F a))

variable {C : (X → ℂ) → Prop} {c : X → ZMod q} {F : X → Word q n → ℂ}

theorem column_shift (h : Extension C c F) (a : Word q n) (t : ZMod q) :
    column F (a + fun _ => t) = phase c t (column F a) := by
  funext x
  exact shift_sum (F x) (c x) (h.1 x) a t

theorem missing_mem (h : Extension C c F) {a : Word q n} {t : ZMod q}
    (ht : t ∉ univ.image a) : C (phase c (-t) (column F a)) := by
  rw [← column_shift h]
  apply h.2
  intro i e
  have et : a i = t := sub_eq_zero.mp (by simpa only [sub_eq_add_neg, Pi.add_apply] using e)
  exact ht (mem_image.mpr ⟨i,mem_univ _,et⟩)

theorem almost_all_symbols (hs : Separated C c) (h : Extension C c F)
    {a : Word q n} (ha : column F a ≠ 0) : q - 1 ≤ (univ.image a).card := by
  have hc : (univ.image a)ᶜ.card ≤ 1 := by
    apply card_le_one.mpr
    intro s h₁ t h₂
    by_contra e
    have hst := hs (s-t) (sub_ne_zero.mpr e) _ (missing_mem h (mem_compl.mp h₁))
    apply phase_ne_zero c (-s) ha
    apply hst
    rw [phase_add, show s - t + -s = -t by abel]
    exact missing_mem h (mem_compl.mp h₂)
  rw [card_compl, ZMod.card] at hc
  omega

theorem row_weight (hs : Separated C c) (h : Extension C c F) {x : X}
    (hf : ∃ y, F x y ≠ 0) : (q - 1).factorial ≤ weight (F x) := by
  obtain ⟨a,ha,hw⟩ := fourier_bound (F x) hf
  have hn : column F a ≠ 0 := fun e => ha (congrFun e x)
  exact (Nat.factorial_le (almost_all_symbols hs h hn)).trans ((box_factorial a).trans hw)

theorem short_zero (hs : Separated C c) (h : Extension C c F) (hn : n < q - 1) :
    F = 0 := by
  funext x y
  by_contra hy
  obtain ⟨a,ha⟩ := nonzero_readout (f := F x) ⟨y,hy⟩
  have hc := almost_all_symbols hs h (a := a) (fun e => ha (congrFun e x))
  have hl : (univ.image a).card ≤ n := by simpa using card_image_le (s := univ) (f := a)
  omega

theorem extract_column (h : Extension C c F) {a : Word q n} (ha : column F a ≠ 0)
    (hl : (univ.image a).card < q) :
    ∃ g, C g ∧ g ≠ 0 ∧ ∀ x, g x ≠ 0 → ∃ y, F x y ≠ 0 := by
  have hc : 0 < (univ.image a)ᶜ.card := by
    rw [card_compl, ZMod.card]
    omega
  obtain ⟨t,ht⟩ := card_pos.mp hc
  refine ⟨_,missing_mem h (mem_compl.mp ht),phase_ne_zero c (-t) ha,?_⟩
  intro x hx
  by_contra! hy
  exact hx (by simp [phase,column,readout,hy])

variable [Fintype X]

def mass (F : X → Word q n → ℂ) : ℕ := ∑ x, weight (F x)

theorem mass_eq_weight (F : X → Word q n → ℂ) : mass F = weight (Function.uncurry F) := by
  simp only [mass, weight, Fintype.sum_prod_type, Function.uncurry]
  rfl

def DistanceAtLeast (C : (X → ℂ) → Prop) (d : ℕ) : Prop :=
  ∀ g, C g → g ≠ 0 → d ≤ weight g

theorem with_old_word (hs : Separated C c) (h : Extension C c F) {d : ℕ}
    (hd : DistanceAtLeast C d) {a : Word q n} (ha : column F a ≠ 0)
    (hl : (univ.image a).card < q) : d * (q - 1).factorial ≤ mass F := by
  obtain ⟨g,hg,hne,hr⟩ := extract_column h ha hl
  refine (Nat.mul_le_mul_right _ (hd g hg hne)).trans ?_
  unfold weight mass
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  by_cases hx : g x ≠ 0
  · simpa only [ite_eq_left hx, one_mul] using row_weight hs h (hr x hx)
  · simp [hx]

theorem active_column (hf : F ≠ 0) : ∃ a, column F a ≠ 0 := by
  by_contra! h
  apply hf
  funext x y
  by_contra hy
  obtain ⟨a,ha⟩ := nonzero_readout (f := F x) ⟨y,hy⟩
  exact ha (congrFun (h a) x)

theorem critical_bound (hs : Separated C c) (h : Extension C c F) {d : ℕ}
    (hd : DistanceAtLeast C d) (hn : n < q) (hf : F ≠ 0) :
    d * (q - 1).factorial ≤ mass F := by
  obtain ⟨a,ha⟩ := active_column hf
  have hl : (univ.image a).card ≤ n := by simpa using card_image_le (s := univ) (f := a)
  exact with_old_word hs h hd ha (hl.trans_lt hn)

theorem extension_bound (hs : Separated C c) (h : Extension C c F) {d : ℕ}
    (hd : DistanceAtLeast C d) (hf : F ≠ 0) :
    min (d * (q - 1).factorial) q.factorial ≤ mass F := by
  obtain ⟨x,hx⟩ : ∃ x, ∃ y, F x y ≠ 0 := by
    by_contra! he
    exact hf (funext fun i => funext (he i))
  obtain ⟨a,ha,hw⟩ := fourier_bound (F x) hx
  rcases lt_or_ge (univ.image a).card q with hl | hl
  · have hn : column F a ≠ 0 := fun e => ha (congrFun e x)
    exact (min_le_left _ _).trans (with_old_word hs h hd hn hl)
  · have hh : weight (F x) ≤ mass F :=
      single_le_sum (f := fun i => weight (F i)) (fun _ _ => Nat.zero_le _) (mem_univ x)
    exact (min_le_right _ _).trans ((Nat.factorial_le hl).trans
      ((box_factorial a).trans (hw.trans hh)))

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q] {X : Type}

def Homogeneous (C : (X → ℂ) → Prop) (τ : X → X) (e : ZMod q) : Prop :=
  ∀ g, C g → ∀ x, g (τ x) = g x * ZMod.stdAddChar e

def Compatible (c : X → ZMod q) (τ : X → X) : Prop := ∀ x, c (τ x) = c x - 1

variable {C : (X → ℂ) → Prop} {c : X → ZMod q} {τ : X → X} {e : ZMod q}

theorem untwist (he : Homogeneous C τ e) (hc : Compatible c τ)
    {t : ZMod q} {g : X → ℂ} (hg : C (phase c t g)) (x : X) :
    g (τ x) = g x * ZMod.stdAddChar (e - t) := by
  have h := he _ hg x
  unfold phase at h
  rw [hc] at h
  apply mul_right_cancel₀ (char_ne_zero (t * -(c x - 1)))
  rw [h, mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem homogeneous_separated (he : Homogeneous C τ e) (hc : Compatible c τ) :
    Separated C c := by
  intro t ht g hg hpg
  funext x
  by_contra hx
  have heq := (he _ hg x).symm.trans (untwist he hc hpg x)
  have eq : e = e - t := ZMod.injective_stdAddChar (mul_left_cancel₀ hx heq)
  exact ht (by simpa using eq.symm)

theorem critical_symbols (hs : Separated C c) {F : X → Word q n → ℂ} (h : Extension C c F)
    (hn : n = q - 1) {a : Word q n} (ha : column F a ≠ 0) :
    Function.Injective a ∧ ∃ t, t ∉ univ.image a ∧ t + ∑ i, a i = ∑ t : ZMod q, t := by
  have hu : (univ.image a).card ≤ n := by simpa using card_image_le (s := univ) (f := a)
  have heq : (univ.image a).card = n := le_antisymm hu (hn.symm ▸ almost_all_symbols hs h ha)
  have hi := (card_image_iff (s := univ) (f := a)).mp (by simpa using heq)
  have hcomp : (univ.image a)ᶜ.card = 1 := by
    have hq := NeZero.ne q
    rw [card_compl, ZMod.card, heq, hn]
    omega
  obtain ⟨t,ht⟩ := card_eq_one.mp hcomp
  refine ⟨fun i j h => hi (mem_univ i) (mem_univ j) h, t, ?_, ?_⟩
  · exact mem_compl.mp (by rw [ht]; exact mem_singleton_self t)
  · have hsum := sum_compl_add_sum (univ.image a) (fun u => u)
    rw [ht, sum_singleton, sum_image hi] at hsum
    exact hsum

theorem transport (he : Homogeneous C τ e) (hc : Compatible c τ)
    {F : X → Word q n → ℂ} (h : Extension C c F) (hn : n = q - 1) (x : X) (y : Word q n) :
    F (τ x) (y + fun _ => 1) = F x y * ZMod.stdAddChar (e + ∑ t : ZMod q, t) := by
  apply mul_right_cancel₀ (qpow_ne_zero (q := q) (n := n))
  rw [← inversion, mul_right_comm, ← inversion]
  unfold synth
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  change column F a (τ x) * _ = column F a x * _ * _
  by_cases ha : column F a = 0
  · simp [ha]
  obtain ⟨_,t,ht,hσ⟩ := critical_symbols (homogeneous_separated he hc) h hn ha
  rw [untwist he hc (missing_mem h ht), wave_add, ← hσ]
  have hw : wave a (fun _ => 1) = ZMod.stdAddChar (∑ i, a i) := by simp [wave]
  rw [hw, mul_mul_mul_comm, mul_assoc, ← AddChar.map_add_eq_mul, sub_neg_eq_add, add_assoc, mul_assoc]

structure Stage (q : ℕ) where
  X : Type
  finite : Fintype X
  shift : X → X
  kernel : (X → ℂ) → Prop

instance {q : ℕ} (T : Stage q) : Fintype T.X := T.finite

def root (q : ℕ) [NeZero q] : Stage q where
  X := ZMod q
  finite := inferInstance
  shift := fun x => x + 1
  kernel := fun g => ∀ x, g x = g 0

def attach (s : Stage q) (c : s.X → ZMod q) : Stage q where
  X := s.X × Word q (q - 1)
  finite := inferInstance
  shift := fun p => (s.shift p.1, p.2 + fun _ => 1)
  kernel := fun f => Extension s.kernel c (Function.curry f)

inductive Tower (q : ℕ) [NeZero q] : ℕ → Stage q → Prop where
  | base : Tower q 0 (root q)
  | step {m : ℕ} {s : Stage q} (prev : Tower q m s) (c : s.X → ZMod q)
      (hc : Compatible c s.shift) : Tower q (m+1) (attach s c)

theorem tower_lower {m : ℕ} {s : Stage q} (T : Tower q m s) :
    (∃ e : ZMod q, Homogeneous s.kernel s.shift e) ∧
    DistanceAtLeast s.kernel (q * (q - 1).factorial ^ m) := by
  induction T with
  | base =>
    constructor
    · refine ⟨0, fun g hg x => ?_⟩
      change ∀ z : ZMod q, g z = g (0 : ZMod q) at hg
      rw [AddChar.map_zero_eq_one, mul_one]
      exact (hg _).trans (hg x).symm
    · intro g hg hne
      change ∀ z : ZMod q, g z = g (0 : ZMod q) at hg
      have hx (z : ZMod q) : g z ≠ 0 := fun hz =>
        hne (funext fun w => (hg w).trans ((hg z).symm.trans hz))
      change q * (q - 1).factorial ^ 0 ≤ weight (X := ZMod q) g
      simp [weight, hx, ZMod.card]
  | @step m s prev c hc ih =>
    obtain ⟨⟨e,he⟩,hd⟩ := ih
    constructor
    · refine ⟨e + ∑ t : ZMod q, t, ?_⟩
      intro f hf x
      exact transport he hc (F := Function.curry f) hf rfl x.1 x.2
    · intro f hf hne
      have hn : Function.curry f ≠ 0 := by
        intro h
        apply hne
        funext p
        exact congrFun (congrFun h p.1) p.2
      have hq := NeZero.ne q
      have hm := critical_bound (homogeneous_separated he hc) (F := Function.curry f) hf hd
        (by omega) hn
      rw [mass_eq_weight] at hm
      rw [pow_succ, ← mul_assoc]
      exact hm

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q] {X : Type}

def Scalable (C : (X → ℂ) → Prop) : Prop :=
  ∀ g, C g → ∀ z : ℂ, C (fun x => g x * z)

theorem rescale_readout (f : Word q n → ℂ) (a : Word q n) (z : ℂ) :
    readout (fun y => f y * z) a = readout f a * z := by
  simp only [readout, sum_mul, mul_right_comm _ z]

theorem extension_scalable {C : (X → ℂ) → Prop} (hs : Scalable C) (c : X → ZMod q) :
    Scalable (fun f : X × Word q n → ℂ => Extension C c (Function.curry f)) := by
  refine fun f hf z => ⟨?_,?_⟩
  · intro x y h
    exact hf.1 x y (left_ne_zero_of_mul h)
  · intro a ha
    have hn := hs _ (hf.2 a ha) z
    convert hn using 1
    funext x
    exact rescale_readout (Function.curry f x) a z

theorem sum_nonzero_injection {a : Word q n} (hn : n = q - 1) (hi : Function.Injective a)
    (ha : ∀ i, a i ≠ 0) : ∑ i, a i = ∑ t : ZMod q, t := by
  have he : univ.image a = univ.erase (0 : ZMod q) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact mem_erase.mpr ⟨ha _, mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _), card_image_of_injective _ hi,
        card_univ, card_univ, Fintype.card_fin, ZMod.card, hn]
  have h := sum_image (f := fun u => u) (s := univ) hi.injOn
  rw [he, sum_erase _ (f := fun u : ZMod q => u) (a := 0) rfl] at h
  exact h.symm

def packet (b : Word q n) (u : ZMod q) (y : Word q n) : ℂ :=
  alternating b (y + fun _ => u) * ZMod.stdAddChar (-((∑ t : ZMod q, t) * u))

theorem packet_weight {b : Word q n} (hb : Function.Injective b) (u : ZMod q) :
    weight (packet b u) = n.factorial := by
  have h := (weight_translate (alternating b) (fun _ => u)).trans (alternating_weight hb)
  simpa only [weight, packet, ne_eq, mul_eq_zero, char_ne_zero, or_false] using h

theorem packet_readout (b : Word q n) (u : ZMod q) (hn : n = q - 1)
    {a : Word q n} (ha : ∀ i, a i ≠ 0) :
    readout (packet b u) a = readout (alternating b) a := by
  unfold packet
  rw [rescale_readout, readout_translate]
  by_cases hi : Function.Injective a
  · have he : wave a (fun _ => u) = ZMod.stdAddChar ((∑ t : ZMod q, t) * u) := by
      rw [wave, ← sum_mul, sum_nonzero_injection hn hi ha]
    rw [he, mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one]
  · rw [repeated_vanish b hi, zero_mul, zero_mul]

theorem packet_sum {b y : Word q n} (hn : n = q - 1) (u : ZMod q)
    (h : packet b u y ≠ 0) : ∑ i, y i = (∑ i, b i) + u := by
  have hq := NeZero.ne q
  have hz : (n : ZMod q) + 1 = 0 := by
    rw [← Nat.cast_succ, show n.succ = q by omega, ZMod.natCast_self]
  have he := alternating_sum (b := b) (y := y + fun _ => u) (left_ne_zero_of_mul h)
  simp only [Pi.add_apply, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    eq_neg_of_add_eq_zero_left hz, neg_one_mul] at he
  exact eq_add_of_sub_eq (by simpa only [sub_eq_add_neg] using he)

def liftWord (c : X → ZMod q) (b : Word q n) (g : X → ℂ) (x : X) (y : Word q n) : ℂ :=
  packet b (c x - ∑ i, b i) y * g x

theorem lift_extension {C : (X → ℂ) → Prop} (hs : Scalable C) (c : X → ZMod q)
    (b : Word q n) (hn : n = q - 1) {g : X → ℂ} (hg : C g) :
    Extension C c (liftWord c b g) := by
  constructor
  · intro x y h
    have h' := packet_sum (b := b) (y := y) hn (c x - ∑ i, b i) (left_ne_zero_of_mul h)
    rw [h', add_sub_cancel]
  · intro a ha
    have he : column (liftWord c b g) a = fun x => g x * readout (alternating b) a := by
      funext x
      change readout (fun y => packet b (c x - ∑ i, b i) y * g x) a = _
      rw [rescale_readout, packet_readout b _ hn ha, mul_comm]
    rw [he]
    exact hs g hg _

theorem lift_mass [Fintype X] (c : X → ZMod q) {b : Word q n} (hb : Function.Injective b)
    (g : X → ℂ) : mass (liftWord c b g) = weight g * n.factorial := by
  unfold mass
  conv => rhs; unfold weight; rw [sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : g x = 0
  · simp [weight, liftWord, h]
  · simpa only [weight, liftWord, ne_eq, mul_eq_zero, h, or_false, not_false_eq_true, ↓reduceIte,
      one_mul] using packet_weight hb (c x - ∑ i, b i)

theorem lift_ne_zero (c : X → ZMod q) {b : Word q n} (hb : Function.Injective b)
    {g : X → ℂ} (hg : g ≠ 0) : liftWord c b g ≠ 0 := by
  intro h
  apply hg
  funext x
  let u := c x - ∑ i, b i
  let y : Word q n := b - fun _ => u
  have hv : packet b u y ≠ 0 := by
    unfold packet
    apply mul_ne_zero _ (char_ne_zero _)
    have e : y + (fun _ => u) = b := sub_add_cancel _ _
    rw [e]
    have hv' : alternating b b = parity 1 := alternating_value hb 1
    exact hv' ▸ parity_ne_zero 1
  exact (mul_eq_zero.mp (congrFun (congrFun h x) y)).resolve_left hv

theorem tower_upper {m : ℕ} {s : Stage q} (T : Tower q m s) :
    Scalable s.kernel ∧
    ∃ g, s.kernel g ∧ g ≠ 0 ∧ weight g = q * (q - 1).factorial ^ m := by
  induction T with
  | base =>
    constructor
    · exact fun g hg z x => congrArg (fun a => a*z) (hg x)
    · refine ⟨fun _ => 1, fun _ => rfl, ?_, ?_⟩
      · exact fun h => one_ne_zero (congrFun h (0 : ZMod q))
      · change weight (fun _ : ZMod q => (1 : ℂ)) = _
        simp [weight, ZMod.card]
  | @step m s prev c hc ih =>
    obtain ⟨hs,g,hg,hne,hw⟩ := ih
    let b := naturalWord q (q - 1)
    have hb : Function.Injective b := naturalWord_injective (Nat.sub_le _ _)
    refine ⟨extension_scalable hs c,Function.uncurry (liftWord c b g),lift_extension hs c b rfl hg,
      ?_,?_⟩
    · intro h
      exact (lift_ne_zero c hb hne) (funext fun x => funext fun y => congrFun h (x,y))
    · change weight (Function.uncurry (liftWord c b g)) = _
      rw [← mass_eq_weight, lift_mass c hb, hw, pow_succ, mul_assoc]

theorem tower_exact {m : ℕ} {s : Stage q} (T : Tower q m s) :
    IsLeast {d : ℕ | ∃ f, s.kernel f ∧ f ≠ 0 ∧ weight f = d}
      (q * (q - 1).factorial ^ m) := by
  refine ⟨(tower_upper T).2,?_⟩
  rintro _ ⟨f,hf,hne,rfl⟩
  exact (tower_lower T).2 f hf hne

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q]

def transfer (i j : Fin n) (t : ZMod q) : Word q n := Pi.single i t - Pi.single j t

def line (f : Word q n → ℂ) (i j : Fin n) (x : Word q n) : ℂ :=
  ∑ t : ZMod q, f (x + transfer i j t)

omit [NeZero q] in
theorem transfer_sum (i j : Fin n) (t : ZMod q) : ∑ k, transfer i j t k = 0 := by
  simp [transfer, Pi.single_apply, sum_sub_distrib]

theorem transfer_wave (i j : Fin n) (a : Word q n) (t : ZMod q) :
    wave a (transfer i j t) = ZMod.stdAddChar (t * (a i - a j)) := by
  simp [wave, transfer, Pi.single_apply, mul_sub, mul_ite, sum_sub_distrib, mul_comm t, sub_mul]

theorem readout_sum {ι : Type} (s : Finset ι) (F : ι → Word q n → ℂ) (a : Word q n) :
    readout (fun x => ∑ i ∈ s, F i x) a = ∑ i ∈ s, readout (F i) a := by
  simp only [readout, sum_mul]
  rw [sum_comm]

theorem line_readout (f : Word q n → ℂ) (i j : Fin n) (a : Word q n) :
    readout (line f i j) a = if a i = a j then readout f a * q else 0 := by
  have h := readout_sum univ (fun t x => f (x + transfer i j t)) a
  unfold line
  rw [h]
  simp only [readout_translate, transfer_wave, ← mul_sum, AddChar.sum_mulShift _
    (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
  split <;> simp

def ZeroLines (f : Word q n → ℂ) : Prop := ∀ i j, i ≠ j → line f i j = 0

theorem zero_lines_iff (f : Word q n → ℂ) :
    ZeroLines f ↔ ∀ a, readout f a ≠ 0 → Function.Injective a := by
  constructor
  · intro h a ha i j he
    by_contra hne
    have hx := line_readout f i j a
    rw [h i j hne, ite_eq_left he] at hx
    exact mul_ne_zero ha (Nat.cast_ne_zero.mpr (NeZero.ne q)) (by
      rw [← hx]
      simp [readout])
  · intro h i j hne
    funext x
    by_contra hx
    obtain ⟨a,ha⟩ := nonzero_readout (f := line f i j) ⟨x,hx⟩
    rw [line_readout] at ha
    split at ha
    · rename_i he
      exact hne (h a (left_ne_zero_of_mul ha) he)
    · exact ha rfl

theorem zero_lines_trivial (hn : q < n) {f : Word q n → ℂ} (h : ZeroLines f) : f = 0 := by
  funext x
  by_contra hx
  obtain ⟨a,ha⟩ := nonzero_readout (f := f) ⟨x,hx⟩
  have hi := Fintype.card_le_of_injective a ((zero_lines_iff f).mp h a ha)
  rw [ZMod.card, Fintype.card_fin] at hi
  exact hn.not_ge hi

theorem zero_lines_exact (hn : 0 < n) (hq : n ≤ q) (c : ZMod q) :
    IsLeast {d : ℕ | ∃ f : Word q n → ℂ, (∀ x, f x ≠ 0 → ∑ i, x i = c) ∧
      ZeroLines f ∧ f ≠ 0 ∧ weight f = d} n.factorial := by
  constructor
  · let b := naturalWord q n
    have hb : Function.Injective b := naturalWord_injective hq
    obtain ⟨u,hu⟩ := translate_to_sum (f := alternating b) hn c (fun _ => alternating_sum)
    let f := fun x => alternating b (x + u)
    have hw : weight f = n.factorial := (weight_translate _ u).trans (alternating_weight hb)
    refine ⟨f,hu,(zero_lines_iff f).mpr ?_,?_,hw⟩
    · intro a ha
      by_contra hd
      exact ha (by rw [show readout f a = _ from readout_translate (alternating b) a u,
        repeated_vanish _ hd, zero_mul])
    · intro h
      rw [h] at hw
      exact (Nat.factorial_ne_zero n) (by simpa [weight] using hw.symm)
  · rintro _ ⟨f,_,hl,hne,rfl⟩
    have h : ∃ x, f x ≠ 0 := by
      by_contra! hh
      exact hne (funext hh)
    obtain ⟨a,ha,hw⟩ := fourier_bound f h
    have hi := (zero_lines_iff f).mp hl a ha
    have h' := box_factorial a
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin] at h'
    exact h'.trans hw

def adjacency (f : Word q n → ℂ) (x : Word q n) : ℂ :=
  (∑ j, ∑ i ∈ Iio j, line f i j x) - f x * (n.choose 2 : ℂ)

private theorem readout_sub (f g : Word q n → ℂ) (a : Word q n) :
    readout (fun x => f x - g x) a = readout f a - readout g a := by
  simp only [readout, sub_mul, sum_sub_distrib]

private theorem row_multiplier (f : Word q n → ℂ) (a : Word q n) (j : Fin n) :
    readout (fun x => ∑ i ∈ Iio j, line f i j x) a =
      readout f a * q * (occurrence a j : ℂ) := by
  rw [readout_sum (Iio j) (fun i => line f i j)]
  simp only [line_readout, ← sum_filter, sum_const, nsmul_eq_mul]
  have he : {i ∈ Iio j | a i = a j} = ({i | i < j ∧ a i = a j} : Finset _) := by
    ext i
    simp
  rw [he, occurrence, mul_comm]

theorem adjacency_readout (f : Word q n → ℂ) (a : Word q n) :
    readout (adjacency f) a = readout f a * ((q : ℂ) * collisions a - n.choose 2) := by
  unfold adjacency
  rw [readout_sub (fun x => ∑ j, ∑ i ∈ Iio j, line f i j x)
    (fun x => f x * (n.choose 2 : ℂ)), rescale_readout,
    readout_sum univ (fun j x => ∑ i ∈ Iio j, line f i j x)]
  simp only [row_multiplier, ← mul_sum, collisions_eq, penalty, id_eq, Nat.cast_sum]
  ring

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q]

def pairing (a x : Word q n) : ZMod q := ∑ i, a i * x i

def slopes (V : Finset (Word q n)) (a : Word q n) : Finset (ZMod q) :=
  V.image (pairing a)

def scan (F : ZMod q → Word q n → ℂ) (v x : Word q n) : ℂ :=
  ∑ t, F t (x + fun i => t * v i)

def sample (h : ZMod q → ℂ) (z : ZMod q) : ℂ :=
  ∑ t, h t * ZMod.stdAddChar (t * z)

def onRows (F : ZMod q → Word q n → ℂ) (a : Word q n) (t : ZMod q) : ℂ :=
  readout (F t) a

theorem scan_readout (F : ZMod q → Word q n → ℂ) (a v : Word q n) :
    readout (scan F v) a = sample (onRows F a) (pairing a v) := by
  unfold scan sample
  rw [readout_sum univ (fun t x => F t (x + fun i => t * v i))]
  apply sum_congr rfl
  intro t _
  have he : wave a (fun i => t * v i) = ZMod.stdAddChar (t * pairing a v) := by
    unfold wave pairing
    rw [mul_sum]
    congr 1
    exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [readout_translate, he]
  rfl

theorem readout_ext {f g : Word q n → ℂ} (h : ∀ a, readout f a = readout g a) : f = g := by
  funext x
  apply mul_right_cancel₀ (qpow_ne_zero (q := q) (n := n))
  rw [← inversion, ← inversion, funext h]

theorem scan_zero_iff (V : Finset (Word q n)) (F : ZMod q → Word q n → ℂ) :
    (∀ v ∈ V, scan F v = 0) ↔
      ∀ a z, z ∈ slopes V a → sample (onRows F a) z = 0 := by
  constructor
  · intro h a z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [← scan_readout, h v hv]
    simp [readout]
  · intro h v hv
    apply readout_ext
    intro a
    rw [scan_readout, h a _ (mem_image_of_mem _ hv)]
    simp [readout]

def SeparatesLayers (T : Finset (ZMod q)) : Prop :=
  ∀ (h : ZMod q → ℂ) (D : Finset (ZMod q)), (∀ t, t ∉ T → h t = 0) →
    T.card ≤ D.card → (∀ z ∈ D, sample h z = 0) → h = 0

theorem initial_separates (r : ℕ) :
    SeparatesLayers ({t : ZMod q | t.val < r} : Finset _) := by
  intro h D hT hcard hs
  by_contra hn
  let S := univ.filter (fun t => h t ≠ 0)
  have hne : S.Nonempty := by
    by_contra he
    apply hn
    funext t
    by_contra ht
    exact he ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨i,hi,hm⟩ := S.exists_max_image ZMod.val hne
  have hir : i.val < r := by
    by_contra hr
    exact (mem_filter.mp hi).2 (hT i (fun hm => hr (mem_filter.mp hm).2))
  have hu : i.val < #{t : ZMod q | t.val < r} := by
    rw [← Nat.succ_le_iff, ← card_range i.val.succ]
    apply card_le_card_of_injOn (fun j : ℕ => (j : ZMod q))
    · intro j hj
      have hj' := mem_range.mp hj
      have hjq : j < q := lt_of_le_of_lt (Nat.le_of_lt_succ hj') i.val_lt
      exact mem_filter.mpr ⟨mem_univ _, by rw [ZMod.val_natCast_of_lt hjq]; omega⟩
    · intro j hj k hk he
      have hjq := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) i.val_lt
      have hkq := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) i.val_lt
      have hh := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt hjq, ZMod.val_natCast_of_lt hkq] using hh
  have hw : q - i.val ≤ weight (sample h) :=
    one_variable h i (mem_filter.mp hi).2
      (fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have hd : ({z | sample h z ≠ 0} : Finset _) ⊆ Dᶜ := by
    intro z hz
    exact mem_compl.mpr (fun hD => (mem_filter.mp hz).2 (hs z hD))
  rw [weight_eq_card] at hw
  have hc := hw.trans (card_le_card hd)
  rw [card_compl, ZMod.card] at hc
  have := i.val_lt
  have hdq : D.card ≤ q := by simpa only [ZMod.card] using card_le_univ D
  omega

theorem readout_const_zero (z : ℂ) {a : Word q n} (ha : a ≠ 0) :
    readout (fun _ => z) a = 0 := by
  have he (x : Word q n) : wave a (-x) = wave x (-a) := by
    simp [wave,mul_comm]
  simp only [readout, he, ← mul_sum, orthogonal, neg_eq_zero, ha, ↓reduceIte, mul_zero]

def Uniform (V : Finset (Word q n)) (F : ZMod q → Word q n → ℂ) : Prop :=
  ∀ v ∈ V, ∃ z : ℂ, ∀ x, scan F v x = z

def Restricted (T : Finset (ZMod q)) (F : ZMod q → Word q n → ℂ) : Prop :=
  ∀ t, t ∉ T → F t = 0

theorem projected_bound {V : Finset (Word q n)} {T : Finset (ZMod q)}
    (hT : SeparatesLayers T) {F : ZMod q → Word q n → ℂ} (hf : Restricted T F)
    (hs : Uniform V F) {a : Word q n} (ha : a ≠ 0) {t : ZMod q} (ht : readout (F t) a ≠ 0) :
    (slopes V a).card < T.card := by
  by_contra! h
  have he : onRows F a = 0 := by
    apply hT _ _ _ h
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨w,hw⟩ := hs v hv
      rw [← scan_readout, funext hw]
      exact readout_const_zero _ ha
    · intro s hst
      simp [onRows, hf s hst, readout]
  exact ht (congrFun he t)

theorem forced_period {V : Finset (Word q n)} {T : Finset (ZMod q)}
    (hT : SeparatesLayers T) {F : ZMod q → Word q n → ℂ} (hf : Restricted T F)
    (hs : Uniform V F) (u : Word q n)
    (hu : ∀ a, a ≠ 0 → (slopes V a).card < T.card → pairing a u = 0) :
    ∀ t x, F t (x + u) = F t x := by
  intro t
  suffices he : (fun x => F t (x + u)) = F t from congrFun he
  apply readout_ext
  intro a
  rw [readout_translate]
  by_cases h : readout (F t) a = 0
  · rw [h,zero_mul]
  have hp : pairing a u = 0 := by
    by_cases ha : a = 0
    · simp [ha,pairing]
    exact hu a ha (projected_bound hT hf hs ha h)
  change _ * ZMod.stdAddChar (pairing a u) = _
  rw [hp, AddChar.map_zero_eq_one, mul_one]

theorem rigid_rows {V : Finset (Word q n)} {T : Finset (ZMod q)}
    (hT : SeparatesLayers T) {F : ZMod q → Word q n → ℂ} (hf : Restricted T F)
    (hs : Uniform V F) (hd : ∀ a, a ≠ 0 → T.card ≤ (slopes V a).card) :
    ∀ t x y, F t x = F t y := by
  intro t x y
  have h := forced_period hT hf hs (x-y) (fun a ha h => False.elim ((hd a ha).not_gt h)) t y
  simpa using h

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q]

theorem readout_product (f g : Word q n → ℂ) (a : Word q n) :
    ∑ b, readout f b * readout g (a - b) = readout (fun x => f x * g x) a * (q : ℂ)^n := by
  have he (b x : Word q n) : wave (a-b) (-x) = wave a (-x) * wave b x := by
    rw [sub_eq_add_neg, wave_add_left]
    simp [wave]
  have ht (b : Word q n) :
      readout f b * readout g (a-b) =
        ∑ x, readout f b * wave b x * (g x * wave a (-x)) := by
    unfold readout
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [he]
    ring
  simp only [ht]
  rw [sum_comm]
  conv => rhs; unfold readout; rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  change synth (readout f) x * _ = _
  rw [inversion]
  ring

def IsIndicator (f : Word q n → ℂ) : Prop := ∀ x, f x * f x = f x

def Isolated (B : Word q n → Prop) (a b : Word q n) : Prop :=
  a ≠ b ∧ ¬ B (a+b) ∧ ∀ c d, B c → B d → c+d = a+b → c = a ∨ c = b

theorem no_isolated_pair {B : Word q n → Prop} {f : Word q n → ℂ} (hi : IsIndicator f)
    (hs : ∀ c, readout f c ≠ 0 → B c) {a b : Word q n} (h : Isolated B a b)
    (ha : readout f a ≠ 0) (hb : readout f b ≠ 0) : False := by
  have he : readout f (a+b) = 0 := by
    by_contra hne
    exact h.2.1 (hs _ hne)
  have hh := readout_product f f (a+b)
  rw [show (fun x => f x * f x) = f from funext hi, he, zero_mul] at hh
  let S : Finset (Word q n) := {a,b}
  have hr : (∑ c ∈ S, readout f c * readout f (a+b-c)) = 0 := by
    refine (sum_subset (subset_univ S) ?_).trans hh
    intro c _ hc
    by_contra hne
    have e := h.2.2 c (a+b-c) (hs _ (left_ne_zero_of_mul hne)) (hs _ (right_ne_zero_of_mul hne))
      (add_sub_cancel _ _)
    exact hc (by simpa only [S, mem_insert, mem_singleton] using e)
  simp only [S, sum_pair h.1, add_sub_cancel_left, add_sub_cancel_right] at hr
  rw [mul_comm (readout f b), ← two_mul] at hr
  exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero ha hb) hr

theorem one_direction {ι : Type} {B : Word q n → Prop} (label : Word q n → ι)
    (hB : ∀ a b, a ≠ 0 → b ≠ 0 → B a → B b → label a ≠ label b → Isolated B a b)
    {f : Word q n → ℂ} (hi : IsIndicator f) (hs : ∀ c, readout f c ≠ 0 → B c)
    {a b : Word q n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hfa : readout f a ≠ 0) (hfb : readout f b ≠ 0) : label a = label b := by
  by_contra h
  exact no_isolated_pair hi hs (hB a b ha hb (hs _ hfa) (hs _ hfb) h) hfa hfb

def Visible (V : Finset (Word q n)) (r : ℕ) (a : Word q n) : Prop :=
  a = 0 ∨ (slopes V a).card < r

theorem visible_rows {V : Finset (Word q n)} {T : Finset (ZMod q)}
    (hT : SeparatesLayers T) {F : ZMod q → Word q n → ℂ} (hf : Restricted T F)
    (hs : Uniform V F) (t : ZMod q) (a : Word q n) (h : readout (F t) a ≠ 0) :
    Visible V T.card a := or_iff_not_imp_left.mpr fun ha => projected_bound hT hf hs ha h

theorem readout_fiber {f : Word q n → ℂ} {x y : Word q n}
    (h : ∀ a, a ≠ 0 → readout f a ≠ 0 → pairing a x = pairing a y) : f x = f y := by
  apply mul_right_cancel₀ (qpow_ne_zero (q := q) (n := n))
  rw [← inversion, ← inversion]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha, wave]
  by_cases he : readout f a = 0
  · simp [he]
  exact congrArg (fun z => readout f a * ZMod.stdAddChar z) (h a ha he)

theorem indicator_row_depends {ι : Type} {V : Finset (Word q n)} {T : Finset (ZMod q)}
    (hT : SeparatesLayers T) {F : ZMod q → Word q n → ℂ} (hf : Restricted T F)
    (hs : Uniform V F) (label : Word q n → ι)
    (hB : ∀ a b, a ≠ 0 → b ≠ 0 → Visible V T.card a → Visible V T.card b →
      label a ≠ label b → Isolated (Visible V T.card) a b)
    {t : ZMod q} (hi : IsIndicator (F t)) {a : Word q n} (ha : a ≠ 0)
    (hfa : readout (F t) a ≠ 0) {x y : Word q n}
    (h : ∀ b, label a = label b → pairing b x = pairing b y) : F t x = F t y := by
  apply readout_fiber
  intro b hb hfb
  exact h b (one_direction label hB hi (visible_rows hT hf hs t) ha hb hfa hfb)

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q] {ι : Type}

def HitsOnce (V : Finset (Word q n)) (F : ZMod q → Word q n → ℂ) : Prop :=
  ∀ v ∈ V, ∀ x, scan F v x = 1

def Flat (f : Word q n → ℂ) : Prop := ∀ x y, f x = f y

private theorem disjoint_rows {V : Finset (Word q n)} (hv : 0 ∈ V)
    {F : ZMod q → Word q n → ℂ} (hs : HitsOnce V F) (hi : ∀ t, IsIndicator (F t))
    {s t : ZMod q} {x : Word q n} (hx : F s x ≠ 0) (hy : F t x ≠ 0) : s = t := by
  have hu : ∑ a, F a x = 1 := by
    have hz (t : ZMod q) : (fun i => t * (0 : Word q n) i) = (0 : Word q n) := by
      funext i
      simp
    simpa only [scan, hz, add_zero] using hs 0 hv x
  have he (a) : F a x = if F a x ≠ 0 then 1 else 0 := by
    split
    · rename_i ha
      exact mul_left_cancel₀ ha ((hi a x).trans (mul_one _).symm)
    · rename_i ha
      exact not_not.mp ha
  have hc : #{a | F a x ≠ 0} = 1 := by
    have ho := (sum_congr (s₁ := univ) rfl (fun a _ => he a)).symm.trans hu
    rw [sum_boole] at ho
    exact_mod_cast ho
  exact card_le_one.mp hc.le s (mem_filter.mpr ⟨mem_univ _,hx⟩) t
    (mem_filter.mpr ⟨mem_univ _,hy⟩)

structure Charts (V : Finset (Word q n)) (r : ℕ) (ι : Type) where
  label : Word q n → ι
  form : ι → Word q n → ZMod q
  onto : ∀ i, Function.Surjective (form i)
  linear : ∀ i x t v, form i (x + fun j => t * v j) = form i x + t * form i v
  pair : ∀ i j, i ≠ j → ∀ u v, ∃ x, form i x = u ∧ form j x = v
  fiber : ∀ a, a ≠ 0 → Visible V r a → ∀ x y, form (label a) x = form (label a) y →
    pairing a x = pairing a y
  isolated : ∀ a b, a ≠ 0 → b ≠ 0 → Visible V r a → Visible V r b → label a ≠ label b →
    Isolated (Visible V r) a b

def Planar (T : Finset (ZMod q)) (D : Finset (ZMod q)) : Prop :=
  ∀ G : ZMod q → ZMod q → ℂ, (∀ t, t ∉ T → ∀ x, G t x = 0) →
    (∀ t x, G t x * G t x = G t x) →
    (∀ d ∈ D, ∀ x, ∑ t, G t (x + t * d) = 1) → ∀ t x y, G t x = G t y

variable {V : Finset (Word q n)} {T : Finset (ZMod q)} {F : ZMod q → Word q n → ℂ}

private theorem active_fiber (c : Charts V T.card ι) (hT : SeparatesLayers T)
    (hf : Restricted T F) (hs : Uniform V F) (hi : ∀ t, IsIndicator (F t))
    {t : ZMod q} (ht : ¬ Flat (F t)) :
    ∃ i, ∀ x y, c.form i x = c.form i y → F t x = F t y := by
  obtain ⟨a,ha,hfa⟩ : ∃ a, a ≠ 0 ∧ readout (F t) a ≠ 0 := by
    by_contra! h
    exact ht (fun _ _ => readout_fiber (fun a ha hne => False.elim (hne (h a ha))))
  refine ⟨c.label a, fun x y h => ?_⟩
  apply readout_fiber
  intro b hb hfb
  have he := one_direction c.label c.isolated (hi t) (visible_rows hT hf hs t) ha hb hfa hfb
  exact c.fiber b hb (visible_rows hT hf hs t b hfb) x y (by rw [← he]; exact h)

private theorem nonempty_of_nonflat {f : Word q n → ℂ} (h : ¬ Flat f) :
    ∃ x, f x ≠ 0 := by
  by_contra! he
  exact h (fun x y => (he x).trans (he y).symm)

theorem common_form (c : Charts V T.card ι) (hv : 0 ∈ V) (hT : SeparatesLayers T)
    (hf : Restricted T F) (hs : HitsOnce V F) (hi : ∀ t, IsIndicator (F t))
    {s : ZMod q} (h : ¬ Flat (F s)) :
    ∃ i, ∀ t x y, c.form i x = c.form i y → F t x = F t y := by
  have hu : Uniform V F := fun v h => ⟨1,hs v h⟩
  obtain ⟨i,hi'⟩ := active_fiber c hT hf hu hi h
  obtain ⟨u,hu'⟩ := nonempty_of_nonflat h
  refine ⟨i,fun t x y he => ?_⟩
  by_cases hst : s = t
  · subst t
    exact hi' _ _ he
  by_cases ht : Flat (F t)
  · exact ht _ _
  obtain ⟨j,hj⟩ := active_fiber c hT hf hu hi ht
  by_cases hij : i = j
  · subst j
    exact hj _ _ he
  obtain ⟨v,hv'⟩ := nonempty_of_nonflat ht
  obtain ⟨z,hz,hz'⟩ := c.pair i j hij (c.form i u) (c.form j v)
  exact False.elim (hst (disjoint_rows hv hs hi
    (show F s z ≠ 0 by rw [hi' _ _ hz]; exact hu')
    (show F t z ≠ 0 by rw [hj _ _ hz']; exact hv')))

theorem transversal_rigid (c : Charts V T.card ι) (hv : 0 ∈ V) (hT : SeparatesLayers T)
    (hf : Restricted T F) (hs : HitsOnce V F) (hi : ∀ t, IsIndicator (F t))
    (hp : ∀ i, Planar T (V.image (c.form i))) : ∀ t, Flat (F t) := by
  intro s
  by_contra hn
  obtain ⟨i,he⟩ := common_form c hv hT hf hs hi hn
  choose lift hl using c.onto i
  let G := fun t x => F t (lift x)
  have hg (t x) : G t (c.form i x) = F t x := he t _ _ (hl _)
  have hscan : ∀ d ∈ V.image (c.form i), ∀ x, ∑ t, G t (x + t * d) = 1 := by
    intro d hd x
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hd
    refine (sum_congr rfl ?_).trans (hs v hv' (lift x))
    intro t _
    exact he t _ _ (by rw [hl, c.linear, hl])
  have hr := hp i G (fun t ht x => congrFun (hf t ht) (lift x))
    (fun t x => hi t (lift x)) hscan
  apply hn
  intro x y
  exact (hg s x).symm.trans ((hr s _ _).trans (hg s y))

end CyclicSupport
end
end

section
open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicSupport

variable {q n : ℕ} [NeZero q]

private theorem energy_identity {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℂ)
    (g : Y → ℂ) (A : Y → X → ℂ) (d : ℕ) (h : ∀ y, g y = ∑ x, f x * A y x)
    (hi : ∀ x, ∑ y, g y * conj (A y x) = f x * d) :
    ∑ y, ‖g y‖ ^ 2 = (∑ x, ‖f x‖ ^ 2) * d := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj]
  have he (y) : g y * conj (g y) = ∑ x, f x * conj (g y * conj (A y x)) := by
    conv => lhs; lhs; rw [h y]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [map_mul, starRingEnd_self_apply]
    ring
  simp only [he]
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← map_sum, hi, map_mul, map_natCast, mul_assoc]

theorem readout_energy (f : Word q n → ℂ) :
    ∑ a, ‖readout f a‖ ^ 2 = (∑ x, ‖f x‖ ^ 2) * (q : ℝ)^n := by
  rw [← Nat.cast_pow]
  apply energy_identity f (readout f) (fun a x => wave a (-x)) _ (fun _ => rfl)
  intro x
  have he (a : Word q n) : conj (wave a (-x)) = wave a x := by
    simp only [wave, Pi.neg_apply, mul_neg, sum_neg_distrib, ← AddChar.map_neg_eq_conj, neg_neg]
  simp only [he, Nat.cast_pow]
  exact inversion f x

theorem sample_inverse (h : ZMod q → ℂ) (t : ZMod q) :
    ∑ z, sample h z * ZMod.stdAddChar (z * -t) = h t * q := by
  have hx (x z : ZMod q) : x * z + z * -t = z * (x-t) := by ring
  simp only [sample, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, hx]
  rw [sum_comm]
  simp only [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    sub_eq_zero, ZMod.card]
  simp

theorem sample_energy (h : ZMod q → ℂ) :
    ∑ z, ‖sample h z‖ ^ 2 = (∑ t, ‖h t‖ ^ 2) * q := by
  apply energy_identity h (sample h) (fun z t => ZMod.stdAddChar (t*z)) _ (fun _ => rfl)
  intro t
  have he (z : ZMod q) : conj (ZMod.stdAddChar (t*z)) = ZMod.stdAddChar (z * -t) := by
    rw [← AddChar.map_neg_eq_conj, mul_neg, mul_comm t]
  simp only [he]
  exact sample_inverse h t

theorem cauchy_card {X : Type} (s : Finset X) (f : X → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

theorem sample_concentration (h : ZMod q → ℂ) (t : ZMod q) {D : Finset (ZMod q)}
    (hz : ∀ z ∈ D, sample h z = 0) :
    (q : ℝ) * ‖h t‖ ^ 2 ≤ (q - (D.card : ℝ)) * ∑ s, ‖h s‖ ^ 2 := by
  let f := fun z => sample h z * ZMod.stdAddChar (z * -t)
  have hf : ∑ z ∈ Dᶜ, f z = h t * q := by
    refine (sum_subset (subset_univ Dᶜ) ?_).trans (sample_inverse h t)
    intro z _ hz'
    simp only [mem_compl, not_not] at hz'
    simp [f,hz _ hz']
  have hn (z) : ‖f z‖ = ‖sample h z‖ := by
    rw [show f z = _ from rfl, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hd : D.card ≤ q := by simpa only [ZMod.card] using card_le_univ D
  have hu : (Dᶜ.card : ℝ) = q - (D.card : ℝ) := by rw [card_compl, ZMod.card, Nat.cast_sub hd]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ = ‖∑ z ∈ Dᶜ, f z‖^2 := by rw [hf, norm_mul, Complex.norm_natCast]; ring
    _ ≤ (∑ z ∈ Dᶜ, ‖f z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := cauchy_card Dᶜ (fun z => ‖f z‖)
    _ ≤ (Dᶜ.card : ℝ) * ∑ z, ‖sample h z‖^2 := by
      simp only [hn]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by rw [sample_energy, hu, mul_assoc]

def variation (f : Word q n → ℂ) : ℝ := ∑ a ∈ univ.erase 0, ‖readout f a‖ ^ 2

theorem projected_energy {V : Finset (Word q n)} {F : ZMod q → Word q n → ℂ}
    (hs : Uniform V F) {R : ℕ} (hr : ∀ a, a ≠ 0 → R ≤ (slopes V a).card) (t : ZMod q) :
    (q : ℝ) * variation (F t) ≤ (q - (R : ℝ)) * ∑ s, variation (F s) := by
  unfold variation
  rw [sum_comm (s := (univ : Finset (ZMod q))), mul_sum, mul_sum]
  apply sum_le_sum
  intro a ha
  have ha' := (mem_erase.mp ha).1
  have hz : ∀ z ∈ slopes V a, sample (onRows F a) z = 0 := by
    intro z h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨w,hw⟩ := hs v hv
    rw [← scan_readout,funext hw]
    exact readout_const_zero w ha'
  refine (sample_concentration (onRows F a) t hz).trans ?_
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hr a ha') _)
    (sum_nonneg (fun _ _ => sq_nonneg _))

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {p n : ℕ} [Fact p.Prime]

def tone (F : Word p n → ZMod p) (t : ZMod p) (x : Word p n) :=
  ZMod.stdAddChar (t * F x)

def HasTone (F : Word p n → ZMod p) (a : Word p n) : Prop :=
  ∃ t : ZMod p, t ≠ 0 ∧ readout (tone F t) (t • a) ≠ 0

def AffinePhase (F : Word p n → ZMod p) : Prop :=
  ∃ a : Word p n, ∀ x, F x = F 0 + pairing a x

def MissingRatio (S : Word p n → Prop) (a : Word p n) (s : ZMod p) : Prop :=
  ∀ b c, S b → S c → b + s • c = (1+s) • a → b = a

variable {F : Word p n → ZMod p} {a : Word p n} {t s : ZMod p}

theorem tone_energy (F : Word p n → ZMod p) (t : ZMod p) :
    ∑ b, ‖readout (tone F t) b‖ ^ 2 = ((p : ℝ)^n)^2 := by
  rw [readout_energy]
  have h (x : Word p n) : ‖tone F t x‖ = 1 := by
    rw [tone, ZMod.stdAddChar_apply, Circle.norm_coe]
  simp [h, Word, ZMod.card, sq]

theorem tone_peak_affine (ht : t ≠ 0)
    (h : (p : ℝ)^n ≤ ‖readout (tone F t) (t • a)‖) : AffinePhase F := by
  let f := tone F t
  let b := t • a
  have hrest : ∀ c : Word p n, c ≠ b → readout f c = 0 := by
    intro c hc
    by_contra hn
    have hsum : ‖readout f b‖^2 + ‖readout f c‖^2 ≤ ((p : ℝ)^n)^2 := by
      rw [← tone_energy F t]
      have hle := sum_le_sum_of_subset_of_nonneg (subset_univ ({b,c} : Finset (Word p n)))
        (f := fun u => ‖readout f u‖^2) (fun _ _ _ => sq_nonneg _)
      simpa [Ne.symm hc] using hle
    have he : ((p : ℝ)^n)^2 ≤ ‖readout f b‖^2 := pow_le_pow_left₀ (by positivity) h _
    exact (not_le_of_gt (lt_add_of_pos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))))
      (hsum.trans he)
  have hs (x) : readout f b * wave b x = f x * (p : ℂ)^n := by
    rw [← inversion]
    unfold synth
    rw [sum_eq_single b]
    · intro c _ hc
      rw [hrest c hc, zero_mul]
    · simp
  have hz : readout f b = f 0 * (p : ℂ)^n := by simpa [wave] using hs 0
  refine ⟨a,fun x => ?_⟩
  have hx : f x = f 0 * wave b x := by
    apply mul_right_cancel₀ (qpow_ne_zero (q := p) (n := n))
    rw [← hs, hz]
    ring
  have hw : wave b x = ZMod.stdAddChar (t * pairing a x) := by
    simp only [wave,b,Pi.smul_apply,smul_eq_mul,pairing,mul_sum,mul_assoc]
  rw [hw] at hx
  simp only [f,tone,← AddChar.map_add_eq_mul,← mul_add] at hx
  exact mul_left_cancel₀ ht (ZMod.injective_stdAddChar hx)

theorem tone_product {S : Word p n → Prop} (cover : ∀ b, HasTone F b → S b)
    (missing : MissingRatio S a s) (ht : t ≠ 0) (hs : s ≠ 0) :
    readout (tone F t) (t • a) * readout (tone F (t*s)) ((t*s) • a) =
      readout (tone F (t*(1+s))) ((t*(1+s)) • a) * (p : ℂ)^n := by
  have he : tone F (t*(1+s)) = fun x => tone F t x * tone F (t*s) x := by
    funext x
    simp only [tone,← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [he, ← readout_product, sum_eq_single (t • a)]
  · rw [show (t*(1+s)) • a - t • a = (t*s) • a by
          rw [mul_add,mul_one,add_smul,add_sub_cancel_left]]
  · intro u _ hu
    by_contra hn
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
    let v := (t*(1+s)) • a - u
    have hts := mul_ne_zero ht hs
    have b_id : t • (t⁻¹ • u) = u := smul_inv_smul₀ ht u
    have c_id : (t*s) • ((t*s)⁻¹ • v) = v := smul_inv_smul₀ hts v
    have hb : S (t⁻¹ • u) := by
      apply cover
      refine ⟨t,ht,?_⟩
      rw [b_id]
      exact h1
    have hc : S ((t*s)⁻¹ • v) := by
      apply cover
      refine ⟨t*s,hts,?_⟩
      rw [c_id]
      exact h2
    have hm : t⁻¹ • u + s • ((t*s)⁻¹ • v) = (1+s) • a := by
      have hh : t • (t⁻¹ • u + s • ((t*s)⁻¹ • v)) = t • ((1+s) • a) := by
        rw [smul_add, b_id, ← mul_smul, c_id, ← mul_smul]
        exact add_sub_cancel _ _
      simpa only [inv_smul_smul₀ ht] using congrArg (fun z : Word p n => t⁻¹ • z) hh
    apply hu
    exact b_id.symm.trans (congrArg (fun z : Word p n => t • z) (missing _ _ hb hc hm))
  · simp

theorem ratio_exclusion {S : Word p n → Prop} (cover : ∀ b, HasTone F b → S b)
    (missing : MissingRatio S a s) (hs : s ≠ 0) (hs' : 1+s ≠ 0) (ha : HasTone F a) :
    AffinePhase F := by
  obtain ⟨u,hu,hu'⟩ := ha
  let D := (univ : Finset (ZMod p)).erase 0
  let z := fun t : ZMod p => ‖readout (tone F t) (t • a)‖
  have hdu : u ∈ D := mem_erase.mpr ⟨hu,mem_univ _⟩
  obtain ⟨w,hw,hmax⟩ := exists_max_image D z ⟨u,hdu⟩
  have hw0 := (mem_erase.mp hw).1
  have hpos : 0 < z w := (norm_pos_iff.mpr hu').trans_le (hmax u hdu)
  let t := w / (1+s)
  have ht : t ≠ 0 := div_ne_zero hw0 hs'
  have he : z t * z (t*s) = z w * (p : ℝ)^n := by
    have h := congrArg norm (tone_product cover missing ht hs)
    rw [show t*(1+s) = w from div_mul_cancel₀ w hs', norm_mul, norm_mul, norm_pow,
        Complex.norm_natCast] at h
    exact h
  apply tone_peak_affine (F := F) (a := a) hw0
  apply le_of_mul_le_mul_left _ hpos
  rw [← he]
  exact mul_le_mul (hmax t (by simp [D,ht])) (hmax (t*s) (by simp [D,ht,hs]))
    (norm_nonneg _) hpos.le

end CyclicSupport
end
end

section
open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicSupport

variable {p n : ℕ} [Fact p.Prime]

def toneCoef (F : Word p n → ZMod p) (t : ZMod p) (a : Word p n) :=
  readout (tone F t) (t • a)

def branchTerm (F : Word p n → ZMod p) (t : ZMod p) (a x : Word p n) :=
  toneCoef F t a * wave (t • a) x * tone F (-t) x

def branch (F : Word p n → ZMod p) (C : Finset (Word p n)) (t : ZMod p) (x : Word p n) :=
  ∑ a ∈ C, branchTerm F t a x

def ClosedAt (F : Word p n → ZMod p) (C : Finset (Word p n)) (r : ZMod p) :=
  ∀ a b c, HasTone F a → HasTone F b → HasTone F c →
    r • b - a = (r-1) • c → (a ∈ C ↔ b ∈ C)

variable {F : Word p n → ZMod p} {C : Finset (Word p n)} {t u r : ZMod p}

theorem tone_mul (F : Word p n → ZMod p) (t u : ZMod p) (x : Word p n) :
    tone F t x * tone F u x = tone F (t+u) x := by
  simp only [tone,add_mul,AddChar.map_add_eq_mul]

theorem tone_unit (F : Word p n → ZMod p) (t : ZMod p) (x : Word p n) :
    tone F t x * tone F (-t) x = 1 := by
  rw [tone_mul]
  simp [tone]

theorem branch_total (F : Word p n → ZMod p) (C : Finset (Word p n)) (ht : t ≠ 0)
    (x : Word p n) : branch F C t x + branch F Cᶜ t x = (p : ℂ)^n := by
  have he : Function.Bijective (fun a : Word p n => t • a) := by
    constructor
    · intro y z hyz
      simpa only [inv_smul_smul₀ ht] using congrArg (fun w : Word p n => t⁻¹ • w) hyz
    · exact fun b => ⟨_,smul_inv_smul₀ ht b⟩
  rw [branch,branch, sum_add_sum_compl]
  unfold branchTerm toneCoef
  rw [← sum_mul, Fintype.sum_bijective _ he
    (fun a => readout (tone F t) (t • a) * wave (t • a) x)
    (fun b => readout (tone F t) b * wave b x) (fun _ => rfl)]
  change synth (readout (tone F t)) x * tone F (-t) x = _
  rw [inversion,mul_right_comm,tone_unit,one_mul]

theorem branch_correlation (F : Word p n → ZMod p) (t u : ZMod p) (a b : Word p n) :
    (∑ x, branchTerm F t a x * conj (branchTerm F u b x)) =
    toneCoef F t a * conj (toneCoef F u b) *
      readout (tone F (u-t)) (u • b - t • a) := by
  have hw (x : Word p n) : wave (u • b - t • a) (-x) =
      wave (t • a) x * conj (wave (u • b) x) := by
    rw [sub_eq_add_neg, wave_add_left]
    simp [wave, ← AddChar.map_neg_eq_conj, mul_comm]
  have ht (x : Word p n) : conj (tone F (-u) x) = tone F u x := by
    simp [tone,← AddChar.map_neg_eq_conj]
  rw [readout, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hw]
  simp only [branchTerm,map_mul,ht,sub_eq_add_neg,← tone_mul]
  ring

theorem cross_term_zero (ht : t ≠ 0) (hu : u ≠ 0) (h : ClosedAt F C (u/t))
    {a b : Word p n} (hab : ¬ (a ∈ C ↔ b ∈ C)) :
    ∑ x, branchTerm F t a x * conj (branchTerm F u b x) = 0 := by
  rw [branch_correlation]
  by_contra hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h3,h4⟩ := mul_ne_zero_iff.mp h1
  have ha : HasTone F a := ⟨t,ht,h3⟩
  have hb : HasTone F b := ⟨u,hu,fun he => h4 (by rw [toneCoef,he,map_zero])⟩
  by_cases he : u = t
  · subst u
    have hz : t • b - t • a ≠ (0 : Word p n) := by
      intro e
      have hba : b = a := by
        simpa only [inv_smul_smul₀ ht] using
          congrArg (fun z : Word p n => t⁻¹ • z) (sub_eq_zero.mp e)
      exact hab (by rw [hba])
    have hw (x z : Word p n) : wave z (-x) = wave x (-z) := by
      simp [wave, mul_comm]
    apply h2
    simp only [sub_self,tone,readout,zero_mul,AddChar.map_zero_eq_one,one_mul]
    simp_rw [hw _ (t • b - t • a)]
    rw [orthogonal,ite_eq_right (neg_ne_zero.mpr hz)]
  · let c := (u-t)⁻¹ • (u • b - t • a)
    have hne := sub_ne_zero.mpr he
    have hc : (u-t) • c = u • b - t • a := smul_inv_smul₀ hne _
    apply hab
    apply h _ _ c ha hb ⟨u-t,hne,by rw [hc]; exact h2⟩
    have hh : t • ((u/t) • b - a) = t • ((u/t-1) • c) := by
      rw [smul_sub, ← mul_smul, ← mul_smul, mul_sub, mul_one, mul_div_cancel₀ _ ht, hc]
    simpa only [inv_smul_smul₀ ht] using congrArg (fun z : Word p n => t⁻¹ • z) hh

theorem cross_expand {D : Finset (Word p n)} (F : Word p n → ZMod p) (t u : ZMod p)
    (h : ∀ a ∈ C, ∀ b ∈ D, ∑ x, branchTerm F t a x * conj (branchTerm F u b x) = 0) :
    ∑ x, branch F C t x * conj (branch F D u x) = 0 := by
  simp only [branch,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun b hb => ?_
  rw [sum_comm]
  exact sum_eq_zero (fun a ha => h a ha b hb)

theorem branch_same_ratio (ht : t ≠ 0) (hu : u ≠ 0) (h : ClosedAt F C (u/t)) (x : Word p n) :
    branch F C t x = branch F C u x := by
  have self (z : ZMod p) (hz : z ≠ 0) : ClosedAt F C (z/z) := by
    rw [div_self hz]
    intro a b _ _ _ _ he
    simp only [one_smul,sub_self,zero_smul,sub_eq_zero] at he
    rw [he]
  have c1 : ∀ w z, w ≠ 0 → z ≠ 0 → ClosedAt F C (z/w) →
      ∑ y, branch F C w y * conj (branch F Cᶜ z y) = 0 := by
    intro w z hw hz hc
    exact cross_expand _ _ _ fun _ ha _ hb =>
      cross_term_zero hw hz hc (fun he => mem_compl.mp hb (he.mp ha))
  have c2 : ∑ y, branch F C u y * conj (branch F Cᶜ t y) = 0 := by
    have h' : ∑ y, branch F Cᶜ t y * conj (branch F C u y) = 0 :=
      cross_expand _ _ _ fun _ ha _ hb => cross_term_zero ht hu h
        (fun he => mem_compl.mp ha (he.mpr hb))
    simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm] using
      congrArg (fun v => conj v) h'
  let g := fun y => branch F C t y - branch F C u y
  have hv : ∑ y, g y * conj (branch F Cᶜ t y - branch F Cᶜ u y) = 0 := by
    simp only [g,map_sub,mul_sub,sub_mul,sum_sub_distrib,
      c1 t t ht ht (self _ ht), c1 u u hu hu (self _ hu), c1 t u ht hu h, c2, sub_zero]
  have he (y) : branch F Cᶜ t y - branch F Cᶜ u y = -g y := by
    unfold g
    linear_combination (branch_total F C ht y) - (branch_total F C hu y)
  have hw : (∑ y, ‖g y‖^2) = 0 := by
    apply Complex.ofReal_inj.mp
    simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,Complex.ofReal_zero]
    simpa only [he,map_neg,mul_neg,sum_neg_distrib,neg_eq_zero] using hv
  have hx := (sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖g y‖)).mp hw x (mem_univ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

theorem branch_same_powers (hr : r ≠ 0) (h : ClosedAt F C r)
    (j : ℕ) (x : Word p n) : branch F C 1 x = branch F C (r^j) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ih.trans (branch_same_ratio (pow_ne_zero _ hr) (pow_ne_zero _ hr) ?_ _)
    rwa [pow_succ',mul_div_cancel_right₀ _ (pow_ne_zero j hr)]

theorem branch_generator (hr : r ≠ 0) (h : ClosedAt F C r)
    (hgen : ∀ w : ZMod p, w ≠ 0 → ∃ j : ℕ, w = r^j) (ht : t ≠ 0) (x : Word p n) :
    branch F C t x = branch F C 1 x := by
  obtain ⟨j,rfl⟩ := hgen t ht
  exact (branch_same_powers hr h j x).symm

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {p n : ℕ} [Fact p.Prime]

def RowPermutes (F : Word p n → ZMod p) (U : ZMod p → Word p n) (b : ZMod p → ZMod p) :=
  ∀ x, Function.Bijective (fun i => F (x + U i) + b i)

def SpansRows (U : ZMod p → Word p n) :=
  AddSubgroup.closure {v | ∃ i j, v = U i - U j} = ⊤

variable {F : Word p n → ZMod p} {U : ZMod p → Word p n} {b : ZMod p → ZMod p}
  {C : Finset (Word p n)} {r t : ZMod p}

theorem permuted_constant {f : ZMod p → ZMod p} {g : ZMod p → ℂ}
    (hf : Function.Bijective f)
    (hz : ∀ t : ZMod p, t ≠ 0 → ∑ i, g i * ZMod.stdAddChar (t * f i) = 0)
    (i j : ZMod p) : g i = g j := by
  have key (a : ZMod p) : (∑ k, g k) = g a * (p : ℂ) := by
    let L := fun t : ZMod p => (∑ k, g k * ZMod.stdAddChar (t * f k)) *
      ZMod.stdAddChar (t * (-f a))
    have h0 : ∑ t, L t = ∑ k, g k := by
      rw [sum_eq_single (0 : ZMod p)]
      · simp [L]
      · intro w _ hw
        simp only [L,hz w hw,zero_mul]
      · simp
    rw [← h0]
    simp only [L,sum_mul,mul_assoc,← AddChar.map_add_eq_mul,← mul_add]
    rw [sum_comm]
    simp only [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,
      ← sub_eq_add_neg,sub_eq_zero,hf.injective.eq_iff]
    simp
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℂ) ≠ 0)
    ((key i).symm.trans (key j))

theorem row_vanish (h : RowPermutes F U b) (ht : t ≠ 0) (x : Word p n) :
    ∑ i, tone F t (x + U i) * ZMod.stdAddChar (t * b i) = 0 := by
  have hz : ∑ y, ZMod.stdAddChar (y*t) = 0 := by
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ite_eq_right ht,
      Nat.cast_zero]
  rw [← hz]
  refine Fintype.sum_bijective _ (h x) _ _ ?_
  intro i
  simp only [tone,mul_add,AddChar.map_add_eq_mul,mul_comm]

theorem branch_wave (F : Word p n → ZMod p) (C : Finset (Word p n)) (t : ZMod p)
    (x : Word p n) : branch F C t x * tone F t x =
      ∑ a ∈ C, toneCoef F t a * wave (t • a) x := by
  rw [branch,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [branchTerm,mul_assoc,mul_comm (tone F (-t) x),tone_unit,mul_one]

theorem branch_vanish (h : RowPermutes F U b) (ht : t ≠ 0) (C : Finset (Word p n))
    (x : Word p n) : ∑ i, branch F C t (x + U i) *
      ZMod.stdAddChar (t * (F (x + U i) + b i)) = 0 := by
  have e (i) : ZMod.stdAddChar (t * (F (x + U i) + b i)) =
      tone F t (x + U i) * ZMod.stdAddChar (t * b i) := by
    rw [tone,mul_add,AddChar.map_add_eq_mul]
  simp only [e,← mul_assoc,branch_wave,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  have hv : ∑ i, toneCoef F t a * wave (t • a) (U i) * ZMod.stdAddChar (t * b i) = 0 := by
    simp only [toneCoef,← readout_translate]
    simp only [readout,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    simp_rw [mul_right_comm _ (wave (t • a) (-y)) (ZMod.stdAddChar _)]
    rw [← sum_mul,row_vanish h ht,zero_mul]
  simp_rw [wave_add, mul_comm (wave _ x), ← mul_assoc,
    mul_right_comm _ (wave _ x)]
  rw [← sum_mul,hv,zero_mul]

theorem rows_force_constant (hs : SpansRows U) {g : Word p n → ℂ}
    (h : ∀ x i j, g (x + U i) = g (x + U j)) (x : Word p n) : g x = g 0 := by
  have hx : x ∈ AddSubgroup.closure {v | ∃ i j, v = U i - U j} := by
    rw [show AddSubgroup.closure _ = ⊤ from hs]
    exact AddSubgroup.mem_top _
  have hper : ∀ y, g (y + x) = g y := by
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i,j,rfl⟩ := hz
      intro y
      simpa only [show y - U j + U i = y + (U i - U j) by abel,sub_add_cancel]
        using h (y-U j) i j
    | zero => simp
    | add a d _ _ ha hd => intro y; rw [← add_assoc,hd,ha]
    | neg z _ hz => intro y; simpa using (hz (y + -z)).symm
  simpa using hper 0

theorem branch_constant (hs : SpansRows U) (h : RowPermutes F U b)
    (hb : ∀ t : ZMod p, t ≠ 0 → ∀ x, branch F C t x = branch F C 1 x)
    (x : Word p n) : branch F C 1 x = branch F C 1 0 := by
  refine rows_force_constant hs (fun y i j => permuted_constant (h y)
    (g := fun k => branch F C 1 (y + U k)) ?_ i j) _
  intro t ht
  simp only [← hb t ht]
  exact branch_vanish h ht _ _

theorem branch_off {a : Word p n} (ha : a ∉ C) (ht : t ≠ 0) (F : Word p n → ZMod p) :
    readout (fun x => branch F C t x * tone F t x) (t • a) = 0 := by
  simp only [readout,branch_wave,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  have e (x : Word p n) : wave (t • d) x * wave (t • a) (-x) =
      wave x (t • d - t • a) := by
    rw [sub_eq_add_neg,wave_add]
    simp [wave,mul_comm]
  have hda : t • d - t • a ≠ (0 : Word p n) := by
    intro he
    have : d = a := by
      simpa only [inv_smul_smul₀ ht] using
        congrArg (fun w : Word p n => t⁻¹ • w) (sub_eq_zero.mp he)
    exact ha (this ▸ hd)
  simp only [mul_assoc,e,← mul_sum,orthogonal,ite_eq_right hda,mul_zero]

theorem branch_zero_outside (hs : SpansRows U) (h : RowPermutes F U b)
    (hb : ∀ t : ZMod p, t ≠ 0 → ∀ x, branch F C t x = branch F C 1 x)
    {a : Word p n} (ha : HasTone F a) (hout : a ∉ C) : branch F C 1 0 = 0 := by
  obtain ⟨t,ht,ha⟩ := ha
  have e := branch_off hout ht F
  simp only [readout,hb t ht,branch_constant hs h hb,
    mul_assoc,← mul_sum] at e
  exact (mul_eq_zero.mp e).resolve_right ha

theorem branch_connected (hs : SpansRows U) (h : RowPermutes F U b)
    (hb : ∀ t : ZMod p, t ≠ 0 → ∀ x, branch F C t x = branch F C 1 x)
    {a d : Word p n} (ha : HasTone F a) (hd : HasTone F d) : a ∈ C → d ∈ C := by
  intro hin
  by_contra hout
  have hcc (t : ZMod p) (ht : t ≠ 0) (x) : branch F Cᶜ t x = branch F Cᶜ 1 x := by
    linear_combination (branch_total F C ht x) - (branch_total F C one_ne_zero x) - (hb t ht x)
  have z₁ := branch_zero_outside hs h hb hd hout
  have z₂ := branch_zero_outside hs h hcc ha (notMem_compl.mpr hin)
  have e := branch_total F C one_ne_zero 0
  rw [z₁,z₂,zero_add] at e
  exact qpow_ne_zero e.symm

theorem generator_connected (hs : SpansRows U) (h : RowPermutes F U b)
    (hr : r ≠ 0) (hc : ClosedAt F C r) (hgen : ∀ w : ZMod p, w ≠ 0 → ∃ j : ℕ, w = r^j)
    {a d : Word p n} (ha : HasTone F a) (hd : HasTone F d) : a ∈ C → d ∈ C :=
  branch_connected hs h (fun _ ht => branch_generator hr hc hgen ht) ha hd

theorem branch_generated (l : List (ZMod p)) (hl : ∀ k ∈ l, ClosedAt F C k)
    (ht : l.prod ≠ 0) (x : Word p n) : branch F C l.prod x = branch F C 1 x := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.prod_cons] at ht ⊢
    have hn := (mul_ne_zero_iff.mp ht).2
    refine (branch_same_ratio hn ht ?_ _).symm.trans (ih (fun z hz => hl _ (by simp [hz])) hn)
    rw [mul_div_cancel_right₀ _ hn]
    exact hl _ (by simp)

theorem generators_connected (hs : SpansRows U) (h : RowPermutes F U b)
    (hg : ∀ t : ZMod p, t ≠ 0 → ∃ l : List (ZMod p), l.prod = t ∧ ∀ k ∈ l, ClosedAt F C k)
    {a d : Word p n} (ha : HasTone F a) (hd : HasTone F d) : a ∈ C → d ∈ C := by
  refine branch_connected hs h ?_ ha hd
  intro t ht
  obtain ⟨l,rfl,hl⟩ := hg t ht
  exact branch_generated l hl ht

end CyclicSupport
end
end

theorem Conjectures.ArxivProblems.TilingSpectrumRatioConnectivity :
  (by
  classical
  exact ∀ (p n : ℕ) [Fact p.Prime],
    let X := Fin n → ZMod p
    let active := fun (F : X → ZMod p) (a : X) =>
      ∃ t : ZMod p, t ≠ 0 ∧ (∑ x : X, ZMod.stdAddChar (t * F x) *
        ZMod.stdAddChar (∑ i, (t • a) i * (-x) i)) ≠ (0:ℂ)
    ∀ (F : X → ZMod p) (U : ZMod p → X) (b : ZMod p → ZMod p) (C : Finset X),
    AddSubgroup.closure {v | ∃ i j, v = U i - U j} = ⊤ →
    (∀ x, Function.Bijective (fun i => F (x + U i) + b i)) →
    (∀ t : ZMod p, t ≠ 0 → ∃ l : List (ZMod p), l.prod = t ∧ ∀ k ∈ l,
      ∀ a d c, active F a → active F d → active F c →
        k • d - a = (k-1) • c → (a ∈ C ↔ d ∈ C)) →
    ∀ a d, active F a → active F d → a ∈ C → d ∈ C) := by
  intro p n _ X active F U b C spans rows gen a d ha hd
  exact CyclicSupport.generators_connected (F:=F) (U:=U) (b:=b) (C:=C) spans rows gen ha hd
