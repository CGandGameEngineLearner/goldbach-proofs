import Mathlib

/- Projective row orbits for exact maximum representations.
Original proof for Goldbach AI Foundations, building on the question
L-ai-foundations-relu-pair-feature-barrier. Background on permutation
averages includes L-ai-foundations-relu-orbit-average and Rueß et al.,
https://arxiv.org/abs/2607.21651v2 . -/

open Finset

noncomputable section

namespace OrbitGap

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def diff (a : G) (f : G → ℝ) (x : G) := f (x+a) - f x

def Deg : ℕ → (G → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ a, Deg d (diff a f)

variable {a : G} {f g : G → ℝ} {d e : ℕ}

theorem deg_const (c : ℝ) (d : ℕ) : Deg (G := G) d (fun _ => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    rw [Deg]
    intro a
    unfold diff
    simpa only [sub_self] using ih 0

theorem Deg.up (hf : Deg d f) : Deg (d+1) f := by
  induction d generalizing f with
  | zero =>
    rw [Deg] at hf
    rw [Deg]
    intro a
    have : diff a f = fun _ => 0 := funext fun x => sub_eq_zero.mpr (hf _ _)
    rw [this]
    exact deg_const _ _
  | succ d ih =>
    rw [Deg] at hf ⊢
    exact fun a => ih (hf a)

theorem Deg.mono (hf : Deg d f) (h : d ≤ e) : Deg e f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.up

theorem Deg.add (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    rw [Deg] at *
    exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ d ih =>
    rw [Deg] at hf hg ⊢
    intro a
    convert ih (hf a) (hg a) using 1
    ext x
    simp only [diff]
    ring

theorem Deg.affine (hf : Deg d f) (u : H → G)
    (hu : ∀ b, ∃ c, ∀ x, u (x+b) = u x + c) : Deg d (fun x => f (u x)) := by
  induction d generalizing f with
  | zero =>
    rw [Deg] at *
    exact fun _ _ => hf _ _
  | succ d ih =>
    rw [Deg] at hf ⊢
    intro a
    obtain ⟨b,hb⟩ := hu a
    unfold diff
    simpa only [diff,hb] using ih (hf b)

theorem Deg.shift (hf : Deg d f) (a : G) : Deg d (fun x => f (x+a)) :=
  hf.affine _ (fun b => ⟨b,fun _ => add_right_comm _ _ _⟩)

theorem Deg.mul (hf : Deg d f) (hg : Deg e g) : Deg (d+e) (fun x => f x * g x) := by
  induction d generalizing f e g with
  | zero =>
    rw [Nat.zero_add]
    induction e generalizing g with
    | zero =>
      rw [Deg] at *
      exact fun x y => congrArg₂ (· * ·) (hf x y) (hg x y)
    | succ e ih =>
      rw [Deg] at hg
      rw [Deg] at hf
      rw [Deg]
      intro a
      convert ih (hg a) using 1
      ext x
      simp only [diff, hf (x+a) x]
      ring
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      rw [Nat.add_zero, Deg]
      intro a
      rw [Deg] at hf
      have hc := hg
      rw [Deg] at hc
      convert ih (hf a) hg using 1
      ext x
      simp only [diff, hc (x+a) x]
      ring
    | succ e jh =>
      rw [Nat.add_succ,Deg]
      intro a
      have H := hf
      rw [Deg] at H hg
      have L := ih (H a) (hg := (show Deg (e+1) g from by rw [Deg]; exact hg).shift a)
      rw [show d+(e+1)=d+1+e by omega] at L
      convert L.add (jh (hg a)) using 1
      ext x
      simp only [diff]
      ring

theorem Deg.smul (hf : Deg d f) (c : ℝ) : Deg d (fun x => c * f x) := by
  simpa only [Nat.zero_add] using (deg_const (G := G) c 0).mul hf

theorem Deg.sub (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem deg_sum {I : Type*} {s : Finset I} {u : I → G → ℝ}
    (hu : ∀ i ∈ s, Deg d (u i)) : Deg d (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using deg_const (G := G) 0 d
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hu i (mem_insert_self _ _)).add (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem deg_prod {I : Type*} (s : Finset I) {u : I → G → ℝ}
    (hu : ∀ i, Deg d (u i)) : Deg (#s * d) (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact deg_const _ _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    simp only [prod_insert hi]
    exact (hu i).mul ih

def Aff (u : G → ℤ) : Prop := ∀ a, ∃ b, ∀ x, u (x+a) = u x + b

theorem Aff.deg {u : G → ℤ} (hu : Aff u) : Deg 1 (fun x => (u x : ℝ)) := by
  change ∀ a, ∀ x y, (u (x+a) : ℝ) - (u x : ℝ) = (u (y+a) : ℝ) - (u y : ℝ)
  intro a x y
  obtain ⟨b,hb⟩ := hu a
  rw [hb,hb,Int.cast_add,Int.cast_add]
  ring

theorem aff_const (c : ℤ) : Aff (G := G) (fun _ => c) :=
  fun _ => ⟨0, fun _ => (add_zero _).symm⟩

theorem aff_id : Aff (fun x : ℤ => x) := fun a => ⟨a, fun _ => rfl⟩

theorem aff_app {I : Type*} (i : I) : Aff (fun x : I → ℤ => x i) :=
  fun a => ⟨a i, fun _ => rfl⟩

theorem Aff.offset {u : G → ℤ} (hu : Aff u) (c : ℤ) : Aff (fun x => u x + c) := by
  intro a
  obtain ⟨b,hb⟩ := hu a
  exact ⟨b,fun x => by dsimp; rw [hb,add_right_comm]⟩

def pref (f : ℤ → ℝ) (u : ℤ) := ∑ i ∈ Ico 0 u, f i - ∑ i ∈ Ico u 0, f i

theorem pref_sub {l u : ℤ} (f : ℤ → ℝ) (h : l ≤ u) :
    pref f u - pref f l = ∑ i ∈ Ico l u, f i := by
  unfold pref
  rcases le_total 0 l with hl | hl
  · rw [Ico_eq_empty_of_le hl,Ico_eq_empty_of_le (hl.trans h),
      ← Ico_union_Ico_eq_Ico hl h,sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
    simp
  rcases le_total u 0 with hu | hu
  · rw [Ico_eq_empty_of_le hu,Ico_eq_empty_of_le (h.trans hu),
      ← Ico_union_Ico_eq_Ico h hu,sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
    simp
  rw [Ico_eq_empty_of_le hu,Ico_eq_empty_of_le hl,← Ico_union_Ico_eq_Ico hl hu,sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
  simp [add_comm]

theorem pref_shift (f : ℤ → ℝ) (u b : ℤ) :
    pref f (u+b) - pref f u = pref (fun i => f (u+i)) b := by
  have H : pref (fun i => f (u+i)) b =
      (∑ i ∈ Ico u (u+b), f i) - ∑ i ∈ Ico (u+b) u, f i := by
    unfold pref
    rw [sum_Ico_add,sum_Ico_add,zero_add,add_comm b]
  rw [H]
  rcases le_total u (u+b) with h|h
  · rw [pref_sub f h,Ico_eq_empty_of_le h,sum_empty,sub_zero]
  · rw [Ico_eq_empty_of_le h,sum_empty,← pref_sub f h]
    ring

theorem deg_fixed {F : G → ℤ → ℝ} (hF : ∀ i, Deg d (fun x => F x i)) (t : ℤ) :
    Deg d (fun x => pref (F x) t) :=
  (deg_sum (u := fun i x => F x i) (fun i _ => hF i)).sub
    (deg_sum (u := fun i x => F x i) (fun i _ => hF i))

theorem pref_diff (A B : ℤ → ℝ) (t : ℤ) :
    pref (fun i => A i - B i) t = pref A t - pref B t := by
  simp only [pref,sum_sub_distrib]
  ring

theorem deg_pref {F : G × ℤ → ℝ} (hF : Deg d F) {u : G → ℤ} (hu : Aff u) :
    Deg (d+1) (fun x => pref (fun i => F (x,i)) (u x)) := by
  suffices step : ∀ k (A : G × ℤ → ℝ), Deg k A → ∀ a : G,
      Deg k (diff a (fun x => pref (fun i => A (x,i)) (u x))) by
    exact step _ _ hF
  intro k
  induction k with
  | zero =>
    intro A h a
    obtain ⟨b,hb⟩ := hu a
    rw [Deg] at h
    have e : ∀ y, A y = A 0 := fun y => h y 0
    convert deg_const (G := G) (pref (fun _ => A 0) b) 0 using 1
    ext x
    unfold diff
    simp only [e,hb,pref_shift]
  | succ k ih =>
    intro A h a
    obtain ⟨b,hb⟩ := hu a
    have ht : Deg (k+1) (fun x => pref (fun i => A (x+a,u x + i)) b) := by
      apply deg_fixed (F := fun x i => A (x+a,u x + i))
      intro i
      apply h.affine (fun x => (x+a,u x + i))
      intro c
      obtain ⟨v,hv⟩ := hu c
      exact ⟨(c,v),fun x => by
        simp only [Prod.mk_add_mk,hv]
        congr 1 <;> abel⟩
    rw [Deg] at h
    have U : Deg (k+1) (fun x => pref (fun i => diff (a,0) A (x,i)) (u x)) :=
      ih _ (h (a,0))
    convert ht.add U using 1
    ext x
    unfold diff
    simp only [Prod.mk_add_mk,add_zero,hb,pref_diff]
    rw [← pref_shift (fun i => A (x+a,i)) (u x) b]
    ring

def between (F : ℤ → ℝ) (l u : ℤ) := pref F u - pref F l

theorem deg_between {F : G × ℤ → ℝ} (hF : Deg d F)
    {l u : G → ℤ} (hl : Aff l) (hu : Aff u) :
    Deg (d+1) (fun x => between (fun i => F (x,i)) (l x) (u x)) :=
  (deg_pref hF hu).sub (deg_pref hF hl)

theorem along_eq (v : G) (h : ∀ y, f (y+v) = f y) (x : G) (k : ℤ) :
    f (x+k • v) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_smul,one_smul,← add_assoc,h,ih]
  | pred i ih =>
    rw [← h (x + _),add_assoc,← add_one_zsmul,sub_add_cancel,ih]

theorem int_zero {A : ℤ → ℝ} (ha : Deg d A) (a : ℤ)
    (h : ∀ i, a ≤ i → i ≤ a + d → A i = 0) : ∀ i, A i = 0 := by
  induction d generalizing A with
  | zero =>
    intro i
    rw [Deg] at ha
    rw [ha i a,h a le_rfl (by omega)]
  | succ d ih =>
    rw [Deg] at ha
    have ht := ih (ha 1) (fun i hi hi' => by
      unfold diff
      rw [h i hi (by omega),h (i+1) (by omega) (by omega),sub_zero])
    intro i
    have he := along_eq 1 (f := A) (fun x => sub_eq_zero.mp (ht x)) a (i-a)
    simpa using he.trans (h a le_rfl (by omega))

variable {I : Type*} [LinearOrder I] [Fintype I]

def Grid (d : ℕ) (t : I → ℤ) : Prop := Monotone t ∧ ∀ i, 0 ≤ t i ∧ t i ≤ d

theorem grid_zero {W : (I → ℤ) → ℝ} (hw : Deg d W) (r : I → ℤ)
    (h : ∀ t, Grid d t → W (r+t) = 0) : ∀ x, W x = 0 := by
  have h0 : W r = 0 := by
    simpa using h 0 ⟨fun _ _ _ => le_rfl,fun _ => by simp⟩
  induction d generalizing W with
  | zero =>
    rw [Deg] at hw
    exact fun x => (hw x r).trans h0
  | succ d ih =>
    rw [Deg] at hw
    have slide (u : I → ℤ) (hu : Grid 1 u) (x : I → ℤ) : W (x+u) = W x := by
      have aux (t : I → ℤ) (ht : Grid d t) : diff u W (r+t) = 0 := by
        unfold diff
        rw [add_assoc, h (t+u), h t, sub_zero]
        · exact ⟨ht.1,fun i => by have := ht.2 i; omega⟩
        refine ⟨ht.1.add hu.1,fun i => ?_⟩
        rw [Pi.add_apply]
        have := ht.2 i
        have := hu.2 i
        omega
      apply sub_eq_zero.mp
      exact ih (hw u) aux (by simpa using aux 0 ⟨fun _ _ _ => le_rfl,fun _ => by simp⟩) x
    have single (i : I) (x : I → ℤ) : W (x+Pi.single i 1) = W x := by
      let u (j : I) : ℤ := if i ≤ j then 1 else 0
      let v (j : I) : ℤ := if i < j then 1 else 0
      have hu : Grid 1 u := by
        constructor
        · intro j k jk
          unfold u
          split_ifs <;> first | decide | order
        · intro j;unfold u;split_ifs <;> simp
      have hv : Grid 1 v := by
        constructor
        · intro j k jk
          unfold v
          split_ifs <;> first | decide | order
        · intro j;unfold v;split_ifs <;> simp
      have he : Pi.single i (1 : ℤ) + v = u := by
        ext j
        simp only [Pi.add_apply,Pi.single_apply,v,u]
        rcases lt_trichotomy j i with l|l|l
        · simp [l.ne,not_lt.mpr l.le,not_le.mpr l]
        · simp [l]
        · simp [l.ne',l,l.le]
      rw [← slide v hv (x+_),add_assoc,he,slide u hu]
    intro x
    let addAt (i : I) : I → ℤ := Pi.single i (x i - r i)
    have acc (s : Finset I) : W (r + ∑ i ∈ s, addAt i) = 0 := by
      induction s using Finset.induction_on with
      | empty => simpa
      | @insert i s hi jh =>
        rw [sum_insert hi,add_comm (addAt i),← add_assoc]
        have eq : addAt i = (x i - r i) • Pi.single i (1 : ℤ) := by
          ext j
          simp only [addAt,Pi.single_apply,Pi.smul_apply]
          split <;> simp
        rw [eq,along_eq _ (single i),jh]
    have he : r + ∑ i, addAt i = x := by
      ext j
      rw [Pi.add_apply, Finset.sum_apply]
      dsimp only [addAt]
      rw [Fintype.sum_pi_single j (fun i => x i - r i)]
      omega
    exact he ▸ acc univ

omit [LinearOrder I] [Fintype I] in

theorem avoid_one {W : (I → ℤ) → ℝ} (hw : Deg d W) (i : I) (L M : ℝ)
    (hc : L ≠ 0 ∨ M ≠ 0) (h : ∀ x, W x * (L - (x i : ℝ) * M) = 0) :
    ∀ x, W x = 0 := by
  intro x
  rcases mul_eq_zero.mp (h x) with h0|h0
  · exact h0
  have hm : M ≠ 0 := fun he => hc.elim (fun e => e (by simpa [he] using h0)) (· he)
  let a (t : ℤ) (j : I) := x j + t
  have hw' := hw.affine a (H := ℤ) (fun b => ⟨fun _ => b,fun t => by ext;exact (add_assoc ..).symm⟩)
  have aux (t : ℤ) (ht : 1 ≤ t) (_ : t ≤ 1 + d) : W (a t) = 0 := by
    apply (mul_eq_zero.mp (h (a t))).resolve_right
    intro E
    simp only [a,Int.cast_add] at E
    have : (t : ℝ) * M = 0 := by linarith
    exact (mul_ne_zero (by exact_mod_cast show t ≠ 0 by omega) hm) this
  have := int_zero hw' 1 aux 0
  simpa [a] using this

def visible (L M : I → ℝ) (i : I) (x : I → ℤ) :=
  (L i - (x i : ℝ)*M i) * (L i - ((x i : ℝ)-1)*M i)

omit [LinearOrder I] [Fintype I] in

theorem deg_visible (L M : I → ℝ) (i : I) : Deg 2 (visible L M i) := by
  have h := (aff_app i).deg.mul (deg_const (G := I → ℤ) (M i) 0)
  have h' := ((aff_app i).deg.sub (deg_const 1 1)).mul (deg_const (G := I → ℤ) (M i) 0)
  exact ((deg_const (L i) 1).sub h).mul ((deg_const (L i) 1).sub h')

theorem grid_pick {W : (I → ℤ) → ℝ} (hw : Deg d W) (hw' : ∃ x, W x ≠ 0)
    (L M : I → ℝ) (hn : ∀ i, L i ≠ 0 ∨ M i ≠ 0) (r : I → ℤ) :
    ∃ t, Grid (d + Fintype.card I * 2) t ∧ W (r+t) ≠ 0 ∧
      ∀ i, visible L M i (r+t) ≠ 0 := by
  have good (s : Finset I) : Deg (d + #s * 2)
      (fun x => W x * ∏ i ∈ s, visible L M i x) := hw.mul (deg_prod s (deg_visible L M))
  have nz (s : Finset I) : ∃ x, W x * (∏ i ∈ s, visible L M i x) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      by_contra! h
      let A (x : I → ℤ) := W x * (∏ j ∈ s, visible L M j x)
      have ha : Deg (d + #s * 2) A := good s
      have hb := ha.mul ((deg_const (L i) 1).sub
        ((aff_app i).deg.mul (deg_const (M i) 0)))
      have hc : L i + M i ≠ 0 ∨ M i ≠ 0 := by
        by_cases he : M i = 0
        · simpa [he] using hn i
        · exact .inr he
      obtain ⟨x,hx⟩ := ih
      apply hx
      apply avoid_one ha i _ _ (hn i)
      apply avoid_one hb i _ _ hc
      intro y
      have hy := h y
      rw [prod_insert hi] at hy
      unfold A visible at *
      convert hy using 1
      ring
  by_contra! h
  obtain ⟨x,hx⟩ := nz univ
  apply hx
  apply grid_zero (good univ) r
  intro t ht
  by_cases he : W (r+t) = 0
  · rw [he,zero_mul]
  rw [card_univ] at ht
  obtain ⟨i,hi⟩ := h t ht he
  rw [prod_eq_zero (mem_univ i) hi,mul_zero]

end OrbitGap

open Finset

noncomputable section

namespace OrbitGap

def Place {I : Type} [LinearOrder I] (n : ℤ) (x : I → ℤ) :=
  StrictMono x ∧ ∀ i, 1 ≤ x i ∧ x i ≤ n

def sites (n : ℤ) (I : Type) [LinearOrder I] [Fintype I] : Finset (I → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : I => Icc 1 n)).filter StrictMono

variable {I : Type} [LinearOrder I] [Fintype I] {n : ℤ} {x : I → ℤ}

@[simp]
theorem mem_sites : x ∈ sites n I ↔ Place n x := by
  classical
  simp only [sites,mem_filter,Fintype.mem_piFinset,mem_Icc,Place,and_comm]

section

omit [Fintype I]

abbrev Others (a : I) := {i : I // i ≠ a}

def omitAt (a : I) (x : I → ℤ) (i : Others a) := x i.val

def fillAt (a : I) (y : Others a → ℤ) (t : ℤ) (i : I) :=
  if h : i ≠ a then y ⟨i,h⟩ else t

@[simp] theorem fill_self (a : I) (y : Others a → ℤ) (t : ℤ) :
    fillAt a y t a = t := by simp [fillAt]

@[simp] theorem omit_fill (a : I) (y : Others a → ℤ) (t : ℤ) :
    omitAt a (fillAt a y t) = y := by
  ext i; simp [omitAt,fillAt,i.property]

@[simp] theorem fill_omit (a : I) (x : I → ℤ) :
    fillAt a (omitAt a x) (x a) = x := by
  ext i;by_cases e : i = a <;> simp [e,fillAt,omitAt]

theorem Place.omit (hx : Place n x) (a : I) : Place n (omitAt a x) :=
  ⟨fun _ _ h => hx.1 h, fun i => hx.2 i⟩

end

theorem limits (a : I) (hn : 0 ≤ n) :
    ∃ l u : (Others a → ℤ) → ℤ, Aff l ∧ Aff u ∧
      ∀ y : Others a → ℤ, Place n y →
      l y ≤ u y ∧ ∀ t, Place n (fillAt a y t) ↔ t ∈ Ico (l y) (u y) := by
  let J := Others a
  have lower : ∃ l : (Others a → ℤ) → ℤ, Aff l ∧ ∀ y, Place n y →
      (1 ≤ l y ∧ l y ≤ n+1) ∧
      (∀ t, l y ≤ t ↔ 1 ≤ t ∧ ∀ i : J, i.val < a → y i < t) ∧
      ∀ j : J, a < j.val → l y ≤ y j := by
    let B := univ.filter (fun i : Others a => i.val < a)
    by_cases hb : B.Nonempty
    · let i := B.max' hb
      have hi := (mem_filter.mp (max'_mem B hb)).2
      refine ⟨fun y => y i + 1, (aff_app i).offset 1,fun y hy => ?_⟩
      dsimp only
      have ri := hy.2 i
      refine ⟨by omega,fun t => ⟨fun ht => ⟨by omega,fun k hk => ?_⟩,
        fun ht => by have := ht.2 i hi;omega⟩,fun j hj => ?_⟩
      · have : k ≤ i := le_max' B k (mem_filter.mpr ⟨mem_univ _,hk⟩)
        have := hy.1.monotone this
        omega
      · have : y i < y j := hy.1 (show i.val < j.val from lt_trans hi hj)
        omega
    · refine ⟨fun _ => 1, aff_const 1, fun y hy => ⟨by dsimp;omega,
        fun t => ⟨fun ht => ⟨ht,fun k hk => ?_⟩,And.left⟩,fun j _ => (hy.2 j).1⟩⟩
      exact False.elim (hb ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)
  obtain ⟨l,hl,bl⟩ := lower
  have upper : ∃ u : (Others a → ℤ) → ℤ, Aff u ∧ ∀ y, Place n y →
      l y ≤ u y ∧ (∀ t, t < u y ↔ t ≤ n ∧ ∀ j : J, a < j.val → t < y j) := by
    let B := univ.filter (fun i : Others a => a < i.val)
    by_cases hb : B.Nonempty
    · let i := B.min' hb
      have hi := (mem_filter.mp (min'_mem B hb)).2
      refine ⟨fun y => y i,aff_app i,fun y hy =>
        ⟨(bl y hy).2.2 i hi,fun t => ⟨fun ht => ⟨ht.le.trans (hy.2 _).2,fun j hj => ?_⟩,
          fun ht => ht.2 i hi⟩⟩⟩
      exact lt_of_lt_of_le ht (hy.1.monotone (min'_le B j (mem_filter.mpr ⟨mem_univ _,hj⟩)))
    · refine ⟨fun _ => n+1,aff_const _,fun y hy =>
        ⟨(bl y hy).1.2,fun t => ⟨fun ht => ⟨by dsimp only at ht;omega,fun k hk => ?_⟩,
          fun ht => by dsimp only;have := ht.1;omega⟩⟩⟩
      exact False.elim (hb ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)
  obtain ⟨u,hu,bu⟩ := upper
  refine ⟨l,u,hl,hu,fun y hy => ⟨(bu y hy).1,fun t => ?_⟩⟩
  rw [mem_Ico,(bl y hy).2.1,(bu y hy).2]
  constructor
  · intro hp
    have ht := hp.2 a
    rw [fill_self] at ht
    refine ⟨⟨ht.1,fun i hi => ?_⟩,ht.2,fun j hj => ?_⟩
    · simpa [fillAt,i.property] using hp.1 hi
    · simpa [fillAt,j.property] using hp.1 hj
  rintro ⟨⟨ht,hl'⟩,ht',hu'⟩
  constructor
  · intro i j ij
    by_cases hi : i = a
    · subst i;simpa [fillAt,ij.ne'] using hu' ⟨j,ij.ne'⟩ ij
    by_cases hj : j = a
    · subst j;simpa [fillAt,hi] using hl' ⟨i,hi⟩ ij
    simpa [fillAt,hi,hj] using hy.1 (show (⟨i,hi⟩ : Others a) < ⟨j,hj⟩ from ij)
  intro i
  by_cases hi : i = a
  · simpa [hi] using And.intro ht ht'
  simpa [fillAt,hi] using hy.2 ⟨i,hi⟩

theorem card_drop (a : I) : Fintype.card (Others a) + 1 = Fintype.card I := by
  have hh : Fintype.card {x : I // x = a} = 1 := Fintype.card_unique
  have := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨a⟩)
  unfold Others
  rw [Fintype.card_subtype_compl (fun i : I => i = a),hh]
  omega

theorem project (a : I) (hn : 0 ≤ n) {d : ℕ} {W : (I → ℤ) → ℝ} (hw : Deg d W) :
    ∃ U : (Others a → ℤ) → ℝ, Deg (d+1) U ∧ ∀ g : (Others a → ℤ) → ℝ,
      ∑ x ∈ sites n I, W x * g (omitAt a x) =
        ∑ y ∈ sites n (Others a), U y * g y := by
  obtain ⟨l,u,hl,hu,hs⟩ := limits a hn
  let F (z : (Others a → ℤ) × ℤ) := W (fillAt a z.1 z.2)
  have hf : Deg d F := by
    apply hw.affine (fun z : (Others a → ℤ) × ℤ => fillAt a z.1 z.2)
    intro v
    refine ⟨fillAt a v.1 v.2,fun z => ?_⟩
    ext i
    by_cases h : i = a <;> simp [fillAt,h]
  refine ⟨_,deg_between hf hl hu,fun g => ?_⟩
  let t (y : Others a → ℤ) := Ico (l y) (u y)
  calc
    _ = ∑ y ∈ sites n (Others a), ∑ j ∈ t y, F (y,j) * g y := by
      rw [sum_sigma' (sites n (Others a)) (σ := fun _ => ℤ)]
      refine sum_bij' (fun x _ => ⟨omitAt a x,x a⟩) (fun z _ => fillAt a z.1 z.2)
        (fun x hx => ?_) (fun z hz => ?_) (by simp) (by simp) (by simp [F])
      · have h := mem_sites.mp hx
        rw [mem_sigma]
        exact ⟨mem_sites.mpr (h.omit a),((hs _ (h.omit a)).2 (x a)).mp (by simpa)⟩
      · rw [mem_sigma] at hz
        exact mem_sites.mpr (((hs _ (mem_sites.mp hz.1)).2 z.2).mpr hz.2)
    _ = _ := by
      refine sum_congr rfl fun y hy => ?_
      rw [between,pref_sub _ (hs _ (mem_sites.mp hy)).1,sum_mul]

theorem marginal (hn : 0 ≤ n) {B d : ℕ} {W : (I → ℤ) → ℝ} (hw : Deg d W)
    (hB : d + Fintype.card I ≤ B) (a : I) :
    ∃ m : ℤ → ℝ, Deg B m ∧ ∀ p, 0 ≤ p → p ≤ n →
      (∑ x ∈ sites n I, W x * (if x a ≤ p then 1 else 0)) = m p := by
  classical
  induction sizeEq : Fintype.card I using Nat.strong_induction_on generalizing I d with
  | ind N ih =>
    by_cases h : ∀ i : I, i = a
    · let F (x : ℤ × ℤ) := W (fun _ => x.2)
      have hf : Deg d F :=
        hw.affine _ (fun b => ⟨fun _ => b.2,fun _ => rfl⟩)
      have hb := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨a⟩)
      refine ⟨_,(deg_between hf (aff_const 1) (aff_id.offset 1)).mono (show d+1 ≤ B by omega),
        fun p hp hp' => ?_⟩
      simp only [mul_ite,mul_one,mul_zero]
      rw [between,pref_sub _ (by omega),← sum_filter]
      refine sum_bij' (fun x _ => x a) (fun t _ _ => t)
        (fun x hx => ?_) (fun t ht => ?_) (fun x _ => ?_) (fun _ _ => rfl) (fun x _ => ?_)
      · simp only [mem_filter,mem_sites] at hx
        rw [mem_Ico]
        have := (hx.1.2 a).1
        omega
      · rw [mem_filter,mem_sites]
        rw [mem_Ico] at ht
        exact ⟨⟨fun i j hij => False.elim ((ne_of_lt hij) ((h i).trans (h j).symm)),
          fun _ => by dsimp;omega⟩,by dsimp;omega⟩
      · exact funext fun i => congrArg x (h i).symm
      · exact congrArg W (funext fun i => congrArg x (h i))
    push Not at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨U,hu,eq⟩ := project i hn hw
    have c := card_drop i
    obtain ⟨m,hm,ev⟩ := ih _ (by omega : Fintype.card (Others i) < N) hu
      (show d+1+Fintype.card (Others i) ≤ B by omega) ⟨a,hi.symm⟩ rfl
    refine ⟨m,hm,fun p hp hp' => ?_⟩
    rw [← ev p hp hp']
    exact eq (fun y => if y ⟨a,hi.symm⟩ ≤ p then 1 else 0)

def base (A B : ℝ) (p : ℤ) : ℝ := A*(p:ℝ)^2 + B*p

def part (L M : ℝ) (r p : ℤ) : ℝ := if r ≤ p then L else p*M

def shape (A B : ℝ) (L M : I → ℝ) (x : I → ℤ) (p : ℤ) :=
  base A B p + ∑ i, part (L i) (M i) (x i) p

theorem deg_base (A B : ℝ) : Deg 2 (base A B) := by
  unfold base
  simp only [sq]
  exact ((aff_id.deg.mul aff_id.deg).smul A).add (aff_id.deg.smul B).up

theorem deg_time {m : ℤ → ℝ} {d : ℕ} (hm : Deg d m) :
    Deg (d+1) (fun p : ℤ => (p:ℝ)*m p) := by
  rw [Nat.add_comm]
  exact aff_id.deg.mul hm

theorem sum_plain (hn : 0 ≤ n) {B d : ℕ} {W : (I → ℤ) → ℝ} (hw : Deg d W)
    (hB : d + Fintype.card I ≤ B) (a b : ℝ) (L M : I → ℝ) :
    ∃ P : ℤ → ℝ, Deg (B+2) P ∧ P 0 = 0 ∧ ∀ p, 0 ≤ p → p ≤ n →
      (∑ x ∈ sites n I, W x * shape a b L M x p) = P p := by
  let D := ∑ x ∈ sites n I, W x
  have one (i : I) : ∃ Q : ℤ → ℝ, Deg (B+2) Q ∧ ∀ p, 0 ≤ p → p ≤ n →
      (∑ x ∈ sites n I, W x * part (L i) (M i) (x i) p) = Q p := by
    obtain ⟨m,hm,ev⟩ := marginal hn hw hB i
    refine ⟨_,((hm.smul (L i)).up.add ((deg_time ((deg_const D B).sub hm)).smul (M i))).up,
      fun p hp hp' => ?_⟩
    rw [← ev p hp hp']
    unfold D
    rw [← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold part
    split <;> ring
  choose Q hq eq using one
  have hp := ((deg_base a b).smul D).mono (show 2 ≤ B+2 by omega) |>.add
    (deg_sum (s := univ) (u := Q) (fun i _ => hq i))
  refine ⟨_,hp,?_,?_⟩
  · rw [show base a b 0 = 0 by simp [base],mul_zero,zero_add]
    apply sum_eq_zero
    intro i _
    rw [← eq i 0 le_rfl hn]
    apply sum_eq_zero
    intro x hx
    have he := ((mem_sites.mp hx).2 i).1
    simp [part,show ¬x i ≤ 0 by omega]
  intro p hp₁ hp₂
  unfold shape
  simp only [mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s := sites n I),← sum_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => eq i p hp₁ hp₂)

structure Word (h : ℕ) where
  j : ℕ
  small : j ≤ h
  A : ℝ
  B : ℝ
  L : Fin j → ℝ
  M : Fin j → ℝ
  mark : ∀ i, L i ≠ 0 ∨ M i ≠ 0
  W : (Fin j → ℤ) → ℝ
  deg : Deg (h-j) W

abbrev Word.vals {h : ℕ} (w : Word h) := shape w.A w.B w.L w.M

def Word.sum {h : ℕ} (w : Word h) (n : ℤ) (F : (ℤ → ℝ) → ℝ) :=
  ∑ x ∈ sites n (Fin w.j), w.W x * F (w.vals x)

theorem remove_empty (A B : ℝ) (L M : I → ℝ) (x : I → ℤ)
    (a : I) (hl : L a = 0) (hm : M a = 0) :
    shape A B L M x =
      shape A B (fun i : Others a => L i) (fun i => M i) (omitAt a x) := by
  ext p
  unfold shape
  apply congrArg (base A B p + ·)
  dsimp only [omitAt]
  rw [← sum_subtype (univ.filter (fun i : I => i ≠ a)) (p := fun i => i ≠ a)
    (by simp) (fun i => part (L i) (M i) (x i) p)]
  symm
  apply sum_subset (filter_subset ..)
  intro i hu hi
  have h : i = a := by simpa [hu] using hi
  simp [h,part,hl,hm]

theorem compress (hn : 0 ≤ n) {h d : ℕ} (A B : ℝ)
    (L M : I → ℝ) {W : (I → ℤ) → ℝ} (hw : Deg d W)
    (hh : d + Fintype.card I ≤ h) :
    ∃ w : Word h, ∀ F : (ℤ → ℝ) → ℝ,
      (∑ x ∈ sites n I, W x * F (shape A B L M x)) = w.sum n F := by
  classical
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I d with
  | ind j ih =>
    by_cases ht : ∀ i, L i ≠ 0 ∨ M i ≠ 0
    · let e := Fintype.orderIsoFinOfCardEq I he
      have wt := hw.affine (fun y : Fin j → ℤ => y ∘ e.symm)
        (fun u => ⟨u ∘ e.symm,fun _ => rfl⟩)
      let w : Word h := ⟨j,by omega,A,B,L ∘ e,M ∘ e,fun i => ht (e i),
        fun y => W (y ∘ e.symm),wt.mono (by omega)⟩
      refine ⟨w,fun F => ?_⟩
      unfold Word.sum
      refine sum_bij' (fun x _ => x ∘ e) (fun y _ => y ∘ e.symm)
        (fun x hx => ?_) (fun y hy => ?_) (fun x _ => ?_) (fun y _ => ?_) (fun x _ => ?_)
      · have hp := mem_sites.mp hx
        exact mem_sites.mpr ⟨hp.1.comp e.strictMono,fun i => hp.2 _⟩
      · have hp := mem_sites.mp hy
        exact mem_sites.mpr ⟨hp.1.comp e.symm.strictMono,fun i => hp.2 _⟩
      · ext i;simp
      · ext i;simp
      · have hs : shape A B L M x = w.vals (x ∘ e) := by
          ext p
          unfold Word.vals shape
          apply congrArg (base A B p + ·)
          exact (e.toEquiv.sum_comp (fun i => part (L i) (M i) (x i) p)).symm
        rw [hs]
        have hw' : w.W (x ∘ e) = W x := congrArg W (funext fun i => congrArg x (e.apply_symm_apply i))
        rw [hw']
    push Not at ht
    obtain ⟨a,hl,hm⟩ := ht
    obtain ⟨U,hu,eq⟩ := project a hn hw
    have c := card_drop a
    obtain ⟨w,ev⟩ := ih _ (by omega : Fintype.card (Others a) < j)
      (fun i : Others a => L i) (fun i => M i) hu (by omega) rfl
    refine ⟨w,fun F => ?_⟩
    rw [← ev F]
    simp_rw [remove_empty A B L M _ a hl hm]
    exact eq (fun y => F (shape A B (fun i : Others a => L i) (fun i => M i) y))

end OrbitGap

open Finset

noncomputable section

namespace OrbitGap

def curve (f : ℤ → ℝ) (p : ℤ) := f (p+1) - 2*f p + f (p-1)

def spike (L M : ℝ) (r p : ℤ) :=
  if r = p+1 then L - (r:ℝ)*M else if r = p then -(L - ((r:ℝ)-1)*M) else 0

def Touch (p r : ℤ) := r = p+1 ∨ r = p

theorem spike_away {r p : ℤ} (L M : ℝ) (ht : ¬ Touch p r) :
    spike L M r p = 0 := by
  unfold Touch at ht
  simp [spike,not_or.mp ht]

theorem curve_part (L M : ℝ) (r p : ℤ) : curve (part L M r) p = spike L M r p := by
  unfold curve part spike
  split_ifs <;> first | omega | (subst_vars;push_cast;ring)

variable {h : ℕ} {n : ℤ} {w z : Word h} {x : Fin w.j → ℤ} {y : Fin z.j → ℤ}

def pulses (w : Word h) (x : Fin w.j → ℤ) (p : ℤ) :=
  ∑ i, spike (w.L i) (w.M i) (x i) p

theorem curve_vals (w : Word h) (x : Fin w.j → ℤ) (p : ℤ) :
    curve (w.vals x) p = 2*w.A + pulses w x p := by
  simp only [Word.vals,shape,pulses,← curve_part,curve,base,sum_add_distrib,sum_sub_distrib,
    ← mul_sum]
  push_cast
  ring

theorem pulse_zero {p : ℤ} (ht : ∀ i, ¬ Touch p (x i)) : pulses w x p = 0 :=
  sum_eq_zero (fun i _ => spike_away _ _ (ht i))

theorem pulse_one {p : ℤ} (i : Fin w.j) (ht : ∀ j, Touch p (x j) → j = i) :
    pulses w x p = spike (w.L i) (w.M i) (x i) p := by
  unfold pulses
  rw [sum_eq_single i]
  · exact fun j _ ne => spike_away _ _ (fun e => ne (ht j e))
  · simp

def Same (n : ℤ) (a : ℝ) (f g : ℤ → ℝ) :=
  ∀ p, 0 ≤ p → p ≤ n → f p = a*g p

def traceSet {j : ℕ} (x : Fin j → ℤ) :=
  (univ.image x) ∪ (univ.image fun i => x i - 1)

theorem trace_card {j : ℕ} (x : Fin j → ℤ) : #(traceSet x) ≤ 2*j := by
  unfold traceSet
  apply (card_union_le ..).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp [two_mul]

theorem off_trace {j : ℕ} {p : ℤ} {x : Fin j → ℤ}
    (ht : p ∉ traceSet x) : ∀ i, ¬ Touch p (x i) := by
  intro i e
  apply ht
  rw [traceSet,mem_union]
  rcases e with h|h
  · exact .inr (mem_image.mpr ⟨i,mem_univ _,by omega⟩)
  · exact .inl (mem_image.mpr ⟨i,mem_univ _,h⟩)

theorem pulse_match {a : ℝ} (hn : 4*(h:ℤ)+2 ≤ n)
    (he : Same n a (w.vals x) (z.vals y)) :
    w.A = a*z.A ∧ ∀ p, 1 ≤ p → p < n → pulses w x p = a*pulses z y p := by
  have rel (p : ℤ) (h₁ : 1 ≤ p) (h₂ : p < n) :
      2*w.A + pulses w x p = a*(2*z.A + pulses z y p) := by
    rw [← curve_vals,← curve_vals]
    unfold curve
    rw [he (p+1) (by omega) (by omega),he p (by omega) (by omega),he (p-1) (by omega) (by omega)]
    ring
  have nc : ¬ Ico 1 n ⊆ traceSet x ∪ traceSet y := by
    intro eq
    have ht := (card_le_card eq).trans (card_union_le ..)
    rw [Int.card_Ico] at ht
    have := trace_card x
    have := trace_card y
    have := w.small
    have := z.small
    omega
  obtain ⟨p,hp,hp'⟩ := not_subset.mp nc
  rw [mem_union,not_or] at hp'
  rw [mem_Ico] at hp
  have eq := rel p hp.1 hp.2
  rw [pulse_zero (off_trace hp'.1),pulse_zero (off_trace hp'.2)] at eq
  have hA : w.A = a*z.A := by linarith
  exact ⟨hA,fun q hq hq' => by linarith [rel q hq hq']⟩

def Near (r s : ℤ) := r-1 ≤ s ∧ s ≤ r+1

def Room {j : ℕ} (n : ℤ) (x : Fin j → ℤ) :=
  (∀ i, 2 ≤ x i ∧ x i < n) ∧ ∀ i k, i < k → x i + 3 ≤ x k

theorem Room.place {j : ℕ} {u : Fin j → ℤ} (hr : Room n u) : Place n u :=
  ⟨fun i k hi => by have := hr.2 i k hi;omega, fun i => by have := hr.1 i;omega⟩

theorem Room.unique {j : ℕ} {u : Fin j → ℤ} (hr : Room n u) {p : ℤ}
    {i k : Fin j} (hi : Near (u i) p) (hk : Near (u k) p) : i = k := by
  unfold Near at hi hk
  rcases lt_trichotomy i k with h|h|h
  · have := hr.2 i k h;omega
  · exact h
  · have := hr.2 k i h;omega

theorem marker_eq (hr : Room n x) (i : Fin w.j) :
    pulses w x (x i - 1) = w.L i - (x i : ℝ)*w.M i ∧
    pulses w x (x i) = -(w.L i - ((x i : ℝ)-1)*w.M i) := by
  constructor
  · rw [pulse_one i]
    · simp [spike]
    intro j e
    apply hr.unique (p := x i) _ (i := j) (k := i) <;> unfold Near <;> unfold Touch at e <;> omega
  · rw [pulse_one i]
    · simp [spike]
    intro j e
    apply hr.unique (p := x i) _ (i := j) (k := i) <;> unfold Near <;> unfold Touch at e <;> omega

theorem marked {a : ℝ} (hn : 4*(h:ℤ)+2 ≤ n) (hr : Room n x)
    (hv : ∀ i, visible w.L w.M i x ≠ 0)
    (he : Same n a (w.vals x) (z.vals y)) (i : Fin w.j) :
    (∃ k, Touch (x i - 1) (y k)) ∧ ∃ k, Touch (x i) (y k) := by
  have rel := (pulse_match hn he).2
  have ht := hr.1 i
  have hj := marker_eq (w := w) hr i
  have hi := hv i
  unfold visible at hi
  constructor
  · by_contra! e
    have := rel (x i-1) (by omega) (by omega)
    rw [hj.1,pulse_zero e,mul_zero] at this
    exact hi (by rw [this,zero_mul])
  · by_contra! e
    have := rel (x i) (by omega) (by omega)
    rw [hj.2,pulse_zero e,mul_zero,neg_eq_zero] at this
    exact hi (by rw [this,mul_zero])

theorem detect {a : ℝ} (hn : 4*(h:ℤ)+2 ≤ n) (hr : Room n x)
    (hv : ∀ i, visible w.L w.M i x ≠ 0)
    (hy : Place n y) (he : Same n a (w.vals x) (z.vals y)) :
    ∃ e : Fin w.j → Fin z.j, StrictMono e ∧ ∀ i, Near (x i) (y (e i)) := by
  choose e ht using fun i => (marked hn hr hv he i).1
  have H (i) : Near (x i) (y (e i)) := by
    have := ht i
    unfold Touch at this
    unfold Near
    omega
  refine ⟨e,fun i k hik => ?_,H⟩
  have h₁ := H i
  have h₂ := H k
  unfold Near at h₁ h₂
  have := hr.2 i k hik
  exact hy.1.lt_iff_lt.mp (by omega)

def Recode (w z : Word h) (a : ℝ) (e : Fin w.j ≃o Fin z.j) :=
  ∀ y : Fin z.j → ℤ, ∀ p, w.vals (y ∘ e) p = a*z.vals y p

theorem resolve {a : ℝ} (hn : 4*(h:ℤ)+2 ≤ n) (hr : Room n x)
    (hv : ∀ i, visible w.L w.M i x ≠ 0)
    (he : Same n a (w.vals x) (z.vals y)) (e : Fin w.j ≃o Fin z.j)
    (ht : ∀ i, Near (x i) (y (e i))) :
    x = y ∘ e ∧ Recode w z a e := by
  have hx (i) : x i = y (e i) := by
    obtain ⟨⟨u,hu⟩,⟨v,hv'⟩⟩ := marked hn hr hv he i
    obtain ⟨s,rfl⟩ := e.surjective u
    obtain ⟨t,rfl⟩ := e.surjective v
    unfold Touch at hu hv'
    have h₁ : s = i := hr.unique (ht s) (by unfold Near;omega)
    have h₂ : t = i := hr.unique (ht t) (by unfold Near;omega)
    subst s t
    omega
  have hy : Room n y := by
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [← hx]
      exact hr.1 j
    intro i k hik
    obtain ⟨b,rfl⟩ := e.surjective i
    obtain ⟨c,rfl⟩ := e.surjective k
    rw [← hx,← hx]
    exact hr.2 b c (e.lt_iff_lt.mp hik)
  have rel := pulse_match hn he
  have mark (i) : w.L i = a*z.L (e i) ∧ w.M i = a*z.M (e i) := by
    have hi := hr.1 i
    have s := rel.2 (x i-1) (by omega) (by omega)
    have t := rel.2 (x i) (by omega) (by omega)
    have P := marker_eq (w := w) hr i
    have Q := marker_eq (w := z) hy (e i)
    rw [P.1,hx,Q.1] at s
    rw [P.2,hx,Q.2] at t
    have M : w.M i = a*z.M (e i) := by linarith
    rw [M] at s
    exact ⟨by linarith,M⟩
  have markers (u : Fin z.j → ℤ) (p : ℤ) :
      (∑ i, part (w.L i) (w.M i) ((u ∘ e) i) p) =
      a * ∑ i, part (z.L i) (z.M i) (u i) p := by
    rw [mul_sum]
    refine Fintype.sum_equiv e.toEquiv _ _ (fun i => ?_)
    change part _ _ (u (e i)) _ = a * part (z.L (e i)) (z.M (e i)) (u (e i)) p
    rw [(mark i).1,(mark i).2]
    unfold part
    split <;> ring
  have he' : x = y ∘ e := funext hx
  have hB : w.B = a*z.B := by
    have H := he 1 (by omega) (by omega)
    rw [he'] at H
    unfold Word.vals shape at H
    rw [markers y,rel.1] at H
    simp only [base,Int.cast_one,mul_one,one_pow] at H
    linarith
  refine ⟨he',fun u p => ?_⟩
  unfold Word.vals shape
  rw [markers,rel.1,hB]
  unfold base
  ring

theorem rigid {a : ℝ} (hn : 4*(h:ℤ)+2 ≤ n) (hr : Room n x)
    (hv : ∀ i, visible w.L w.M i x ≠ 0)
    (hy : Place n y) (he : Same n a (w.vals x) (z.vals y)) (hs : z.j ≤ w.j) :
    ∃ e : Fin w.j ≃o Fin z.j, x = y ∘ e ∧ Recode w z a e := by
  obtain ⟨e,hm,ht⟩ := detect hn hr hv hy he
  have hc := Fintype.card_le_of_injective e hm.injective
  have hb : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨hm.injective,hc.antisymm (by simpa)⟩
  let E := hm.orderIsoOfSurjective e hb.2
  exact ⟨E,resolve hn hr hv he E ht⟩

theorem same_place {a : ℝ} (hn : 4*(h:ℤ)+2 ≤ n) (hr : Room n x)
    (hv : ∀ i, visible w.L w.M i x ≠ 0)
    {v : Fin w.j → ℤ} (hy : Place n v) (he : Same n a (w.vals x) (w.vals v)) :
    x = v := by
  obtain ⟨e,he,_⟩ := rigid hn hr hv hy he le_rfl
  rw [Subsingleton.elim e (OrderIso.refl _)] at he
  exact he

def countAt {j : ℕ} (x : Fin j → ℤ) (p : ℤ) :=
  Finset.card (univ.filter fun i => x i ≤ p)

theorem count_bound {j : ℕ} (x : Fin j → ℤ) (p : ℤ) : countAt x p ≤ j := by
  simpa only [countAt,card_fin] using card_filter_le (univ : Finset (Fin j)) (fun i => x i ≤ p)

theorem count_mono {j : ℕ} (x : Fin j → ℤ) {p q : ℤ} (hpq : p ≤ q) :
    countAt x p ≤ countAt x q :=
  card_le_card (fun _ hi => mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hi).2 hpq⟩)

theorem count_ok {j : ℕ} {u : Fin j → ℤ} (hu : StrictMono u) (p : ℤ) (i : Fin j) :
    u i ≤ p ↔ i.val < countAt u p := by
  constructor
  · intro hi
    have : Iic i ⊆ univ.filter (fun k => u k ≤ p) :=
      fun k hk => mem_filter.mpr ⟨mem_univ _, (hu.monotone (mem_Iic.mp hk)).trans hi⟩
    exact (Fin.card_Iic i).symm.le.trans (card_le_card this)
  · intro hi
    by_contra! e
    have : univ.filter (fun k => u k ≤ p) ⊆ Iio i :=
      fun k hk => mem_Iio.mpr (hu.lt_iff_lt.mp (lt_of_le_of_lt (mem_filter.mp hk).2 e))
    exact hi.not_ge ((card_le_card this).trans (Fin.card_Iio i).le)

theorem count_le_shift {j l : ℕ} {u : Fin j → ℤ} {v : Fin l → ℤ} {p : ℤ}
    {e : Fin j → Fin l} (he : Function.Injective e)
    (heq : ∀ i, u i ≤ p ↔ v (e i) ≤ p) :
    countAt u p ≤ countAt v p ∧ countAt v p + j ≤ countAt u p + l := by
  constructor
  · apply card_le_card_of_injOn e _ he.injOn
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(heq i).mp (mem_filter.mp hi).2⟩
  have hs : #(univ.filter fun i => ¬u i ≤ p) ≤ #(univ.filter fun i => ¬v i ≤ p) := by
    apply card_le_card_of_injOn e _ he.injOn
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,mt (heq i).mpr (mem_filter.mp hi).2⟩
  have h₁ := card_filter_add_card_filter_not (s := univ) (fun i => u i ≤ p)
  have h₂ := card_filter_add_card_filter_not (s := univ) (fun i => v i ≤ p)
  rw [card_fin] at h₁ h₂
  unfold countAt
  omega

def cut (w : Word h) (i : ℕ) (p : ℤ) :=
  base w.A w.B p + ∑ a, if a.val < i then w.L a else p * w.M a

theorem cut_eq {i : ℕ} {p : ℤ} (hi : ∀ a, x a ≤ p ↔ a.val < i) :
    w.vals x p = cut w i p := by
  unfold Word.vals shape cut
  simp only [part,hi]

theorem cut_count {p : ℤ} (hx : StrictMono x) :
    w.vals x p = cut w (countAt x p) p :=
  cut_eq (count_ok hx p)

theorem cut_deg (w : Word h) (i : ℕ) : Deg 2 (cut w i) := by
  unfold cut
  apply (deg_base w.A w.B).add
  apply deg_sum (u := fun (a : Fin w.j) (p : ℤ) => if a.val < i then w.L a else p * w.M a)
  intro a _
  by_cases hi : a.val < i
  · simp only [hi,ite_true]
    exact deg_const _ _
  simp only [hi,ite_false]
  exact (aff_id.deg.mul (deg_const (w.M a) 0)).up

def margin (h j : ℕ) (a : ℤ) : ℤ :=
  3*a + 3*((h:ℤ)-j) + 2*h + 3

def MarginCond (w : Word h) (n p q : ℤ) (i k : ℕ) :=
  i ≤ k ∧ k ≤ w.j ∧
  margin h w.j i ≤ p ∧ margin h w.j ((k:ℤ)-i) ≤ q-p ∧ margin h w.j ((w.j:ℤ)-k) ≤ n-q

def Mixed (w : Word h) (n : ℤ) :=
  ∃ (p q : ℤ) (i k : ℕ), MarginCond w n p q i k ∧ cut w i p * cut w k q < 0

def BufferedAt {j : ℕ} (x : Fin j → ℤ) (p : ℤ) :=
  ∀ u, x u+1 ≤ p ∨ p+2 ≤ x u

def track (p q : ℤ) (i k : ℕ) {j : ℕ} (a : Fin j) : ℤ :=
  3*((a.val:ℤ)+1) + (if a.val < i then 0 else p-3*i)
    + (if a.val < k then 0 else q-p-3*((k:ℤ)-i))

theorem buffered {p q : ℤ} {i k : ℕ} (hd : MarginCond w n p q i k)
    {t : Fin w.j → ℤ} (ht : Grid (h-w.j + Fintype.card (Fin w.j)*2) t) :
    let u := track p q i k + t
    Room n u ∧ BufferedAt u p ∧ BufferedAt u q ∧
      (∀ a, u a ≤ p ↔ a.val < i) ∧ ∀ a, u a ≤ q ↔ a.val < k := by
  dsimp only
  unfold MarginCond margin at hd
  have hs := w.small
  have ht' (a) : 0 ≤ t a ∧ t a ≤ 2*h := by
    have := ht.2 a
    rw [Fintype.card_fin] at this
    omega
  have H (a : Fin w.j) :
      let r := (track p q i k (j := w.j) + t) a
      (2 ≤ r ∧ r < n) ∧ (r+1 ≤ p ∨ p+2 ≤ r) ∧ (r+1 ≤ q ∨ q+2 ≤ r) ∧
        (r ≤ p ↔ a.val < i) ∧ (r ≤ q ↔ a.val < k) := by
    simp only [Pi.add_apply,track]
    have := ht' a
    split_ifs <;> omega
  refine ⟨⟨fun a => (H a).1,?_⟩,fun a => (H a).2.1,fun a => (H a).2.2.1,
    fun a => (H a).2.2.2.1,fun a => (H a).2.2.2.2⟩
  intro a b hab
  have := ht.1 hab.le
  simp only [Pi.add_apply,track]
  split_ifs <;> omega

theorem cut_chosen {i : ℕ} {p : ℤ} (hi : i ≤ w.j)
    (hc : ∀ a, x a ≤ p ↔ a.val < i) : countAt x p = i := by
  rcases lt_or_eq_of_le hi with hi'|rfl
  · have H : univ.filter (fun a => x a ≤ p) = Iio (⟨i,hi'⟩ : Fin w.j) := by
      ext a
      simp only [mem_filter,mem_univ,true_and,hc,mem_Iio,Fin.lt_def]
    exact (congrArg card H).trans (Fin.card_Iio _)
  have H : univ.filter (fun a => x a ≤ p) = univ := by
    ext a
    simp [hc]
  exact (congrArg card H).trans (card_fin _)

theorem mixed_witness (hw : Mixed w n) (hw' : ∃ x, w.W x ≠ 0) :
    ∃ (p q : ℤ) (x : Fin w.j → ℤ),
      MarginCond w n p q (countAt x p) (countAt x q) ∧
      Room n x ∧ BufferedAt x p ∧ BufferedAt x q ∧
      (∀ a, visible w.L w.M a x ≠ 0) ∧ w.W x ≠ 0 ∧ w.vals x p * w.vals x q < 0 := by
  obtain ⟨p,q,i,k,hd,hg⟩ := hw
  obtain ⟨t,ht,hn,hv⟩ := grid_pick w.deg hw' w.L w.M w.mark (track p q i k)
  obtain ⟨hr,hp,hq,hl,hu⟩ := buffered hd ht
  refine ⟨p,q,_,?_,hr,hp,hq,hv,hn,?_⟩
  · rw [cut_chosen (hd.1.trans hd.2.1) hl,cut_chosen hd.2.1 hu]
    exact hd
  rw [cut_eq hl,cut_eq hu]
  exact hg

theorem cuts_inside {p q : ℤ} {i k : ℕ} (hd : MarginCond w n p q i k) :
    0 ≤ p ∧ p < q ∧ q ≤ n := by
  unfold MarginCond margin at hd
  have := w.small
  omega

theorem mixed_transfer {p q : ℤ} (hd : MarginCond w n p q (countAt x p) (countAt x q))
    (hp : BufferedAt x p) (hq : BufferedAt x q)
    (hg : w.vals x p * w.vals x q < 0) (hy : Place n y)
    {a : ℝ} (he : Same n a (w.vals x) (z.vals y))
    {e : Fin w.j → Fin z.j} (hi : StrictMono e) (ht : ∀ i, Near (x i) (y (e i))) :
    Mixed z n := by
  obtain ⟨h₁,h₂,h₃⟩ := cuts_inside hd
  refine ⟨p,q,countAt y p,countAt y q,?_,?_⟩
  · have lim (t : ℤ) (h : BufferedAt x t) := count_le_shift (u := x) (v := y)
      (p := t) hi.injective (fun i => by
        have := h i
        have H := ht i
        unfold Near at H
        omega)
    have := lim p hp
    have := lim q hq
    refine ⟨count_mono _ h₂.le,count_bound ..,?_⟩
    unfold MarginCond margin at *
    omega
  rw [← cut_count hy.1,← cut_count hy.1]
  rw [he p h₁ (by omega),he q (by omega) h₃] at hg
  by_contra! hh
  have hs := mul_nonneg (sq_nonneg a) hh
  nlinarith only [hg,hs]

def start (h : ℕ) : ℤ := 5*h + 5

def Core (n : ℤ) (h : ℕ) (q : ℤ) := 2*start h + 2 ≤ q ∧ q ≤ n-start h

theorem central_sign (hw : ¬ Mixed w n) :
    ∃ b : ℝ, ∀ q, Core n h q → ∀ k, k ≤ w.j → |cut w k q| = b*cut w k q := by
  classical
  let active (i : ℕ) := i ≤ w.j ∧ ∃ p : ℤ,
    start h ≤ p ∧ p ≤ start h + 2 ∧ cut w i p ≠ 0
  have zero (k : ℕ) (hk : k ≤ w.j) (hi : ¬ active k) (q : ℤ) : cut w k q = 0 := by
    apply int_zero (cut_deg w k) (start h) _ q
    exact fun p h₁ h₂ => by_contra fun e => hi ⟨hk,p,h₁,by simpa using h₂,e⟩
  by_cases hne : ∃ i, active i
  · obtain ⟨hi,p,hp,hp',hp''⟩ := Nat.find_spec hne
    let i := Nat.find hne
    refine ⟨if 0 < cut w i p then 1 else -1,fun q hq k hk => ?_⟩
    by_cases hki : k < i
    · rw [zero k hk (Nat.find_min hne hki),abs_zero,mul_zero]
    have he : 0 ≤ cut w i p * cut w k q := by
      by_contra! e
      apply hw
      refine ⟨p,q,i,k,⟨by omega,hk,?_⟩,e⟩
      unfold Core start at hq
      unfold start at hp hp'
      unfold margin
      have := w.small
      omega
    change cut w i p ≠ 0 at hp''
    split
    · next ht => rw [one_mul,abs_of_nonneg (nonneg_of_mul_nonneg_right he ht)]
    · next ht =>
        rw [neg_one_mul,abs_of_nonpos]
        exact nonpos_of_mul_nonneg_right he (lt_of_le_of_ne (not_lt.mp ht) hp'')
  exact ⟨0,fun q _ k hk => by rw [zero k hk (fun hi => hne ⟨_,hi⟩),abs_zero,mul_zero]⟩

end OrbitGap

open Finset Filter Topology

noncomputable section

namespace OrbitGap

abbrev Ray := ℤ → ℝ

def Plus (x : Ray) := ∀ i, 0 ≤ x i

def dot (n : ℤ) (f x : Ray) := ∑ i ∈ Icc 0 n, f i * x i

def unitRay (p : ℤ) (i : ℤ) : ℝ := if i = p then 1 else 0

def comb (x : Ray) (t : ℝ) (y : Ray) : Ray := fun i => x i + t*y i

variable {n p q : ℤ} {f g x y : Ray} {t : ℝ}

theorem unit_plus (p : ℤ) : Plus (unitRay p) := fun i => by unfold unitRay;split <;> norm_num

theorem Plus.comb (hx : Plus x) (ht : 0 ≤ t) (hy : Plus y) : Plus (comb x t y) :=
  fun i => add_nonneg (hx i) (mul_nonneg ht (hy i))

theorem Plus.add (hx : Plus x) (hy : Plus y) : Plus (x+y) :=
  fun i => add_nonneg (hx i) (hy i)

theorem dot_comb (n : ℤ) (f x : Ray) (t : ℝ) (y : Ray) :
    dot n f (comb x t y) = dot n f x + t*dot n f y := by
  unfold dot comb
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem dot_add (n : ℤ) (f x y : Ray) : dot n f (x+y) = dot n f x + dot n f y := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem dot_unit (f : Ray) (hp : p ∈ Icc 0 n) : dot n f (unitRay p) = f p := by
  simp [dot,unitRay,mul_ite,hp]

theorem dot_same {a : ℝ} (he : Same n a f g) (x : Ray) : dot n f x = a * dot n g x := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by
    rw [he i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2,mul_assoc]

def Parallel (n : ℤ) (f g : Ray) := ∃ a, Same n a g f

theorem separate (hp : p ∈ Icc 0 n) (hq : q ∈ Icc 0 n) (hm : f p * f q < 0)
    (hn : ¬Parallel n f g) :
    ∃ u : Ray, Plus u ∧ dot n f u = 0 ∧ dot n g u ≠ 0 := by
  by_contra! h
  have fp : f p ≠ 0 := left_ne_zero_of_mul hm.ne
  have fq : f q ≠ 0 := right_ne_zero_of_mul hm.ne
  have cancel (i j : ℤ) (hi : i ∈ Icc 0 n) (hj : j ∈ Icc 0 n)
      (hj' : f j ≠ 0) (hs : f i*f j ≤ 0) : g i * f j = f i * g j := by
    have hn' : 0 ≤ - f i / f j := by
      rw [← neg_div',neg_nonneg]
      exact div_nonpos_iff.mpr (by
        rcases mul_nonpos_iff.mp hs with e|e
        · exact .inl e
        · exact .inr e)
    have he := h _ ((unit_plus i).comb hn' (unit_plus j)) (by
      rw [dot_comb,dot_unit f hi,dot_unit f hj,div_mul_cancel₀ _ hj',add_neg_cancel])
    rw [dot_comb,dot_unit g hi,dot_unit g hj] at he
    field_simp at he
    linarith
  have hpq := cancel _ _ hp hq fq hm.le
  apply hn
  refine ⟨g p/f p, fun i hi hi' => ?_⟩
  have ht := mem_Icc.mpr ⟨hi,hi'⟩
  rw [div_mul_eq_mul_div,eq_div_iff fp]
  rcases le_or_gt (f i*f p) 0 with h|h
  · rw [cancel _ _ ht hp fp h,mul_comm]
  have hh : f i * f q ≤ 0 := by
    rcases mul_neg_iff.mp hm with e|e <;> rcases mul_pos_iff.mp h with r|r <;>
      first | linarith | exact mul_nonpos_of_nonneg_of_nonpos r.1.le e.2.le | exact mul_nonpos_of_nonpos_of_nonneg r.1.le e.2.le
  have eq := cancel _ _ ht hq fq hh
  apply mul_right_cancel₀ fq
  linear_combination (f p)*eq - (f i)*hpq

theorem small_pos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin

theorem keep_nonzero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), a + t*b ≠ 0 := by
  have ht : ContinuousAt (fun t : ℝ => a + t*b) 0 := by fun_prop
  exact (ht.eventually_ne (show a + 0*b ≠ 0 by simpa)).filter_mono nhdsWithin_le_nhds

theorem avoid_set (hp : p ∈ Icc 0 n) (hq : q ∈ Icc 0 n) (hm : f p * f q < 0)
    (S : Finset Ray) :
    ∃ u : Ray, Plus u ∧ dot n f u = 0 ∧
      ∀ g ∈ S, ¬Parallel n f g → dot n g u ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ => le_rfl,by simp [dot],by simp⟩
  | @insert g s _ ih =>
    obtain ⟨u,hu,hf,hs⟩ := ih
    by_cases h : Parallel n f g ∨ dot n g u ≠ 0
    · refine ⟨u,hu,hf,?_⟩
      intro z hz h'
      rcases mem_insert.mp hz with rfl|hz
      · exact h.resolve_left h'
      exact hs z hz h'
    rw [not_or,not_not] at h
    obtain ⟨v,hv,hv',he⟩ := separate hp hq hm h.1
    have H : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ z ∈ s,
        ¬Parallel n f z → dot n z (comb u t v) ≠ 0 := by
      rw [eventually_all_finset]
      intro z hz
      by_cases H : Parallel n f z
      · exact Eventually.of_forall fun _ h => False.elim (h H)
      filter_upwards [keep_nonzero (hs z hz H) (dot n z v)] with t ht _
      rwa [dot_comb]
    obtain ⟨t,ht,ht'⟩ := (small_pos.and H).exists
    refine ⟨comb u t v,hu.comb ht.le hv,by rw [dot_comb,hf,hv',mul_zero,add_zero],?_⟩
    intro z hz h'
    rcases mem_insert.mp hz with rfl|hz
    · rw [dot_comb,h.2,zero_add]
      exact mul_ne_zero ht.ne' he
    exact ht' z hz h'

def bend (n : ℤ) (x y f : Ray) :=
  |dot n f x| + |dot n f y| - |dot n f (x+y)|

theorem stable {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |a + t*b| + |a + t*c| - |(a + t*b) + (a + t*c)| = 0 := by
  have ht : ContinuousAt (fun t : ℝ => (a+t*b)*(a+t*c)) 0 := by fun_prop
  have hp : 0 < (a+0*b)*(a+0*c) := by simpa using mul_self_pos.mpr ha
  filter_upwards [(ht.eventually (eventually_gt_nhds hp)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with t e
  rcases mul_pos_iff.mp e with ⟨x,y⟩|⟨x,y⟩
  · rw [abs_of_pos x,abs_of_pos y,abs_of_pos (add_pos x y),sub_self]
  rw [abs_of_neg x,abs_of_neg y,abs_of_neg (add_neg x y)]
  ring

theorem isolated (hp : p ∈ Icc 0 n) (hq : q ∈ Icc 0 n) (hm : f p * f q < 0)
    (S : Finset Ray) :
    ∃ x y : Ray, Plus x ∧ Plus y ∧ bend n x y f ≠ 0 ∧
      ∀ g ∈ S, bend n x y g ≠ 0 → ∃ a : ℝ, a ≠ 0 ∧ Same n a f g := by
  obtain ⟨u,hu,hf,hne⟩ := avoid_set hp hq hm S
  have H : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ g ∈ S,
      ¬Parallel n f g → bend n (comb u t (unitRay p)) (comb u t (unitRay q)) g = 0 := by
    rw [eventually_all_finset]
    intro g hg
    by_cases he : Parallel n f g
    · exact Eventually.of_forall fun _ F => False.elim (F he)
    filter_upwards [stable (hne g hg he) (g p) (g q)] with t ht _
    rwa [bend,dot_add,dot_comb,dot_comb,dot_unit g hp,dot_unit g hq]
  obtain ⟨t,ht,ht'⟩ := (small_pos.and H).exists
  refine ⟨_,_,hu.comb ht.le (unit_plus p),hu.comb ht.le (unit_plus q),?_,?_⟩
  · rw [bend,dot_add,dot_comb,dot_comb,dot_unit f hp,dot_unit f hq,hf,zero_add,zero_add]
    have h : t*f p * (t*f q) < 0 := by
      rw [show t*f p*(t*f q) = t^2*(f p*f q) by ring]
      exact mul_neg_of_pos_of_neg (by positivity) hm
    rcases mul_neg_iff.mp h with ⟨x,y⟩|⟨x,y⟩
    · rw [abs_of_pos x,abs_of_neg y]
      cases le_total 0 (t*f p+t*f q) with
      | inl e => rw [abs_of_nonneg e];linarith
      | inr e => rw [abs_of_nonpos e];linarith
    rw [abs_of_neg x,abs_of_pos y]
    cases le_total 0 (t*f p+t*f q) with
    | inl e => rw [abs_of_nonneg e];linarith
    | inr e => rw [abs_of_nonpos e];linarith
  intro g hg he
  obtain ⟨a,ha⟩ : Parallel n f g := by_contra fun h => he (ht' g hg h)
  have ha' : a ≠ 0 := by
    rintro rfl
    apply he
    simp only [bend,dot_same ha,zero_mul,abs_zero,add_zero,sub_zero]
  refine ⟨a⁻¹,inv_ne_zero ha',fun i hi hi' => ?_⟩
  rw [ha i hi hi',inv_mul_cancel_left₀ ha']

def probe (n : ℤ) (x f : Ray) := |dot n f x|

def agg {h : ℕ} (L : List (Word h)) (n : ℤ) (F : Ray → ℝ) :=
  (L.map fun w => w.sum n F).sum

variable {h : ℕ} {w z : Word h} {L : List (Word h)}

theorem agg_cons (w : Word h) (L : List (Word h)) (n : ℤ) (F : Ray → ℝ) :
    agg (w::L) n F = w.sum n F + agg L n F := by simp [agg]

theorem agg_add (L R : List (Word h)) (n : ℤ) (F : Ray → ℝ) :
    agg (L++R) n F = agg L n F + agg R n F := by simp [agg]

theorem agg_bend (L : List (Word h)) (n : ℤ) (x y : Ray) :
    agg L n (bend n x y) =
      agg L n (probe n x) + agg L n (probe n y) - agg L n (probe n (x+y)) := by
  induction L with
  | nil => simp [agg]
  | cons w L ih =>
    simp only [agg_cons,ih,Word.sum,bend,probe,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    ring

theorem agg_witness {F : Ray → ℝ} (he : agg L n F ≠ 0) :
    ∃ w ∈ L, ∃ x ∈ sites n (Fin w.j), F (w.vals x) ≠ 0 := by
  by_contra! h
  apply he
  unfold agg
  refine List.sum_eq_zero ?_
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  exact sum_eq_zero (fun x hx => mul_eq_zero_of_right _ (h w hw x hx))

def support (L : List (Word h)) (n : ℤ) : Finset Ray := by
  classical
  exact L.toFinset.biUnion fun w => (sites n (Fin w.j)).image w.vals

theorem mem_support {u : Fin w.j → ℤ} (hw : w ∈ L) (hu : u ∈ sites n (Fin w.j)) :
    w.vals u ∈ support L n := by
  classical
  exact mem_biUnion.mpr ⟨w,List.mem_toFinset.mpr hw,mem_image.mpr ⟨u,hu,rfl⟩⟩

def Flat (L : List (Word h)) (n : ℤ) := ∀ x y, Plus x → Plus y → agg L n (bend n x y) = 0

theorem competitor (hn : 4*(h:ℤ)+2 ≤ n) (hw : Mixed w n) (hw' : ∃ x, w.W x ≠ 0)
    (hF : Flat (w::L) n) :
    ∃ z ∈ L, Mixed z n ∧ w.j ≤ z.j ∧
      (z.j ≤ w.j → ∃ a e, Recode w z a e) := by
  obtain ⟨p,q,u,hd,hr,hp,hq,hv,hv',hg⟩ := mixed_witness hw hw'
  obtain ⟨hp',hpq,hq'⟩ := cuts_inside hd
  obtain ⟨x,y,hx,hy,hb,sep⟩ := isolated
    (mem_Icc.mpr ⟨hp',hpq.le.trans hq'⟩) (mem_Icc.mpr ⟨hp'.trans hpq.le,hq'⟩)
    hg (support (w::L) n)
  have hu : u ∈ sites n (Fin w.j) := mem_sites.mpr hr.place
  have hx' : w.sum n (bend n x y) = w.W u * bend n x y (w.vals u) := by
    unfold Word.sum
    refine sum_eq_single_of_mem _ hu (fun v hv' hne => ?_)
    apply mul_eq_zero_of_right
    by_contra he
    obtain ⟨a,_,ha⟩ := sep _ (mem_support List.mem_cons_self hv') he
    exact hne (same_place hn hr hv (mem_sites.mp hv') ha).symm
  have gone := hF x y hx hy
  rw [agg_cons,hx'] at gone
  have ne : agg L n (bend n x y) ≠ 0 := fun e =>
    mul_ne_zero hv' hb (by rw [e,add_zero] at gone;exact gone)
  obtain ⟨z,hz,v,hv'',he⟩ := agg_witness ne
  obtain ⟨a,_,ha⟩ := sep _ (mem_support (List.mem_cons_of_mem _ hz) hv'') he
  have H := mem_sites.mp hv''
  obtain ⟨e,hi,ht⟩ := detect hn hr hv H ha
  refine ⟨z,hz,mixed_transfer hd hp hq hg H ha hi ht,?_,fun hs => ?_⟩
  · simpa using Fintype.card_le_of_injective e hi.injective
  obtain ⟨E,_,hc⟩ := rigid hn hr hv H ha hs
  exact ⟨a,E,hc⟩

def EqRep (L R : List (Word h)) (n : ℤ) :=
  ∀ t, agg L n (probe n t) = agg R n (probe n t)

theorem EqRep.flat {R : List (Word h)} (he : EqRep L R n) (hf : Flat L n) : Flat R n := by
  intro x y hx hy
  rw [agg_bend,← he,← he,← he,← agg_bend]
  exact hf x y hx hy

theorem extract_word (hw : w ∈ L) (n : ℤ) :
    ∃ R : List (Word h), R ⊆ L ∧ L.length = R.length + 1 ∧ EqRep L (w::R) n := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hw
  refine ⟨A++B,fun z hz => ?_,by simp [Nat.add_assoc],fun t => ?_⟩
  · simp only [List.mem_append,List.mem_cons] at *
    tauto
  simp only [agg_add,agg_cons]
  ring

theorem merge_word {a : ℝ} {e : Fin w.j ≃o Fin z.j} (H : Recode w z a e) (n : ℤ) :
    ∃ b : Word h, ∀ t, b.sum n (probe n t) = w.sum n (probe n t) + z.sum n (probe n t) := by
  have hsize : w.j = z.j := by simpa using Fintype.card_congr e.toEquiv
  have hw := w.deg.affine (fun v : Fin z.j → ℤ => v ∘ e)
    (fun v => ⟨v ∘ e,fun _ => rfl⟩)
  have hw' : Deg (h-z.j) (fun v : Fin z.j → ℤ => w.W (v ∘ e)) :=
    hw.mono (by omega)
  refine ⟨{z with W := _, deg := (hw'.smul |a|).add z.deg},fun t => ?_⟩
  change (∑ v ∈ sites n (Fin z.j),
    (|a| * w.W (v ∘ e) + z.W v)*probe n t (z.vals v)) = _
  simp only [add_mul,sum_add_distrib]
  apply congrArg (· + z.sum n (probe n t))
  unfold Word.sum
  refine sum_bij' (fun y _ => y ∘ e) (fun x _ => x ∘ e.symm)
    (fun y hy => ?_) (fun x hx => ?_) (fun y _ => ?_) (fun x _ => ?_) (fun y _ => ?_)
  · have h := mem_sites.mp hy
    exact mem_sites.mpr ⟨h.1.comp e.strictMono,fun _ => h.2 _⟩
  · have h := mem_sites.mp hx
    exact mem_sites.mpr ⟨h.1.comp e.symm.strictMono,fun _ => h.2 _⟩
  · ext;simp
  · ext;simp
  have he : Same n a (w.vals (y ∘ e)) (z.vals y) := fun p _ _ => H y p
  rw [probe,probe,dot_same he,abs_mul]
  ring

theorem shorten (hn : 4*(h:ℤ)+2 ≤ n) (hf : Flat L n) (hw : ∃ w ∈ L, Mixed w n) :
    ∃ R : List (Word h), R.length < L.length ∧ EqRep L R n := by
  classical
  let S := L.toFinset.filter (fun w => Mixed w n)
  have hs : S.Nonempty := by
    obtain ⟨w,hw,h⟩ := hw
    exact ⟨w,mem_filter.mpr ⟨List.mem_toFinset.mpr hw,h⟩⟩
  obtain ⟨w,hw',hmax⟩ := exists_max_image S Word.j hs
  obtain ⟨hw,hm⟩ := mem_filter.mp hw'
  obtain ⟨R,hsub,hlen,he⟩ := extract_word (List.mem_toFinset.mp hw) n
  by_cases hW : ∃ x, w.W x ≠ 0
  · obtain ⟨z,hz,hz',_,hu⟩ := competitor hn hm hW (he.flat hf)
    obtain ⟨a,e,ha⟩ := hu (hmax _ (mem_filter.mpr ⟨List.mem_toFinset.mpr (hsub hz),hz'⟩))
    obtain ⟨b,hb⟩ := merge_word ha n
    obtain ⟨P,_,hl,he'⟩ := extract_word hz n
    refine ⟨b::P,by rw [List.length_cons];omega,fun t => ?_⟩
    rw [he,agg_cons,he',agg_cons,agg_cons,hb,add_assoc]
  push Not at hW
  refine ⟨R,by omega,fun t => ?_⟩
  rw [he,agg_cons]
  simp [Word.sum,hW]

theorem core_inside {p : ℤ} (hp : Core n h p) : 0 ≤ p ∧ p ≤ n := by
  unfold Core start at hp
  omega

theorem single_poly (hn : 0 ≤ n) (hm : ¬ Mixed w n) :
    ∃ P : ℤ → ℝ, Deg (h+2) P ∧ P 0 = 0 ∧ ∀ q, Core n h q →
      w.sum n (probe n (unitRay q)) = P q := by
  have le : h-w.j + Fintype.card (Fin w.j) ≤ h := by
    rw [Fintype.card_fin]
    have := w.small
    omega
  obtain ⟨P,hD,h0,hP⟩ := sum_plain hn w.deg le w.A w.B w.L w.M
  obtain ⟨b,hb⟩ := central_sign hm
  refine ⟨_,hD.smul b,by rw [h0,mul_zero],fun q hq => ?_⟩
  obtain ⟨hq₀,hqn⟩ := core_inside hq
  rw [← hP q hq₀ hqn,Word.sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have eq : w.vals x q = _ := cut_count (mem_sites.mp hx).1
  change w.W x * |dot n (w.vals x) (unitRay q)| = b*(w.W x * w.vals x q)
  rw [dot_unit _ (mem_Icc.mpr ⟨hq₀,hqn⟩),eq,hb q hq _ (count_bound _ _)]
  ring

theorem central_poly (hn : 4*(h:ℤ)+2 ≤ n) (hf : Flat L n) :
    ∃ P : ℤ → ℝ, Deg (h+2) P ∧ P 0 = 0 ∧ ∀ q, Core n h q →
      agg L n (probe n (unitRay q)) = P q := by
  classical
  induction len : L.length using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    by_cases he : ∃ w ∈ L, Mixed w n
    · obtain ⟨R,hr,eq⟩ := shorten hn hf he
      obtain ⟨P,hd,hz,hp⟩ := ih _ (hr.trans_eq len) (eq.flat hf) rfl
      exact ⟨P,hd,hz,fun q hq => (eq _).trans (hp q hq)⟩
    clear hf ih len
    induction L with
    | nil => exact ⟨_,deg_const 0 _,rfl,fun _ _ => by simp [agg]⟩
    | cons w R ih =>
      push Not at he
      obtain ⟨P,hd,hz,hp⟩ := single_poly (by omega : 0 ≤ n) (he w List.mem_cons_self)
      have e (z) (hz : z ∈ R) := he z (List.mem_cons_of_mem _ hz)
      obtain ⟨Q,hq,h0,hQ⟩ := ih (fun ⟨z,hz',ht⟩ => e z hz' ht)
      refine ⟨_,hd.add hq,by rw [hz,h0,add_zero],fun q hq => ?_⟩
      rw [agg_cons,hp _ hq,hQ _ hq]

def Span (n : ℤ) (h : ℕ) (F : Ray → ℝ) :=
  ∃ L : List (Word h), ∀ x, Plus x → F x = agg L n (probe n x)

variable {F G : Ray → ℝ}

theorem Span.congr (hf : Span n h F) (e : ∀ x, Plus x → F x = G x) : Span n h G := by
  obtain ⟨L,ht⟩ := hf
  exact ⟨L,fun x hx => (e x hx).symm.trans (ht x hx)⟩

theorem Span.add (hf : Span n h F) (hg : Span n h G) : Span n h (fun x => F x + G x) := by
  obtain ⟨L,hl⟩ := hf
  obtain ⟨R,hr⟩ := hg
  exact ⟨L++R, fun x hx => by dsimp only;rw [hl x hx,hr x hx,agg_add]⟩

theorem span_zero (n : ℤ) (h : ℕ) : Span n h (fun _ => 0) :=
  ⟨[],fun _ _ => by simp [agg]⟩

theorem span_total {I : Type*} {s : Finset I} {f : I → Ray → ℝ}
    (hF : ∀ i ∈ s, Span n h (f i)) : Span n h (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using span_zero n h
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hF _ (mem_insert_self ..)).add (ih fun j hj => hF j (mem_insert_of_mem hj))

theorem span_shape {I : Type} [LinearOrder I] [Fintype I]
    (hn : 0 ≤ n) (hh : Fintype.card I ≤ h) (A B : ℝ) (L M : I → ℝ) (c : ℝ) :
    Span n h (fun t => ∑ x ∈ sites n I, c * |dot n (shape A B L M x) t|) := by
  obtain ⟨w,hw⟩ := compress hn A B L M (deg_const c 0) (by simpa using hh : 0+Fintype.card I ≤ h)
  refine ⟨[w],fun t _ => ?_⟩
  simpa only [probe,agg,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    using hw (probe n t)

def top (p : ℤ) : ℝ := if 1 ≤ p then 1 else 0

theorem gap_obstruction (hn : 20*((h:ℤ)+1) ≤ n) {c : ℝ} (hc : c ≠ 0) :
    ¬ Span n h (fun t => c * dot n top t) := by
  rintro ⟨L,hl⟩
  dsimp only at hl
  have hf : Flat L n := by
    intro x y hx hy
    rw [agg_bend,← hl x hx,← hl y hy,← hl _ (hx.add hy),dot_add]
    ring
  obtain ⟨P,hd,h0,hp⟩ := central_poly (by omega) hf
  have hz : ∀ i, 2*start h + 2 ≤ i → i ≤ 2*start h + 2 + ↑(h+2) →
      P i - c = 0 := by
    intro i hi hi'
    unfold start at hi hi'
    have h₁ : Core n h i := by unfold Core start;omega
    have he : 1 ≤ i := by omega
    rw [← hp i h₁,← hl _ (unit_plus i),dot_unit top (mem_Icc.mpr (core_inside h₁))]
    simp [top,he]
  have he := int_zero (hd.sub (deg_const c _)) _ hz 0
  exact hc (by simpa [h0] using he)

end OrbitGap

open Finset Equiv

noncomputable section

namespace OrbitGap

variable {m n h : ℕ} {I : Type} [LinearOrder I] [Fintype I]

def rank (s : Perm (Fin n)) (i : Fin n) : ℤ := (s i).val + (1 : ℤ)

theorem rank_inj (s : Perm (Fin n)) : Function.Injective (rank s) := by
  intro i j h
  unfold rank at h
  exact s.injective (Fin.ext (by omega))

theorem rank_range (s : Perm (Fin n)) (i : Fin n) :
    1 ≤ rank s i ∧ rank s i ≤ n := by unfold rank;omega

theorem sort_unique {r : I → ℤ} (hr : Function.Injective r) :
    ∃! e : Perm I, StrictMono (r ∘ e) := by
  classical
  let a := Equiv.ofInjective r hr
  let t := Fintype.orderIsoFinOfCardEq I rfl
  let b := Fintype.orderIsoFinOfCardEq (Set.range r) (Fintype.card_congr a).symm
  let d := t.symm.trans b
  let e := d.toEquiv.trans a.symm
  have hd (i) : r (e i) = (d i : ℤ) := congrArg Subtype.val (a.apply_symm_apply (d i))
  have he : StrictMono (r ∘ e) := by
    intro i j hij
    simp only [Function.comp_apply,hd]
    exact d.strictMono hij
  refine ⟨e,he,fun u hu => ?_⟩
  let p := u.trans e.symm
  have hp : StrictMono p := by
    intro i j hij
    apply he.lt_iff_lt.mp
    simpa [Function.comp,p] using hu hij
  let E := hp.orderIsoOfSurjective p p.surjective
  have id : E = OrderIso.refl _ := Subsingleton.elim _ _
  ext i
  have : e.symm (u i) = i := congrArg (fun q : I ≃o I => q i) id
  exact e.symm_apply_eq.mp this

theorem rank_permutation {r : I → Fin n} (hr : Function.Injective r)
    {x : I → ℤ} (hx : Place n x) :
    ∃ s : Perm (Fin n), rank s ∘ r = x := by
  classical
  let v (i : I) : Fin n := ⟨(x i-1).toNat,by have := hx.2 i;omega⟩
  have e (i) : ((v i).val : ℤ) + 1 = x i := by
    dsimp [v];have := hx.2 i;omega
  have hv : Function.Injective v := by
    intro i j he
    exact hx.1.injective (by rw [← e,← e j,he])
  let a := Equiv.ofInjective r hr
  let b := Equiv.ofInjective v hv
  let E := a.symm.trans b
  refine ⟨E.extendSubtype,funext fun i => ?_⟩
  have H : E.extendSubtype (r i) = v i := by
    rw [Equiv.extendSubtype_apply_of_mem E _ (Set.mem_range_self _)]
    exact congrArg (fun j => (b j).val) (a.symm_apply_apply i)
  rw [Function.comp_apply,rank,H,e]

def fiber (r : I → Fin n) (x : I → ℤ) : Finset (Perm (Fin n)) := by
  classical
  exact univ.filter fun s => rank s ∘ r = x

def fixes (r : I → Fin n) : Finset (Perm (Fin n)) := by
  classical
  exact univ.filter fun s => ∀ i, s (r i) = r i

theorem card_fiber {r : I → Fin n} (hr : Function.Injective r)
    {x : I → ℤ} (hx : Place n x) : #(fiber r x) = #(fixes r) := by
  classical
  obtain ⟨s,hs⟩ := rank_permutation hr hx
  symm
  refine card_bij' (fun u _ => u.trans s) (fun v _ => v.trans s.symm)
    (fun u hu => ?_) (fun v hv => ?_) (by intro u _;ext;simp) (by intro v _;ext;simp)
  · have h := (mem_filter.mp hu).2
    rw [← hs]
    apply mem_filter.mpr
    exact ⟨mem_univ _,funext fun i => by simp [rank,h i]⟩
  · have h := (mem_filter.mp hv).2.trans hs.symm
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    have eq := congrFun h i
    simp only [Function.comp_apply,rank] at eq
    exact s.symm_apply_eq.mpr (Fin.ext (by omega))

theorem ordered_sum {r : I → Fin n} (hr : Function.Injective r)
    (G : Perm (Fin n) → ℝ) (F : (I → ℤ) → ℝ)
    (ev : ∀ s, StrictMono (rank s ∘ r) → G s = F (rank s ∘ r)) :
    (∑ s ∈ univ.filter (fun s => StrictMono (rank s ∘ r)), G s) =
    ∑ x ∈ sites n I, (#(fixes r) : ℝ)*F x := by
  classical
  let U : Finset (Perm (Fin n)) := univ.filter fun s => StrictMono (rank s ∘ r)
  have E (s) (hs : s ∈ U) : rank s ∘ r ∈ sites n I :=
    mem_sites.mpr ⟨(mem_filter.mp hs).2,fun _ => rank_range _ _⟩
  rw [← sum_fiberwise_of_maps_to (g := fun s => rank s ∘ r) E G]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_sites.mp hx
  have eq : U.filter (fun s => rank s ∘ r = x) = fiber r x := by
    ext s
    simp only [U,fiber,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun hs => ⟨hs.symm ▸ hx'.1,hs⟩⟩
  rw [eq,← card_fiber hr hx',← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun s hs => ?_
  have e := (mem_filter.mp hs).2
  rw [ev s (by rw [e];exact hx'.1),e]

theorem span_orbit {r : I → Fin n} (hr : Function.Injective r) (hi : Fintype.card I ≤ h)
    (G : Perm (Fin n) → Ray → ℝ) (a : ℝ)
    (ev : ∀ e : Perm I, ∃ A B : ℝ, ∃ L M : I → ℝ, ∀ s : Perm (Fin n),
      StrictMono (rank s ∘ (r ∘ e)) → ∀ t, Plus t →
      G s t = dot n (shape A B L M (rank s ∘ (r ∘ e))) t) :
    Span n h (fun t => ∑ s, a * |G s t|) := by
  classical
  let U (e : Perm I) := univ.filter (fun s : Perm (Fin n) => StrictMono (rank s ∘ (r ∘ e)))
  let g (e : Perm I) (t : Ray) := ∑ s ∈ U e, a * |G s t|
  have hs (e : Perm I) : Span n h (g e) := by
    obtain ⟨A,B,L,M,hg⟩ := ev e
    apply (span_shape (Int.natCast_nonneg n) hi A B L M ((#(fixes (r ∘ e)) : ℝ)*a)).congr
    intro t ht
    symm
    have E := ordered_sum (hr.comp e.injective) (fun s => a * |G s t|)
      (fun x => a * |dot n (shape A B L M x) t|) (fun s hu => by rw [hg s hu t ht])
    exact E.trans (sum_congr rfl fun x _ => (mul_assoc ..).symm)
  apply (span_total (s := univ) (f := g) (fun e _ => hs e)).congr
  intro t _
  simp only [g,U,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  obtain ⟨e,he,he'⟩ := sort_unique ((rank_inj s).comp hr)
  rw [sum_eq_single_of_mem e (mem_univ _)]
  · exact ite_eq_left he
  exact fun u _ h => ite_eq_right (fun he => h (he' u he))

def stepAt (r : ℤ) (p : ℤ) : ℝ := if r ≤ p then 1 else 0

def input (s : Perm (Fin n)) (t : Ray) (i : Fin n) : ℝ :=
  dot n (stepAt (rank s i)) t

def edge (r u p : ℤ) := stepAt (min r u) p

theorem dot_mono (f g : Ray) (t : Ray) (ht : Plus t)
    (he : ∀ p, p ∈ Icc 0 (n:ℤ) → f p ≤ g p) : dot n f t ≤ dot n g t :=
  sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (he p hp) (ht p)

theorem dot_rev (r u : ℤ) (e : r ≤ u) (t : Ray) (ht : Plus t) :
    dot n (stepAt u) t ≤ dot n (stepAt r) t := by
  apply dot_mono _ _ _ ht
  intro p _
  unfold stepAt
  split_ifs <;> norm_num
  omega

theorem input_nonneg (s : Perm (Fin n)) (t : Ray) (ht : Plus t) (i : Fin n) :
    0 ≤ input s t i :=
  by
    unfold input dot
    apply sum_nonneg
    exact fun p _ => mul_nonneg (show 0 ≤ stepAt (rank s i) p by unfold stepAt;split <;> norm_num) (ht p)

theorem edge_dot (s : Perm (Fin n)) (t : Ray) (ht : Plus t) (i j : Fin n) :
    max (input s t i) (input s t j) = dot n (edge (rank s i) (rank s j)) t := by
  unfold input edge
  rcases le_total (rank s i) (rank s j) with h|h
  · rw [min_eq_left h,max_eq_left (dot_rev _ _ h t ht)]
  rw [min_eq_right h,max_eq_right (dot_rev _ _ h t ht)]

theorem input_peak (s : Perm (Fin n)) (t : Ray) (ht : Plus t) {i : Fin n}
    (hi : ∀ j, input s t j ≤ input s t i) : input s t i = dot n top t := by
  have hn := i.isLt
  let j := s.symm ⟨0,by omega⟩
  have hj : rank s j = 1 := by simp [rank,j]
  apply le_antisymm (dot_rev 1 _ (rank_range s i).1 t ht)
  have e := hi j
  rwa [input,hj] at e

theorem step_sum (s : Perm (Fin n)) {p : ℤ} (hp : p ∈ Icc 0 (n:ℤ)) :
    (∑ i, stepAt (rank s i) p) = p := by
  have ht := mem_Icc.mp hp
  refine (Equiv.sum_comp s (fun i => stepAt ((i.val:ℤ)+1) p)).trans ?_
  by_cases he : p = n
  · simp [stepAt,he,show ∀ i : Fin n, (i.val:ℤ)+1 ≤ n from fun _ => by omega]
  let a : Fin n := ⟨p.toNat,by omega⟩
  have h (i : Fin n) : (i.val:ℤ)+1 ≤ p ↔ i < a := by
    simp only [a,Fin.lt_def];omega
  simp only [stepAt,h,← sum_filter]
  have eq : univ.filter (fun i => i < a) = Iio a := by ext;simp
  rw [eq,sum_const,Fin.card_Iio,nsmul_eq_mul,mul_one]
  dsimp [a]
  norm_cast
  omega

theorem edge_sum (s : Perm (Fin n)) {p : ℤ} (hp : p ∈ Icc 0 (n:ℤ)) (r : ℤ) :
    (∑ i, edge r (rank s i) p) = if r ≤ p then (n:ℝ) else p := by
  by_cases he : r ≤ p
  · simp [edge,stepAt,min_le_iff,he]
  simp only [ite_eq_right he]
  convert step_sum s hp using 1
  simp [edge,stepAt,min_le_iff,he]

theorem total_sum (s : Perm (Fin n)) {p : ℤ} (hp : p ∈ Icc 0 (n:ℤ)) :
    (∑ i, ∑ j, edge (rank s i) (rank s j) p) = 2*(n:ℝ)*p - (p:ℝ)^2 := by
  have e (r : ℤ) : (if r ≤ p then (n:ℝ) else (p:ℝ)) =
      (p:ℝ) + ((n:ℝ)-p)*stepAt r p := by
    unfold stepAt;split <;> ring
  simp_rw [edge_sum s hp,e]
  rw [sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,← mul_sum,step_sum s hp]
  ring

def formula (r : I → Fin n) (A B : ℝ) (d : I → ℝ) (R : I → I → ℝ) (v : Fin n → ℝ) :=
  (A*(∑ i, ∑ j, max (v i) (v j)) + B*(∑ i, v i)) +
  (∑ a, d a * ∑ j, max (v (r a)) (v j)) +
  ∑ a, ∑ b, R a b * max (v (r a)) (v (r b))

omit [LinearOrder I] in

theorem reorder (r : I → Fin n) (A B : ℝ) (d : I → ℝ) (R : I → I → ℝ)
    (v : Fin n → ℝ) (e : Perm I) :
    formula r A B d R v = formula (r ∘ e) A B (d ∘ e) (fun i j => R (e i) (e j)) v := by
  unfold formula
  congr 1
  · congr 1
    exact (Equiv.sum_comp e (fun a => d a * ∑ j, max (v (r a)) (v j))).symm
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  exact Equiv.sum_comp e (fun j => R (e i) j * max (v (r (e i))) (v (r j)))

theorem dot_tot {J : Type} [Fintype J] (f : J → Ray) (t : Ray) :
    (∑ i, dot n (f i) t) = dot n (fun p => ∑ i, f i p) t := by
  unfold dot
  simp_rw [sum_mul]
  rw [sum_comm]

theorem dot_mul (n : ℤ) (a : ℝ) (f t : Ray) :
    a * dot n f t = dot n (fun p => a*f p) t := by
  simp [dot,mul_sum,mul_assoc]

theorem dot_plus (n : ℤ) (f g t : Ray) :
    dot n f t + dot n g t = dot n (fun p => f p + g p) t := by
  simp [dot,add_mul,sum_add_distrib]

def credit (R : I → I → ℝ) (i : I) :=
  (∑ j, if i ≤ j then R i j else 0) + (∑ j, if i < j then R j i else 0)

theorem earlier (R : I → I → ℝ) {u : I → ℤ} (hu : StrictMono u) (p : ℤ) :
    (∑ i, ∑ j, R i j * edge (u i) (u j) p) =
      ∑ i, credit R i * stepAt (u i) p := by
  have E (i j : I) : R i j * edge (u i) (u j) p =
      (if i ≤ j then R i j else 0)*stepAt (u i) p +
      (if j < i then R i j else 0)*stepAt (u j) p := by
    rcases le_or_gt i j with h|h
    · simp [edge,min_eq_left (hu.monotone h),h,not_lt_of_ge h]
    simp [edge,min_eq_right (hu h).le,h,not_le_of_gt h]
  simp only [E,sum_add_distrib,credit,add_mul,sum_mul]
  rw [sum_comm (f := fun i j => (if j < i then R i j else 0)*stepAt (u j) p)]

theorem formula_dot {r : I → Fin n} (A B : ℝ) (d : I → ℝ) (R : I → I → ℝ)
    (s : Perm (Fin n)) (hs : StrictMono (rank s ∘ r)) (t : Ray) (ht : Plus t) :
    formula r A B d R (input s t) =
      dot n (shape (-A) (2*n*A+B) (fun i => d i*n + credit R i) d (rank s ∘ r)) t := by
  unfold formula
  simp only [edge_dot s t ht]
  simp only [input,dot_tot,dot_mul,dot_plus]
  unfold dot
  refine sum_congr rfl fun p hp => ?_
  dsimp only
  rw [total_sum s hp,step_sum s hp]
  have he : (∑ a, ∑ b, R a b * edge (rank s (r a)) (rank s (r b)) p) =
      ∑ i, credit R i * stepAt (rank s (r i)) p := earlier R hs p
  rw [he,shape,add_assoc,← sum_add_distrib]
  unfold base
  congr 2
  · ring
  refine sum_congr rfl fun a _ => ?_
  rw [edge_sum s hp]
  unfold stepAt part
  simp only [Function.comp_apply]
  split <;> ring

theorem span_formula {r : I → Fin n} (hr : Function.Injective r) (hi : Fintype.card I ≤ h)
    (A B : ℝ) (d : I → ℝ) (R : I → I → ℝ) (a : ℝ) :
    Span n h (fun t => ∑ s, a * |formula r A B d R (input s t)|) := by
  apply span_orbit hr hi (fun s t => formula r A B d R (input s t))
  intro e
  let K (i j : I) := R (e i) (e j)
  refine ⟨-A,2*n*A+B,fun i => d (e i)*n+credit K i,d ∘ e,fun s hs t ht => ?_⟩
  exact (reorder r A B d R _ e).trans (formula_dot A B (d ∘ e) K s hs t ht)

end OrbitGap

open Finset Equiv Filter

noncomputable section

namespace OrbitGap

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

variable {m n h q : ℕ}

def raw (U : Mat n) (x : Fin n → ℝ) := ∑ i, ∑ j, U i j * max (x i) (x j)

def sym (U : Mat n) : Mat n := fun i j => (U i j + U j i)/2

def mass (U : Mat n) := ∑ i, ∑ j, U i j

theorem raw_sym (U : Mat n) (x : Fin n → ℝ) : raw (sym U) x = raw U x := by
  have hh : (∑ i, ∑ j, U j i * max (x i) (x j)) = raw U x := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [max_comm]
  unfold raw sym
  simp_rw [div_mul_eq_mul_div,add_mul]
  simp only [sum_add_distrib,← sum_div,hh]
  unfold raw
  ring

def Framed (B : Mat n) (h : ℕ) :=
  ∃ H : Finset (Fin n), #H ≤ h ∧ ∃ A D : ℝ, ∃ d : Fin n → ℝ,
    (∀ i, i ∉ H → d i = 0) ∧ ∀ i j, i ∉ H ∨ j ∉ H →
      B i j = A + (if i = j then D else 0) + d i + d j

theorem sum_frame (H : Finset (Fin n)) (F : Fin n → ℝ) (hf : ∀ i, i ∉ H → F i = 0) :
    (∑ i, F i) = ∑ i : H, F i.val := by
  exact (sum_subset (subset_univ H) (fun i _ hi => hf _ hi)).symm.trans (sum_attach H F).symm

theorem expand (B : Mat n) (H : Finset (Fin n)) (A D : ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, i ∉ H → d i = 0)
    (hb : ∀ i j, i ∉ H ∨ j ∉ H → B i j = A + (if i = j then D else 0) + d i + d j) :
    ∃ R : H → H → ℝ, ∀ x : Fin n → ℝ, raw B x =
      formula (fun i : H => i.val) A D (fun i => 2*d i) R x := by
  let K (i j : Fin n) := B i j - (A + (if i = j then D else 0) + d i + d j)
  have hz i j (h : i ∉ H ∨ j ∉ H) : K i j = 0 := sub_eq_zero.mpr (hb i j h)
  refine ⟨fun i j => K i j, fun x => ?_⟩
  have E : (∑ i, ∑ j, K i j * max (x i) (x j)) =
      ∑ i : H, ∑ j : H, K i j * max (x i) (x j) := by
    rw [sum_frame H _ (fun i hi => sum_eq_zero fun j _ => by rw [hz i j (.inl hi),zero_mul])]
    exact sum_congr rfl fun i _ => sum_frame H _ (fun j hj => by rw [hz _ j (.inr hj),zero_mul])
  have dup : (∑ i, ∑ j, d j * max (x i) (x j)) = ∑ i, ∑ j, d i * max (x i) (x j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [max_comm]
  have col : (∑ i : H, 2*d i * ∑ j, max (x i) (x j)) =
      2 * ∑ i, ∑ j, d i * max (x i) (x j) := by
    rw [sum_frame H (fun i => ∑ j, d i * max (x i) (x j)) (fun i hi => by simp [hd i hi]),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,mul_assoc]
  unfold formula
  rw [← E,col]
  dsimp only [K]
  simp only [sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true,max_self,dup,← mul_sum]
  unfold raw
  ring

theorem absolute_row {B : Mat n} (hb : Framed B h) (a : ℝ) :
    Span n h (fun t => ∑ s, a * |raw B (input s t)|) := by
  obtain ⟨H,hh,A,D,d,hd,hb⟩ := hb
  obtain ⟨R,eq⟩ := expand B H A D d hd hb
  simp_rw [eq]
  exact span_formula Subtype.val_injective (by simpa : Fintype.card H ≤ h)
    A D (fun i : H => 2*d i) R a

theorem pair_term (hh : 2 ≤ h) (i j : Fin n) (a : ℝ) :
    Span n h (fun t => ∑ s, a * max (input s t i) (input s t j)) := by
  let H := ({i,j} : Finset (Fin n))
  let m : H := ⟨i,by simp [H]⟩
  let k : H := ⟨j,by simp [H]⟩
  have hcard : Fintype.card H ≤ h := by
    rw [Fintype.card_coe]
    exact (card_insert_le i {j}).trans (by simpa)
  let R (u v : H) : ℝ := if u = m then (if v = k then 1 else 0) else 0
  apply (span_formula Subtype.val_injective hcard 0 0 (fun _ : H => 0) R a).congr
  intro t ht
  refine sum_congr rfl fun s _ => ?_
  have hn : 0 ≤ max (input s t i) (input s t j) := (input_nonneg s _ ht i).trans (le_max_left ..)
  simp [formula,R,ite_mul,m,k,abs_of_nonneg hn]

theorem plain_row (hh : 2 ≤ h) (U : Mat n) (a : ℝ) :
    Span n h (fun t => ∑ s, a * raw U (input s t)) := by
  have H := span_total (s := univ)
    (f := fun i t => ∑ j, ∑ s, (a*U i j) * max (input s t i) (input s t j))
    (n := n) (h := h)
    (fun i _ => span_total (s := univ)
      (f := fun j t => ∑ s, (a*U i j) * max (input s t i) (input s t j))
      (fun j _ => pair_term hh i j _))
  apply H.congr
  intro t _
  unfold raw
  simp only [mul_sum,← mul_assoc]
  conv_rhs =>
    rw [sum_comm]
    arg 2;ext i
    rw [sum_comm]

theorem row_gate (hh : 2 ≤ h) (U : Mat n) (a : ℝ) (hu : Framed (sym U) h) :
    Span n h (fun t => ∑ s, a*max 0 (raw U (input s t))) := by
  apply ((plain_row hh U (a/2)).add (absolute_row hu (a/2))).congr
  intro t _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [raw_sym]
  cases le_total 0 (raw U (input s t)) with
  | inl hl => rw [max_eq_right hl,abs_of_nonneg hl];ring
  | inr hl => rw [max_eq_left hl,abs_of_nonpos hl];ring

def Exact (F : (Fin n → ℝ) → ℝ) :=
  ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧ F x = x i

def family (R : Mat n) (U : Fin q → Mat n) (v : Fin q → ℝ) (x : Fin n → ℝ) :=
  raw R x + ∑ k, v k * max 0 (raw (U k) x)

def remGate (U : Mat n) (x : Fin n → ℝ) :=
  if 0 < mass U then raw U x else if mass U < 0 then 0 else max 0 (raw U x)

theorem raw_shift (U : Mat n) (x : Fin n → ℝ) (t : ℝ) :
    raw U (fun i => x i + t) = raw U x + mass U * t := by
  unfold raw mass
  simp only [max_add_add_right,mul_add,sum_add_distrib,sum_mul]

theorem raw_const (U : Mat n) (t : ℝ) : raw U (fun _ => t) = mass U * t := by
  simp [raw,mass,sum_mul]

theorem gate_shift (U : Mat n) (x : Fin n → ℝ) :
    ∀ᶠ t in atTop, max 0 (raw U (fun i => x i + t)) - max 0 (raw U (fun _ => t)) =
      remGate U x := by
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-raw U x/mass U)] with t ht he
  rw [raw_shift,raw_const]
  unfold remGate
  rcases lt_trichotomy 0 (mass U) with h|h|h
  · have hh : 0 ≤ raw U x + mass U * t := by linarith [(div_le_iff₀ h).mp he]
    rw [max_eq_right hh,max_eq_right (mul_nonneg h.le ht),ite_eq_left h,add_sub_cancel_right]
  · simp [← h]
  have hh : raw U x + mass U * t ≤ 0 := by linarith [(div_le_iff_of_neg h).mp he]
  rw [max_eq_left hh,max_eq_left (mul_nonpos_of_nonpos_of_nonneg h.le ht),
    ite_eq_right (not_lt_of_gt h),ite_eq_left h,sub_self]

variable {R : Mat n} {U : Fin q → Mat n} {v : Fin q → ℝ}

theorem translate (hf : Exact (family R U v)) :
    Exact (fun x => raw R x + ∑ k, v k * remGate (U k) x) := by
  intro x
  obtain ⟨i,hi,_⟩ := hf x
  refine ⟨i,hi,?_⟩
  obtain ⟨t,ht⟩ := ((eventually_all_finset (univ : Finset (Fin q))).mpr
    (fun k _ => gate_shift (U k) x)).exists
  obtain ⟨j,hj,hf'⟩ := hf (fun i => x i + t)
  obtain ⟨_,_,hf''⟩ := hf (fun _ => t)
  have eq : x j = x i := (hi j).antisymm (le_of_add_le_add_right (hj i))
  have e : family R U v (fun i => x i + t) - family R U v (fun _ => t) = x i := by
    rw [hf',hf'',eq,add_sub_cancel_right]
  unfold family at e
  rw [raw_shift,raw_const] at e
  dsimp only
  simp_rw [← ht _ (mem_univ _),mul_sub,sum_sub_distrib]
  linarith

theorem unframed (hh : 2 ≤ h) (hn : 20*(h+1) ≤ n) (hf : Exact (family R U v)) :
    ∃ k, v k ≠ 0 ∧ mass (U k) = 0 ∧ ¬ Framed (sym (U k)) h := by
  by_contra! hneg
  have gate (k : Fin q) :
      Span n h (fun t => ∑ s, v k * remGate (U k) (input s t)) := by
    by_cases hz : v k = 0
    · simpa [hz] using span_zero n h
    rcases lt_trichotomy (mass (U k)) 0 with hc|hc|hc
    · simpa [remGate,hc,not_lt_of_gt hc] using span_zero n h
    · simpa [remGate,hc] using row_gate hh (U k) (v k) (hneg k hz hc)
    simpa [remGate,hc] using plain_row hh (U k) (v k)
  have sum := span_total (s := univ) (f := fun k t => ∑ s, v k * remGate (U k) (input s t))
    (n := n) (h := h) (fun k _ => gate k)
  have pos : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  apply gap_obstruction (h := h) (n := n) (by exact_mod_cast hn) pos
  apply ((plain_row hh R 1).add sum).congr
  intro t ht
  simp only [one_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun k s => v k * remGate (U k) (input s t)),
    ← sum_add_distrib]
  have eq (s : Perm (Fin n)) : raw R (input s t) + ∑ k, v k * remGate (U k) (input s t) =
      dot n top t := by
    obtain ⟨i,hi,h⟩ := translate hf (input s t)
    exact h.trans (input_peak s t ht hi)
  simp only [eq,sum_const,card_univ,nsmul_eq_mul]

def SymmetricRow (B : Mat n) := ∀ i j, B i j = B j i

theorem frame_test {B : Mat n} (hs : SymmetricRow B) (hn : h+2 ≤ n)
    {H : Finset (Fin n)} (hh : #H ≤ h)
    (diag : ∀ i ∉ H, ∀ j ∉ H, B i i = B j j)
    (col : ∀ i ∉ H, ∀ j ∉ H, ∀ k, k ≠ i → k ≠ j → B i k = B j k) :
    Framed B h := by
  have hc : 1 < #Hᶜ := by rw [card_compl,Fintype.card_fin];omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
  rw [mem_compl] at ha hb
  let A := B a b
  let D := B a a - A
  let d (i) := if i ∈ H then B a i - A else 0
  have hout : ∀ i, i ∉ H → d i = 0 := fun i hi => ite_eq_right hi
  have edge (k) (hk : k ∉ H) (hne : k ≠ a) : B a k = A :=
    (hs a k).trans ((col k hk b hb a hne.symm hab).trans (hs b a))
  have full (i) (hi : i ∉ H) (j) (hj : j ∉ H) (hne : i ≠ j) : B i j = A := by
    by_cases h : j = a
    · subst j;exact (hs ..).trans (edge i hi hne)
    exact (col i hi a ha j hne.symm h).trans (edge j hj h)
  have row (i) (hi : i ∉ H) (j) :
      B i j = A + (if i = j then D else 0) + d i + d j := by
    by_cases he : i = j
    · subst j
      rw [diag _ hi _ ha,hout i hi,ite_eq_left rfl]
      unfold D
      ring
    rw [hout i hi,ite_eq_right he]
    by_cases hj : j ∈ H
    · have e : j ≠ a := fun h => ha (h ▸ hj)
      rw [col i hi a ha j (Ne.symm he) e,show d j = B a j - A from ite_eq_left hj]
      ring
    rw [full i hi j hj he,hout j hj]
    ring
  refine ⟨H,hh,A,D,d,hout,fun i j hj => ?_⟩
  rcases hj with h|h
  · exact row i h j
  rw [hs,row _ h]
  simp only [eq_comm (a := j)]
  ring

theorem bad_swap {B : Mat n} (hs : SymmetricRow B) (hn : h+2 ≤ n) (hb : ¬ Framed B h)
    (H : Finset (Fin n)) (hh : #H ≤ h) :
    ∃ (T : Finset (Fin n)) (s : Perm (Fin n)) (a b : Fin n),
      H ⊆ T ∧ #T ≤ #H + 3 ∧ (∀ i ∈ H, s i = i) ∧
      a ∈ T ∧ b ∈ T ∧ s a ∈ T ∧ s b ∈ T ∧ B a b ≠ B (s a) (s b) := by
  have small (i j k : Fin n) : #(insert i (insert j (insert k H))) ≤ #H+3 := by
    have := card_insert_le i (insert j (insert k H))
    have := card_insert_le j (insert k H)
    have := card_insert_le k H
    omega
  have fix (i) (hi : i ∉ H) (j) (hj : j ∉ H) :
      ∀ k ∈ H, swap i j k = k :=
    fun _ hk => swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj)
  by_contra he
  apply hb
  apply frame_test hs hn hh
  · intro i hi j hj
    by_contra h
    apply he
    refine ⟨_,swap i j,i,i,fun _ hu => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu)),small i j i,fix i hi j hj,?_⟩
    simp [h]
  intro i hi j hj k hki hkj
  by_contra h
  apply he
  refine ⟨_,swap i j,i,k,fun _ hu => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu)),small i j k,fix i hi j hj,?_⟩
  simp [swap_apply_of_ne_of_ne hki hkj,h]

def relabel (s : Perm (Fin n)) (B : Mat n) : Mat n := fun i j => B (s i) (s j)

def orbitOn (B : Mat n) (H : Finset (Fin n)) : Finset (Mat n) := by
  classical
  exact (univ.filter fun s : Perm (Fin n) => ∀ i ∈ H, s i = i).image (fun s => relabel s B)

theorem mem_orbit {B D : Mat n} {H : Finset (Fin n)} :
    D ∈ orbitOn B H ↔ ∃ s, (∀ i ∈ H, s i = i) ∧ relabel s B = D := by
  classical
  simp only [orbitOn,mem_image,mem_filter,mem_univ,true_and]

theorem double_step {B : Mat n} {H T : Finset (Fin n)} (hsub : H ⊆ T)
    {s : Perm (Fin n)} (hs : ∀ i ∈ H, s i = i)
    {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) (ha' : s a ∈ T) (hb' : s b ∈ T)
    (hne : B a b ≠ B (s a) (s b)) :
    2 * #(orbitOn B T) ≤ #(orbitOn B H) := by
  classical
  let K := orbitOn B T
  have left : K ⊆ orbitOn B H := by
    intro D hD
    obtain ⟨u,hu,rfl⟩ := mem_orbit.mp hD
    exact mem_orbit.mpr ⟨u,fun i hi => hu i (hsub hi),rfl⟩
  have right : K.image (relabel s) ⊆ orbitOn B H := by
    intro D hD
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hD
    obtain ⟨u,hu,rfl⟩ := mem_orbit.mp hE
    refine mem_orbit.mpr ⟨s.trans u,fun i hi => ?_,rfl⟩
    rw [Equiv.trans_apply,hs i hi,hu i (hsub hi)]
  have hd : Disjoint K (K.image (relabel s)) := by
    refine disjoint_left.mpr fun D hD hD' => ?_
    obtain ⟨E,hE,eq⟩ := mem_image.mp hD'
    obtain ⟨u,hu,rfl⟩ := mem_orbit.mp hD
    obtain ⟨v,hv,rfl⟩ := mem_orbit.mp hE
    have e := congrFun (congrFun eq a) b
    unfold relabel at e
    rw [hv _ ha',hv _ hb',hu _ ha,hu _ hb] at e
    exact hne e.symm
  have inj : Function.Injective (relabel s) := by
    intro C D e
    funext i j
    simpa only [relabel,apply_symm_apply] using congrFun (congrFun e (s.symm i)) (s.symm j)
  have h := card_le_card (union_subset left right)
  rw [card_union_of_disjoint hd,card_image_of_injective _ inj,← two_mul] at h
  exact h

theorem orbit_bound {B : Mat n} (hs : SymmetricRow B) (hn : h+2 ≤ n) (hb : ¬ Framed B h)
    (r : ℕ) (H : Finset (Fin n)) (hr : #H + 3*r ≤ h+3) :
    2^r ≤ #(orbitOn B H) := by
  induction r generalizing H with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨B,mem_orbit.mpr ⟨Equiv.refl _,fun _ _ => rfl,rfl⟩⟩
  | succ r ih =>
    obtain ⟨T,s,a,b,sub,sz,fix,ha,hb,ha',hb',he⟩ := bad_swap hs hn hb H (by omega)
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (ih T (by omega))).trans (double_step sub fix ha hb ha' hb' he)

def dropSet (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 0 else 1

theorem drop_raw (B : Mat n) (S : Finset (Fin n)) :
    raw B (dropSet S) = mass B - ∑ i ∈ S, ∑ j ∈ S, B i j := by
  have e (i j : Fin n) : B i j * max (dropSet S i) (dropSet S j) =
      B i j - if i ∈ S then (if j ∈ S then B i j else 0) else 0 := by
    unfold dropSet
    split_ifs <;> simp
  unfold raw mass
  simp only [e,sum_sub_distrib]
  congr 1
  have row (i : Fin n) : (∑ j, if i ∈ S then (if j ∈ S then B i j else 0) else 0) =
      if i ∈ S then (∑ j ∈ S, B i j) else 0 := by
    by_cases hi : i ∈ S <;> simp [hi,sum_ite_mem]
  simp_rw [row,sum_ite_mem,univ_inter]

theorem recover {B D : Mat n} (hb : SymmetricRow B) (hd : SymmetricRow D) {a : ℝ}
    (he : ∀ S : Finset (Fin n), #S ≤ 2 → raw B (dropSet S) = a*raw D (dropSet S)) :
    ∀ i j, B i j = a*D i j := by
  simp_rw [drop_raw] at he
  have hm : mass B = a*mass D := by simpa using he ∅ (by simp)
  have diag (i : Fin n) : B i i = a*D i i := by
    have h := he {i} (by simp)
    simp only [sum_singleton] at h
    linarith
  intro i j
  by_cases hi : i = j
  · subst j;exact diag _
  have h := he {i,j} ((card_insert_le _ _).trans (by simp))
  simp only [sum_insert (notMem_singleton.mpr hi),sum_singleton,hb j i,hd j i] at h
  linarith [diag i,diag j]

theorem raw_relabel (B : Mat n) (s : Perm (Fin n)) (x : Fin n → ℝ) :
    raw (relabel s B) x = raw B (fun i => x (s.symm i)) := by
  unfold raw relabel
  refine Fintype.sum_equiv s _ _ fun i => ?_
  refine Fintype.sum_equiv s _ _ fun j => ?_
  simp

theorem sym_symmetric (B : Mat n) : SymmetricRow (sym B) := by
  intro i j
  simp only [sym,add_comm]

theorem nonzero_entry {B : Mat n} (hb : ¬Framed B h) : ∃ i j, B i j ≠ 0 := by
  by_contra! e
  apply hb
  exact ⟨∅,by simp,0,0,fun _ => 0,fun _ _ => rfl,fun i j _ => by simp [e]⟩

def Many (B : Mat n) (m : ℕ) :=
  ∃ s : Fin (2^m) → Perm (Fin n), ∀ t u, t ≠ u → ∀ a : ℝ,
    ∃ S : Finset (Fin n), #S ≤ 2 ∧
      raw B (fun i => dropSet S (s t i)) ≠ a * raw B (fun i => dropSet S (s u i))

theorem projective {B : Mat n} (hn : h+2 ≤ n) (hm : 3*m ≤ h+1)
    (hb : ¬ Framed (sym B) h) : Many B m := by
  classical
  obtain ⟨i,j,hij⟩ := nonzero_entry hb
  let H := ({i,j} : Finset (Fin n))
  have hH : #H ≤ 2 := (card_insert_le i {j}).trans (by simp)
  let S := orbitOn (sym B) H
  have hc : Fintype.card (Fin (2^m)) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact orbit_bound (sym_symmetric _) hn hb m H (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  choose s fix hs using fun t => mem_orbit.mp (e t).property
  refine ⟨fun t => (s t).symm,fun t u htu a => ?_⟩
  by_contra! he
  have ht (v) : SymmetricRow (relabel (s v) (sym B)) :=
    fun _ _ => sym_symmetric _ _ _
  have h := recover (ht t) (ht u) (a := a) (fun T hT => by
    rw [raw_relabel,raw_relabel,raw_sym,raw_sym]
    exact he T hT)
  have he' : a = 1 := by
    have hi : i ∈ H := by simp [H]
    have hj : j ∈ H := by simp [H]
    have h' := h i j
    unfold relabel at h'
    rw [fix t i hi,fix t j hj,fix u i hi,fix u j hj] at h'
    exact mul_right_cancel₀ hij (h'.symm.trans (one_mul _).symm)
  apply htu
  apply e.injective
  apply Subtype.ext
  rw [← hs,← hs]
  exact funext fun k => funext fun l => by simpa only [he',one_mul] using h k l

theorem orbit_barrier (hm : 1 ≤ m) (hn : 60*m ≤ n) (hf : Exact (family R U v)) :
    ∃ k, v k ≠ 0 ∧ mass (U k) = 0 ∧ Many (U k) m := by
  obtain ⟨k,hk,hz,he⟩ := unframed (h := 3*m-1) (by omega) (by omega) hf
  exact ⟨k,hk,hz,projective (by omega) (by omega) he⟩

end OrbitGap

theorem Conjectures.AiFoundations.ReluProjectiveOrbits : (by
  classical
  exact
    ∀ n q m : ℕ, 1 ≤ m → 60*m ≤ n →
    ∀ (R : Fin n → Fin n → ℝ) (U : Fin q → Fin n → Fin n → ℝ) (v : Fin q → ℝ),
      let P := fun (B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) =>
        ∑ i, ∑ j, B i j * max (x i) (x j)
      let y := fun (S : Finset (Fin n)) (i : Fin n) => if i ∈ S then (0 : ℝ) else 1
      (∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
        P R x + (∑ k, v k * max 0 (P (U k) x)) = x i) →
      ∃ k, v k ≠ 0 ∧ (∑ i, ∑ j, U k i j) = 0 ∧
        ∃ s : Fin (2^m) → Equiv.Perm (Fin n), ∀ t u, t ≠ u → ∀ a : ℝ,
          ∃ S : Finset (Fin n), S.card ≤ 2 ∧
            P (U k) (fun i => y S (s t i)) ≠ a * P (U k) (fun i => y S (s u i))) := by
  dsimp only
  intro n q m hm hn R U v he
  exact OrbitGap.orbit_barrier (R := R) (U := U) (v := v) hm hn he
