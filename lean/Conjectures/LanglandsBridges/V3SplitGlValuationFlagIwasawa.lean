import Mathlib

namespace FlagElim
variable {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ}
private abbrev M (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F
private abbrev U (F : Type) [Field F] (n : ℕ) := (M F n)ˣ
private def good (k : U F n) := ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
private theorem ident (i j : Fin n) : (1 : M F n) i j ∈ O := by
  rw [Matrix.one_apply]; split <;> simp
private theorem mulGood {a b : U F n} (ha : good O a) (hb : good O b) : good O (a*b) := by
  intro i j
  rw [mul_inv_rev]
  constructor
  · rw [Units.val_mul, Matrix.mul_apply]
    exact O.sum_mem fun t _ => mul_mem (ha i t).1 (hb t j).1
  · rw [Units.val_mul, Matrix.mul_apply]
    exact O.sum_mem fun t _ => mul_mem (hb i t).2 (ha t j).2
private theorem invGood {a : U F n} (ha : good O a) : good O a⁻¹ := by
  intro i j
  rw [inv_inv]; exact (ha i j).symm

private theorem shear (i j : Fin n) (hne : j ≠ i) (c : F) (hc : c ∈ O) :
    ∃ k : U F n, good O k ∧ ∀ (a : M F n) x y,
      (a*k.val) x y = a x y - if y = j then a x i * c else 0 := by
  let e : M F n := Matrix.of fun x y => if x = i then (if y = j then c else 0) else 0
  have act (a : M F n) (x y : Fin n) : (a*e) x y = if y = j then a x i * c else 0 := by
    simp [Matrix.mul_apply, e, mul_ite]
  have sq : e * e = 0 := by
    ext x y
    rw [act]; simp [e, Ne.symm hne]
  have mem (x y : Fin n) : e x y ∈ O := by
    simp only [e, Matrix.of_apply]; split_ifs <;> simp [hc]
  let k : U F n := ⟨1-e, 1+e, by rw [sub_mul, one_mul, mul_add, mul_one, sq]; abel,
    by rw [add_mul, one_mul, mul_sub, mul_one, sq]; abel⟩
  refine ⟨k, ?_, ?_⟩
  · intro x y
    exact ⟨O.sub_mem (ident O x y) (mem x y), add_mem (ident O x y) (mem x y)⟩
  · intro a x y
    change (a*(1-e)) x y = _
    rw [mul_sub, mul_one, Matrix.sub_apply, act]

private theorem swapCols (i j : Fin n) :
    ∃ k : U F n, good O k ∧ ∀ (a : M F n) x y,
      (a*k.val) x y = a x (Equiv.swap i j y) := by
  let s := Equiv.swap i j
  let p : M F n := Matrix.of fun x y => (1 : M F n) x (s y)
  have act (a : M F n) (x y : Fin n) : (a*p) x y = a x (s y) := by
    simp [Matrix.mul_apply, p, Matrix.one_apply]
  have sq : p*p = 1 := by
    ext x y
    rw [act]
    change (1 : M F n) x (s (s y)) = (1 : M F n) x y
    have hs : s (s y) = y := by
      by_cases hy : y = i
      · subst y; simp [s]
      by_cases hj : y = j
      · subst y; simp [s]
      simp [s, Equiv.swap_apply_of_ne_of_ne hy hj]
    rw [hs]
  exact ⟨⟨p,p,sq,sq⟩, fun x y => ⟨ident O x (s y), ident O x (s y)⟩, act⟩

private theorem pairStep (a : U F n) (i j : Fin n) (hne : j ≠ i) :
    ∃ k : U F n, good O k ∧ (a*k).val i j = 0 ∧
      (∀ x y, y ≠ i → y ≠ j → (a*k).val x y = a.val x y) ∧
      (∀ x, a.val x i = 0 → a.val x j = 0 → (a*k).val x i = 0 ∧ (a*k).val x j = 0) := by
  by_cases h : a.val i j = 0
  · refine ⟨1, fun x y => ⟨ident O x y, ident O x y⟩, ?_⟩
    rw [mul_one]; exact ⟨h, fun _ _ _ _ => rfl, fun _ hx hy => ⟨hx,hy⟩⟩
  by_cases d : a.val i i ≠ 0 ∧ a.val i j / a.val i i ∈ O
  · obtain ⟨k,hk,act⟩ := shear O i j hne _ d.2
    refine ⟨k,hk,?_,?_,?_⟩
    · rw [Units.val_mul, act, if_pos rfl, mul_div_cancel₀ _ d.1, sub_self]
    · intro x y _ hy; simp [Units.val_mul, act, hy]
    · intro x hx hy; simp [Units.val_mul, act, hx, hy]
  have hc : a.val i i / a.val i j ∈ O := by
    by_cases hi : a.val i i = 0
    · simp [hi]
    rcases O.mem_or_inv_mem (a.val i j / a.val i i) with ht|ht
    · exact (d ⟨hi,ht⟩).elim
    · simpa using ht
  obtain ⟨p,hp,sw⟩ := swapCols (F := F) O i j
  obtain ⟨k,hk,act⟩ := shear O i j hne _ hc
  refine ⟨p*k,mulGood O hp hk,?_,?_,?_⟩
  · rw [← mul_assoc, Units.val_mul, act, if_pos rfl, Units.val_mul, sw, sw,
        Equiv.swap_apply_right, Equiv.swap_apply_left, mul_div_cancel₀ _ h, sub_self]
  · intro x y hi hj
    rw [← mul_assoc, Units.val_mul, act, if_neg hj, sub_zero, Units.val_mul, sw,
      Equiv.swap_apply_of_ne_of_ne hi hj]
  · intro x hx hy
    simp only [← mul_assoc, Units.val_mul, act, sw, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hx, hy, zero_mul, ite_self, sub_zero, and_self]

private theorem rowStep (a : U F n) (i : Fin n)
    (ha : ∀ x y, i < x → y < x → a.val x y = 0)
    (s : Finset (Fin n)) (hs : ∀ j ∈ s, j < i) :
    ∃ k : U F n, good O k ∧ (∀ j ∈ s, (a*k).val i j = 0) ∧
      ∀ x y, i < x → y < x → (a*k).val x y = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun x y => ⟨ident O x y, ident O x y⟩, ?_⟩
    simpa using ha
  | @insert j s hj ih =>
    have ji := hs j (Finset.mem_insert_self _ _)
    obtain ⟨k,hk,hz,ht⟩ := ih (fun l hl => hs l (Finset.mem_insert_of_mem hl))
    obtain ⟨p,hp,hj0,keep,both⟩ := pairStep O (a*k) i j ji.ne
    refine ⟨k*p,mulGood O hk hp,?_⟩
    rw [← mul_assoc]
    constructor
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact hj0
      rw [keep i l (hs l (Finset.mem_insert_of_mem hl)).ne (by rintro rfl; contradiction)]
      exact hz l hl
    · intro x y hx hy
      have hh := both x (ht x i hx hx) (ht x j hx (ji.trans hx))
      by_cases h : y = i
      · subst y; exact hh.1
      by_cases e : y = j
      · subst y; exact hh.2
      rw [keep x y h e]; exact ht x y hx hy

private theorem reduceFlag (a : U F n) (t : ℕ) :
    ∃ k : U F n, good O k ∧ ∀ x y : Fin n, n ≤ x.val + t → y < x → (a*k).val x y = 0 := by
  induction t with
  | zero =>
    refine ⟨1, fun x y => ⟨ident O x y, ident O x y⟩, ?_⟩
    intro x y h; omega
  | succ t ih =>
    obtain ⟨k,hk,ht⟩ := ih
    by_cases h : t < n
    · let i : Fin n := ⟨n-1-t, by omega⟩
      have hi : i.val = n-1-t := rfl
      obtain ⟨p,hp,hz,hu⟩ := rowStep O (a*k) i (fun x y hx => ht x y (by omega))
        (Finset.Iio i) (fun _ hm => Finset.mem_Iio.mp hm)
      refine ⟨k*p,mulGood O hk hp,?_⟩
      rw [← mul_assoc]
      intro x y hx hy
      by_cases e : x = i
      · subst x; exact hz y (Finset.mem_Iio.mpr hy)
      exact hu x y (by omega) hy
    exact ⟨k,hk,fun x y _ => ht x y (by omega)⟩

private theorem invPar {r : ℕ} (b : Fin n → Fin r) (a : U F n)
    (h : ∀ i j, b j < b i → a.val i j = 0) :
    ∀ i j, b j < b i → (a⁻¹).val i j = 0 := by
  have ht : a.val.BlockTriangular b := fun {_ _} hij => h _ _ hij
  have hi : (a.val⁻¹).BlockTriangular b := Matrix.blockTriangular_inv_of_blockTriangular ht
  have e : a.val⁻¹ = (a⁻¹).val := Matrix.inv_eq_right_inv a.val_inv
  rw [e] at hi
  exact fun i j hij => hi hij

private theorem prodDiag (a b : U F n) (ha : ∀ i j, j < i → a.val i j = 0)
    (hb : ∀ i j, j < i → b.val i j = 0) (i : Fin n) :
    (a*b).val i i = a.val i i * b.val i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hl|hl
    · rw [ha i j hl, zero_mul]
    · rw [hb j i hl, mul_zero]
  · simp
end FlagElim
open FlagElim

theorem Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa : (by
  classical
  exact
    ∀ (F : Type) [Field F] (O : ValuationSubring F) (n : ℕ),
    let G := (Matrix (Fin n) (Fin n) F)ˣ
    let integral := fun k : G => ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let upper := fun b : G => ∀ i j, j < i → b.val i j = 0
    let diag := fun b : G => fun i => b.val i i
    let eqUnit := fun x y : F => x ≠ 0 ∧ y ≠ 0 ∧ x / y ∈ O ∧ y / x ∈ O
    (∀ g : G, ∃ b k : G, g = b * k ∧ upper b ∧ upper b⁻¹ ∧ integral k ∧
      ∀ g' b' k' : G, g' = b' * k' → upper b' → integral k' → integral (g⁻¹ * g') →
        ∀ i, eqUnit (diag b i) (diag b' i)) ∧
    ∀ (r : ℕ) (block : Fin n → Fin r), Monotone block →
      let par := fun p : G => ∀ i j, block j < block i → p.val i j = 0
      let cut := fun p : G => Matrix.of (fun i j => if block i = block j then p.val i j else 0)
      let levi := fun p : G => ∀ i j, block i ≠ block j → p.val i j = 0
      (∀ g : G, ∃ p k : G, g = p * k ∧ par p ∧ par p⁻¹ ∧ integral k) ∧
      (∀ p q : G, par p → par q → cut (p*q) = cut p * cut q) ∧
      (∀ p : G, par p → par p⁻¹ → integral p →
        ∃ m : G, m.val = cut p ∧ (m⁻¹).val = cut p⁻¹ ∧ levi m ∧ integral m) ∧
      ∀ m : G, levi m → integral m → ∃ p : G, par p ∧ par p⁻¹ ∧ integral p ∧ cut p = m.val) := by
  classical
  intro F inst O n G integral upper diag eqUnit
  have ui (a : G) (h : upper a) : upper a⁻¹ := invPar id a h
  have dec (g : G) : ∃ b k : G, g = b*k ∧ upper b ∧ upper b⁻¹ ∧ integral k := by
    obtain ⟨p,hp,h⟩ := reduceFlag O g n
    have u : upper (g*p) := fun x y => h x y (by omega)
    exact ⟨g*p,p⁻¹,by simp,u,ui _ u,invGood O hp⟩
  constructor
  · intro g
    obtain ⟨b,k,hg,hb,hi,hk⟩ := dec g
    refine ⟨b,k,hg,hb,hi,hk,?_⟩
    intro g' b' k' hg' hb' hk' hh i
    have he : k * (g⁻¹*g') * k'⁻¹ = b⁻¹*b' := by
      rw [hg,hg',mul_inv_rev]; simp [mul_assoc]
    have hu : good O (b⁻¹*b') := by
      rw [← he]
      exact mulGood O (mulGood O hk hh) (invGood O hk')
    have nz (a : G) (ha : upper a) : diag a i ≠ 0 ∧ diag a⁻¹ i = (diag a i)⁻¹ := by
      have hm := prodDiag a a⁻¹ ha (ui a ha) i
      rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at hm
      exact ⟨left_ne_zero_of_mul_eq_one hm.symm, (inv_eq_of_mul_eq_one_right hm.symm).symm⟩
    have ratio (a c : G) (ha : upper a) (hc : upper c) (ht : good O (a⁻¹*c)) :
        diag c i / diag a i ∈ O := by
      have ht' := (ht i i).1
      rw [prodDiag _ _ (ui _ ha) hc] at ht'
      change diag a⁻¹ i * diag c i ∈ O at ht'
      rwa [div_eq_mul_inv, mul_comm, ← (nz a ha).2]
    refine ⟨(nz b hb).1,(nz b' hb').1,ratio b' b hb' hb ?_,ratio b b' hb hb' hu⟩
    simpa only [mul_inv_rev, inv_inv] using invGood O hu
  intro r block mono par cut levi
  have cm (p q : G) (hp : par p) (hq : par q) : cut (p*q) = cut p * cut q := by
    ext i j
    simp only [cut, Matrix.of_apply, Units.val_mul, Matrix.mul_apply]
    by_cases e : block i = block j
    · rw [if_pos e]
      change (p.val * q.val) i j = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      rcases lt_trichotomy (block t) (block i) with h|h|h
      · simp [hp i t h, h.ne']
      · simp [h, e]
      · simp [hq t j (by rw [← e]; exact h), h.ne]
    · rw [if_neg e]
      symm; apply Finset.sum_eq_zero
      intro t _
      by_cases h : block i = block t
      · simp [show block t ≠ block j from fun ht => e (h.trans ht)]
      · simp [h]
  refine ⟨?_,cm,?_,?_⟩
  · intro g
    obtain ⟨p,k,h,hp,hi,hk⟩ := dec g
    exact ⟨p,k,h,fun i j hij => hp i j (lt_of_not_ge fun h => hij.not_ge (mono h)),
      fun i j hij => hi i j (lt_of_not_ge fun h => hij.not_ge (mono h)),hk⟩
  · intro p hp hi hk
    have one : cut 1 = 1 := by
      ext i j
      by_cases h : i = j
      · subst j; simp [cut]
      · simp [cut, Matrix.one_apply, h]
    let m : G := ⟨cut p, cut p⁻¹, by rw [← cm p p⁻¹ hp hi, mul_inv_cancel, one],
      by rw [← cm p⁻¹ p hi hp, inv_mul_cancel, one]⟩
    refine ⟨m,rfl,rfl,?_,?_⟩
    · intro i j h
      change cut p i j = 0
      simp [cut,h]
    · intro i j
      change cut p i j ∈ O ∧ cut p⁻¹ i j ∈ O
      by_cases h : block i = block j
      · simpa [cut,h] using hk i j
      · simp [cut,h]
  · intro m hm hk
    have hp : par m := fun i j h => hm i j h.ne'
    refine ⟨m,hp,invPar block m hp,hk,?_⟩
    ext i j
    by_cases h : block i = block j
    · simp [cut,h]
    · simp [cut,h,hm i j h]
