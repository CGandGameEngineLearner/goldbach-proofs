import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SmallQuadZero
import Conjectures.CenterManuscripts.HqqEllipticSwitch


open PrimeQuadraticDecision

private theorem quad_bound (D : Fin 4 → ℤ) (x : Fin 4 → ℚ)
    (hx : ∃ i, (D i:ℚ)*x i ≠ 0) (hz : (∑ i, (D i:ℚ)*x i^2) = 0) :
    ∃ y : Fin 4 → ℤ, (∀ i, |y i| ≤ (3*(∑ i, |D i|)+2)^4) ∧
    (∃ i, D i*y i ≠ 0) ∧ (∑ i, D i*y i^2) = 0 := by
  classical
  let s := Finset.univ.filter (fun i => D i ≠ 0)
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let f := fun i : Fin s.card => (e i).val
  have hmem (i : Fin s.card) : D (f i) ≠ 0 := (Finset.mem_filter.mp (e i).property).2
  have hreindex {R : Type} [AddCommMonoid R] (h : Fin 4 → R) (hh : ∀ i, D i = 0 → h i = 0) :
      (∑ i : Fin s.card, h (f i)) = ∑ i, h i := by
    calc
      _ = ∑ i : ↥s, h i.val := e.sum_comp (fun i => h i.val)
      _ = ∑ i ∈ s, h i := Finset.sum_attach s h
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
        intro i hi hn
        apply hh
        by_contra hne
        exact hn (Finset.mem_filter.mpr ⟨hi,hne⟩))
  let M : Fin s.card → Fin s.card → ℤ := fun i j => if i = j then D (f i) else 0
  have hsym : ∀ i j, M i j = M j i := by intro i j; simp [M,eq_comm]; split <;> simp_all
  have h0 : (fun i => x (f i)) ≠ 0 := by
    obtain ⟨i,hi⟩ := hx
    have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi (by simp [h])⟩
    intro hc
    have eq := congrFun hc (e.symm ⟨i,hs⟩)
    have hxi : x i = 0 := by simpa [f] using eq
    exact hi (by simp [hxi])
  have hq : (∑ i, ∑ j, (M i j:ℚ)*x (f i)*x (f j)) = 0 := by
    have h := hreindex (fun i => (D i:ℚ)*x i^2) (by intro i hi; simp [hi])
    rw [hz] at h
    simpa [M,ite_mul,mul_assoc,sq] using h
  obtain ⟨y,hy,hmy,hby⟩ := (rat_hom_zero_iff_small hsym).mp ⟨_,h0,hq⟩
  have hsm : matS M = ∑ i, |D i| := by
    have h := hreindex (fun i => |D i|) (by intro i hi; simp [hi])
    simpa [matS,M,apply_ite abs] using h
  let Y : Fin 4 → ℤ := fun i => if h : i ∈ s then y (e.symm ⟨i,h⟩) else 0
  have hY (i : Fin s.card) : Y (f i) = y i := by simp [Y,f,(e i).property]
  refine ⟨Y,?_,?_,?_⟩
  · have hcard : s.card ≤ 4 := (Finset.card_le_univ s).trans (by simp)
    rw [hsm] at hby
    have hpos : 1 ≤ 3*(∑ i, |D i|)+2 := by
      have ht : 0 ≤ ∑ i, |D i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      omega
    have hh (k : Fin s.card) : |y k| ≤ vecH y := by
      unfold vecH
      have hm : k ∈ (Finset.univ : Finset (Fin s.card)) := Finset.mem_univ _
      generalize (Finset.univ : Finset (Fin s.card)) = t at hm ⊢
      induction t using Finset.cons_induction with
      | empty => simp at hm
      | cons j t hj ih =>
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.mp hm with rfl|h
        · exact le_max_left _ _
        · exact (ih h).trans (le_max_right _ _)
    intro i
    unfold Y
    split
    · exact (hh _).trans (hby.trans (pow_le_pow_right₀ hpos hcard))
    · rw [abs_zero]; positivity
  · by_contra! h
    apply hy
    funext i
    have hi := h (f i)
    rw [hY] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hmem i)
  · rw [← hreindex (fun i => D i * Y i^2) (by intro i hi; simp [hi])]
    simpa [matQ,matB,M,ite_mul,mul_assoc,sq,hY] using hmy



private theorem quad_alg (a t c : ℚ) :
    (∃ X Y Z : ℚ, X^2 - a*Y^2 + c*Z^2 = t) ↔
      (t = 0 ∨ ∃ x y z w : ℚ,
        (x ≠ 0 ∨ a*y ≠ 0 ∨ c*z ≠ 0 ∨ t*w ≠ 0) ∧ x^2 - a*y^2 + c*z^2 - t*w^2 = 0) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    by_cases ht : t = 0
    · exact Or.inl ht
    refine Or.inr ⟨x,y,z,1,.inr (.inr (.inr (by simpa using ht))), ?_⟩
    simp [h]
  · rintro (rfl | ⟨x,y,z,w,hn,h⟩)
    · exact ⟨0,0,0,by simp⟩
    by_cases hw : w = 0
    · subst w
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
      rcases hn with hx | hy | hz | ht
      · let l := (t-1)/(2*x)
        have hl : l*(2*x) = t-1 := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx)
        refine ⟨1+l*x,l*y,l*z,?_⟩
        linear_combination l^2 * h + hl
      · let l := (t+a)/(-2*(a*y))
        have hl : l*(-2*(a*y)) = t+a := div_mul_cancel₀ _ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hy)
        refine ⟨l*x,1+l*y,l*z,?_⟩
        linear_combination l^2 * h + hl
      · let l := (t-c)/(2*(c*z))
        have hl : l*(2*(c*z)) = t-c := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hz)
        refine ⟨l*x,l*y,1+l*z,?_⟩
        linear_combination l^2 * h + hl
      · exact False.elim (ht (mul_zero _))
    · refine ⟨x/w,y/w,z/w,?_⟩
      field_simp
      linear_combination h

private theorem quad_transfer (bound : ∀ D : Fin 4 → ℤ, ∀ x : Fin 4 → ℚ,
    (∃ i, (D i:ℚ)*x i ≠ 0) → (∑ i, (D i:ℚ)*x i^2) = 0 →
    ∃ y : Fin 4 → ℤ, (∀ i, |y i| ≤ (3*(∑ i, |D i|)+2)^4) ∧
      (∃ i, D i*y i ≠ 0) ∧ (∑ i, D i*y i^2) = 0) (a t c : ℤ) :
    (∃ X Y Z : ℚ, X^2 - (a:ℚ)*Y^2 + (c:ℚ)*Z^2 = (t:ℚ)) ↔
    (let B : ℤ := (3*(1+|a|+|c|+|t|)+2)^4
     t = 0 ∨ ∃ x y z w : ℤ, |x| ≤ B ∧ |y| ≤ B ∧ |z| ≤ B ∧ |w| ≤ B ∧
       (x ≠ 0 ∨ a*y ≠ 0 ∨ c*z ≠ 0 ∨ t*w ≠ 0) ∧ x^2-a*y^2+c*z^2-t*w^2=0) := by
  rw [quad_alg]
  dsimp only
  constructor
  · rintro (ht | ⟨x,y,z,w,hn,h⟩)
    · exact Or.inl (by exact_mod_cast ht)
    let D : Fin 4 → ℤ := ![1,-a,c,-t]
    let X : Fin 4 → ℚ := ![x,y,z,w]
    have hD : ∃ i, (D i : ℚ) * X i ≠ 0 := by
      rcases hn with hx | hy | hz | hw
      · exact ⟨0, by simpa [D,X] using hx⟩
      · exact ⟨1, by simpa [D,X] using hy⟩
      · exact ⟨2, by simpa [D,X] using hz⟩
      · exact ⟨3, by simpa [D,X] using hw⟩
    have hq : (∑ i, (D i:ℚ) * X i^2) = 0 := by
      simpa [Fin.sum_univ_four, D, X, sub_eq_add_neg] using h
    obtain ⟨v,hB,⟨i,hi⟩,hv⟩ := bound D X hD hq
    simp [Fin.sum_univ_four, D] at hB
    refine Or.inr ⟨v 0,v 1,v 2,v 3,hB 0,hB 1,hB 2,hB 3,?_,?_⟩
    · fin_cases i
      · exact .inl (by simpa [D] using hi)
      · exact .inr (.inl (by simpa [D] using hi))
      · exact .inr (.inr (.inl (by simpa [D] using hi)))
      · exact .inr (.inr (.inr (by simpa [D] using hi)))
    · simpa [Fin.sum_univ_four, D, sub_eq_add_neg] using hv
  · rintro (ht | ⟨x,y,z,w,_,_,_,_,hn,h⟩)
    · exact Or.inl (by exact_mod_cast ht)
    exact Or.inr ⟨x,y,z,w,by exact_mod_cast hn,by exact_mod_cast h⟩


private theorem quartic_pred : Computable (fun x : ℤ => x - 1) := by
  apply Primrec.to_comp
  apply Primrec.encode_iff.mp
  have hp : Primrec (fun n : ℕ => if n = 0 then 1 else if n % 2 = 0 then n - 2 else n + 2) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1)
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)) (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))
        (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
  apply (hp.comp (α := ℤ) Primrec.encode).of_eq
  intro x
  have hpos (n : ℕ) : Encodable.encode (Int.ofNat n) = 2*n := rfl
  have hneg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2*n+1 := rfl
  cases x with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ j =>
      rw [show Int.ofNat (j+1) - 1 = Int.ofNat j by change ((j+1:ℕ):ℤ) - 1 = (j:ℤ); omega, hpos, hpos]
      rw [ite_eq_right (show 2*(j+1) ≠ 0 by omega), ite_eq_left (show 2*(j+1) % 2 = 0 by omega)]
      omega
  | negSucc j =>
    rw [show Int.negSucc j - 1 = Int.negSucc (j+1) by omega, hneg, hneg]
    rw [ite_eq_right (show 2*j+1 ≠ 0 by omega), ite_eq_right (show (2*j+1) % 2 ≠ 0 by omega)]
    omega

private theorem quartic_apply
    (switch : ∀ z h : ℚ, h*(h+1)=z^3 → z=0 ∧ (h=0 ∨ h= -1))
    (algo : ComputablePred (fun p : ℤ × ℤ × ℤ =>
      ∃ X Y Z : ℚ, X^2 - (p.1:ℚ)*Y^2 + (p.2.2:ℚ)*Z^2 = (p.2.1:ℚ))) :
    (by
  classical
  exact let B := fun (a x y : ℚ) => y^2+x*y+(1-a)/4*x^2; let f := fun (a t c x y w z : ℚ) => let h := B a x y+c*w^2-t; h*(h+1)=z^3; ∃ dec : ℤ × ℤ × ℤ → Bool, Computable dec ∧ ∀ a t c : ℤ, (dec (a,t,c) = true ↔ ∃ x y w z : ℚ, f a t c x y w z)) := by
  classical
  let Q : ℤ × ℤ × ℤ → Prop := fun p =>
    ∃ X Y Z : ℚ, X^2 - (p.1:ℚ)*Y^2 + (p.2.2:ℚ)*Z^2 = (p.2.1:ℚ)
  let T : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1,p.2.1-1,p.2.2)
  have hT : Computable T :=
    Computable.fst.pair ((quartic_pred.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))
  have hd : Computable (fun p => decide (Q p)) := ComputablePred.decide (show ComputablePred Q from algo)
  intro B f
  refine ⟨fun p => decide (Q p) || decide (Q (T p)),Primrec.or.to_comp.comp hd (hd.comp hT),?_⟩
  intro a t c
  simp only [Bool.or_eq_true, decide_eq_true_eq, Q, T, f, B, Int.cast_sub, Int.cast_one]
  constructor
  · rintro (⟨X,Y,Z,h⟩|⟨X,Y,Z,h⟩)
    · refine ⟨2*Y,X-Y,Z,0,?_⟩
      have he : (X-Y)^2+2*Y*(X-Y)+(1-(a:ℚ))/4*(2*Y)^2 + c*Z^2-t = 0 := by
        linear_combination h
      rw [he]
      norm_num
    · refine ⟨2*Y,X-Y,Z,0,?_⟩
      have he : (X-Y)^2+2*Y*(X-Y)+(1-(a:ℚ))/4*(2*Y)^2 + c*Z^2-t = -1 := by
        linear_combination h
      rw [he]
      norm_num
  · rintro ⟨x,y,w,z,h⟩
    rcases (switch z _ h).2 with h0|h1
    · left
      refine ⟨y+x/2,x/2,w,?_⟩
      linear_combination h0
    · right
      refine ⟨y+x/2,x/2,w,?_⟩
      linear_combination h1


private theorem quad_poscomp : Primrec (fun z : ℤ => z.toNat) := by
  have u : Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  apply (u.comp (α := ℤ) Primrec.encode).of_eq
  intro z
  cases z with
  | ofNat n => change (if 2*n % 2 = 0 then 2*n/2 else 0) = n; split <;> omega
  | negSucc n => change (if (2*n+1) % 2 = 0 then (2*n+1)/2 else 0) = 0; split <;> omega

private theorem quad_negcomp : Primrec (fun z : ℤ => (-z).toNat) := by
  have u : Primrec (fun n : ℕ => if n % 2 = 0 then 0 else n/2+1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
      (Primrec.const 0) (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  apply (u.comp (α := ℤ) Primrec.encode).of_eq
  intro z
  cases z with
  | ofNat n => change (if 2*n % 2 = 0 then 0 else 2*n/2+1) = (-(n:ℤ)).toNat; split <;> omega
  | negSucc n => change (if (2*n+1) % 2 = 0 then 0 else (2*n+1)/2+1) = n+1; split <;> omega

private theorem quad_diffcomp {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun z => (f z : ℤ) - (g z : ℤ)) := by
  apply Primrec.encode_iff.mp
  apply (Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_double.comp (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_double_succ.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
      (Primrec.const 1)))).of_eq
  intro z
  split
  · rw [show (f z : ℤ) - (g z : ℤ) = ((f z - g z:ℕ):ℤ) by omega]
    rfl
  · rw [show (f z : ℤ) - (g z : ℤ) = Int.negSucc (g z - f z - 1) by omega]
    rfl

private theorem quad_addcomp {α : Type} [Primcodable α] {f g : α → ℤ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun z => f z + g z) := by
  apply (quad_diffcomp (Primrec.nat_add.comp (quad_poscomp.comp hf) (quad_poscomp.comp hg))
    (Primrec.nat_add.comp (quad_negcomp.comp hf) (quad_negcomp.comp hg))).of_eq
  intro z
  omega

private theorem quad_subcomp {α : Type} [Primcodable α] {f g : α → ℤ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun z => f z - g z) := by
  apply (quad_diffcomp (Primrec.nat_add.comp (quad_poscomp.comp hf) (quad_negcomp.comp hg))
    (Primrec.nat_add.comp (quad_negcomp.comp hf) (quad_poscomp.comp hg))).of_eq
  intro z
  omega

private theorem quad_mulcomp {α : Type} [Primcodable α] {f g : α → ℤ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun z => f z * g z) := by
  have a := quad_poscomp.comp hf
  have b := quad_negcomp.comp hf
  have c := quad_poscomp.comp hg
  have d := quad_negcomp.comp hg
  apply (quad_diffcomp (Primrec.nat_add.comp (Primrec.nat_mul.comp a c) (Primrec.nat_mul.comp b d))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a d) (Primrec.nat_mul.comp b c))).of_eq
  intro z
  have H (x : ℤ) : (x.toNat : ℤ) - (-x).toNat = x := by omega
  push_cast
  calc
    _ = ((f z).toNat - ((-f z).toNat : ℤ)) * ((g z).toNat - ((-g z).toNat : ℤ)) := by ring
    _ = _ := by rw [H,H]

private theorem quad_powcomp {α : Type} [Primcodable α] {f : α → ℤ}
    (hf : Primrec f) (k : ℕ) : Primrec (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using (Primrec.const (α := α) (1:ℤ))
  | succ k ih => simpa only [pow_succ] using quad_mulcomp ih hf

private theorem quad_abscomp {α : Type} [Primcodable α] {f : α → ℤ}
    (hf : Primrec f) : Primrec (fun z => |f z|) := by
  apply (quad_diffcomp (Primrec.nat_add.comp (quad_poscomp.comp hf) (quad_negcomp.comp hf))
    (Primrec.const 0)).of_eq
  intro z
  rw [abs_eq_max_neg]
  omega

private theorem quad_excomp {α : Type} [Primcodable α] {B : α → ℤ} (hB : Primrec B)
    (h0 : ∀ p, 0 ≤ B p) {P : α → ℤ → Prop}
    (hp : PrimrecPred (fun z : ℤ × α => P z.2 z.1)) :
    PrimrecPred (fun p => ∃ x : ℤ, |x| ≤ B p ∧ P p x) := by
  have v : PrimrecRel (fun n : ℕ => fun p : α => P p n ∨ P p (-(n:ℤ))) := by
    have hu : Primrec (fun t : ℕ × α => (t.1:ℤ)) :=
      (quad_diffcomp Primrec.fst (Primrec.const 0)).of_eq (fun _ => by simp)
    have hv : Primrec (fun t : ℕ × α => -(t.1:ℤ)) :=
      (quad_diffcomp (Primrec.const 0) Primrec.fst).of_eq (fun _ => by simp)
    exact (hp.comp (hu.pair Primrec.snd)).or (hp.comp (hv.pair Primrec.snd))
  apply (v.exists_mem_list.comp (Primrec.list_range.comp
    (Primrec.succ.comp (quad_poscomp.comp hB))) Primrec.id).of_eq
  intro p
  have h := h0 p
  simp only [List.mem_range, abs_eq_max_neg]
  constructor
  · rintro ⟨x,hx,hh|hh⟩
    · exact ⟨x,by omega,hh⟩
    · exact ⟨-(x:ℤ),by omega,hh⟩
  · rintro ⟨x,hx,hp'⟩
    by_cases hh : 0 ≤ x
    · exact ⟨x.toNat,by omega,Or.inl (by rw [show (x.toNat:ℤ) = x by omega]; exact hp')⟩
    · exact ⟨(-x).toNat,by omega,Or.inr (by rw [show -((-x).toNat:ℤ) = x by omega]; exact hp')⟩

private theorem quad_compute : ComputablePred (fun p : ℤ × ℤ × ℤ =>
    let a := p.1
    let t := p.2.1
    let c := p.2.2
    let B : ℤ := (3*(1+|a|+|c|+|t|)+2)^4
    t = 0 ∨ ∃ x y z w : ℤ, |x| ≤ B ∧ |y| ≤ B ∧ |z| ≤ B ∧ |w| ≤ B ∧
      (x ≠ 0 ∨ a*y ≠ 0 ∨ c*z ≠ 0 ∨ t*w ≠ 0) ∧ x^2-a*y^2+c*z^2-t*w^2=0) := by
  let B : ℤ × ℤ × ℤ → ℤ := fun p => (3*(1+|p.1|+|p.2.2|+|p.2.1|)+2)^4
  have hB : Primrec B :=
    quad_powcomp (quad_addcomp (quad_mulcomp (Primrec.const 3)
      (quad_addcomp (quad_addcomp (quad_addcomp (Primrec.const 1) (quad_abscomp Primrec.fst))
        (quad_abscomp (Primrec.snd.comp Primrec.snd)))
        (quad_abscomp (Primrec.fst.comp Primrec.snd)))) (Primrec.const 2)) 4
  have h0 (p) : 0 ≤ B p := by unfold B; rw [show 4 = 2 * 2 by decide, pow_mul]; exact sq_nonneg _
  have hn : PrimrecPred (fun p : ℤ × ℤ × ℤ =>
      ∃ x : ℤ, |x| ≤ B p ∧ ∃ y : ℤ, |y| ≤ B p ∧ ∃ z : ℤ, |z| ≤ B p ∧ ∃ w : ℤ, |w| ≤ B p ∧
      (x ≠ 0 ∨ p.1*y ≠ 0 ∨ p.2.2*z ≠ 0 ∨ p.2.1*w ≠ 0) ∧
        x^2-p.1*y^2+p.2.2*z^2-p.2.1*w^2 = 0) := by
    apply quad_excomp hB h0
    apply quad_excomp (hB.comp Primrec.snd) (fun q => h0 q.2)
    apply quad_excomp (hB.comp (Primrec.snd.comp Primrec.snd)) (fun q => h0 q.2.2)
    apply quad_excomp (hB.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (fun q => h0 q.2.2.2)
    let D := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    have hw : Primrec (fun p : D => p.1) := Primrec.fst
    have hz : Primrec (fun p : D => p.2.1) := Primrec.fst.comp Primrec.snd
    have hy : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hx : Primrec (fun p : D => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hp : Primrec (fun p : D => p.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have ha := Primrec.fst.comp hp
    have ht := Primrec.fst.comp (Primrec.snd.comp hp)
    have hc := Primrec.snd.comp (Primrec.snd.comp hp)
    have hne {f : D → ℤ} (hf : Primrec f) : PrimrecPred (fun p => f p ≠ 0) :=
      (Primrec.eq.comp hf (Primrec.const 0)).not
    exact ((hne hx).or ((hne (quad_mulcomp ha hy)).or
      ((hne (quad_mulcomp hc hz)).or (hne (quad_mulcomp ht hw))))).and
      (Primrec.eq.comp (quad_subcomp (quad_addcomp
        (quad_subcomp (quad_powcomp hx 2) (quad_mulcomp ha (quad_powcomp hy 2)))
        (quad_mulcomp hc (quad_powcomp hz 2))) (quad_mulcomp ht (quad_powcomp hw 2)))
        (Primrec.const 0))
  have ht : PrimrecPred (fun p : ℤ × ℤ × ℤ => p.2.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
  apply (ht.or hn).computablePred.of_eq
  intro p
  change (_ ∨ _) ↔ _ ∨ _
  apply or_congr_right
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,w,hw,hq⟩
    exact ⟨x,y,z,w,hx,hy,hz,hw,hq⟩
  · rintro ⟨x,y,z,w,hx,hy,hz,hw,hq⟩
    exact ⟨x,hx,y,hy,z,hz,w,hw,hq⟩

theorem Conjectures.CenterManuscripts.HqqQuarticRationalTest : (by
  classical
  exact let B := fun (a x y : ℚ) => y^2+x*y+(1-a)/4*x^2; let f := fun (a t c x y w z : ℚ) => let h := B a x y+c*w^2-t; h*(h+1)=z^3; ∃ dec : ℤ × ℤ × ℤ → Bool, Computable dec ∧ ∀ a t c : ℤ, (dec (a,t,c) = true ↔ ∃ x y w z : ℚ, f a t c x y w z)) := by
  apply quartic_apply Conjectures.CenterManuscripts.HqqEllipticSwitch
  exact quad_compute.of_eq (fun p => (quad_transfer quad_bound p.1 p.2.1 p.2.2).symm)
