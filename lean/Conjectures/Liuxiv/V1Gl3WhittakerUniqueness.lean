import Mathlib

namespace U05WhittakerThree

open Matrix

abbrev J (n : ℕ) := Fin (n+1)
abbrev Mat (k : Type) (n : ℕ) := Matrix (J n) (J n) k
abbrev G (k : Type) [Field k] (n : ℕ) := Matrix.GeneralLinearGroup (J n) k

section Basic
variable {k : Type} [Field k] {n : ℕ}

def Par (r : ℕ) (g : G k n) :=
  ∀ i l : J n, r ≤ i.val → l ≤ i → g.val i l = (1 : Mat k n) i l

lemma par_one (r : ℕ) : Par r (1 : G k n) := fun _ _ _ _ => rfl

lemma Par.mul {r : ℕ} {g h : G k n} (a : Par r g) (b : Par r h) : Par r (g*h) := by
  intro i l hi hl
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [a i i hi le_rfl, Matrix.one_apply_eq, one_mul, b i l hi hl]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with ht|ht
    · rw [a i j hi ht.le, Matrix.one_apply_ne hj.symm, zero_mul]
    · rw [b j l (hi.trans (Fin.le_def.mp ht.le)) (hl.trans ht.le),
        Matrix.one_apply_ne (hl.trans_lt ht).ne', mul_zero]
  · simp

lemma Par.inv [Fintype k] {r : ℕ} {g : G k n} (h : Par r g) : Par r g⁻¹ := by
  have aux (a : ℕ) : Par r (g ^ a) := by
    induction a with
    | zero => rw [pow_zero]; exact par_one _
    | succ a ih => rw [pow_succ]; exact ih.mul h
  have e : g⁻¹ = g ^ (orderOf g - 1) := by
    apply mul_right_cancel (b := g)
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  exact e.symm ▸ aux _

end Basic

section Direct
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

lemma act_prod (ρ : G k n →* (V ≃ₗ[ℂ] V)) (g h : G k n) (v : V) :
    ρ (g*h) v = ρ g (ρ h v) := by rw [map_mul]; rfl

end Direct

section Reduction
variable {k : Type} [Field k] {n : ℕ}

def elementary {i j : J n} (h : i < j) (c : k) : G k n :=
  Matrix.GeneralLinearGroup.transvection i j h.ne c

lemma elemPar {i j : J n} (h : i < j) (c : k) : Par 0 (elementary h c) := by
  intro a b _ e
  have ha : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl,rfl⟩
    exact h.not_ge e
  simp [elementary, Matrix.transvection, ha]

def Mon (g : G k n) (p : Equiv.Perm (J n)) :=
  ∀ i j, g.val i j ≠ 0 ↔ j = p i

noncomputable def suppKey [DecidableEq k] (g : G k n) : Lex (J n → Lex (J n → ℕ)) :=
  toLex fun j => toLex fun i => if g.val i j = 0 then 0 else 1

lemma keyLt [DecidableEq k] {g h : G k n} {i j : J n}
    (a : ∀ l, l < j → ∀ t, h.val t l = g.val t l)
    (b : ∀ t, t < i → h.val t j = g.val t j)
    (c : h.val i j = 0) (d : g.val i j ≠ 0) : suppKey h < suppKey g := by
  refine ⟨j, ?_, i, ?_, ?_⟩
  · intro l hl
    change toLex (fun t => if h.val t l = 0 then (0:ℕ) else 1) =
      toLex (fun t => if g.val t l = 0 then (0:ℕ) else 1)
    simp only [a l hl]
  · intro t ht
    change (if h.val t j = 0 then (0:ℕ) else 1) = (if g.val t j = 0 then (0:ℕ) else 1)
    rw [b t ht]
  · change (if h.val i j = 0 then (0:ℕ) else 1) < (if g.val i j = 0 then (0:ℕ) else 1)
    simp [c,d]

lemma firstPivot [DecidableEq k] (g : G k n) (i : J n) :
    ∃ j, g.val i j ≠ 0 ∧ ∀ l, l < j → g.val i l = 0 := by
  have hex : ∃ j, g.val i j ≠ 0 := by
    by_contra! h
    have he := congrArg (fun M : Mat k n => M i i) (Units.mul_inv g)
    simp [Matrix.mul_apply,h] at he
  let s := Finset.univ.filter (fun j => g.val i j ≠ 0)
  have hn : s.Nonempty := by simpa [s,Finset.Nonempty] using hex
  refine ⟨s.min' hn,(Finset.mem_filter.mp (s.min'_mem hn)).2,?_⟩
  intro l hl
  by_contra e
  exact hl.not_ge (s.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

lemma minimalMon [DecidableEq k] (g : G k n)
    (left : ∀ u, Par 0 u → suppKey g ≤ suppKey (u * g))
    (right : ∀ u, Par 0 u → suppKey g ≤ suppKey (g * u)) :
    ∃ p, Mon g p := by
  choose p hp hzero using firstPivot g
  have above (i a : J n) (h : a < i) : g.val a (p i) = 0 := by
    by_contra e
    let c := -g.val a (p i) / g.val i (p i)
    refine (left _ (elemPar h c)).not_gt (keyLt ?_ ?_ ?_ e)
    · intro l hl t
      rcases eq_or_ne t a with rfl|ne
      · simp [elementary,hzero i l hl]
      · simp [elementary,ne]
    · intro t ht
      simp [elementary,ht.ne]
    · simp [elementary,c,div_mul_cancel₀ _ (hp i)]
  have inj : Function.Injective p := by
    intro i j h
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (hp i (h.symm ▸ above j i hij))
    · exact hij
    · exact False.elim (hp j (h ▸ above i j hij))
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j
  change g.val i j ≠ 0 ↔ j = p i
  refine ⟨fun e => ?_,by rintro rfl; exact hp i⟩
  rcases lt_trichotomy j (p i) with hj|hj|hj
  · exact False.elim (e (hzero i j hj))
  · exact hj
  let c := -g.val i j / g.val i (p i)
  exfalso
  refine (right _ (elemPar hj c)).not_gt (keyLt ?_ ?_ ?_ e)
  · intro l hl t
    simp [elementary,hl.ne]
  · intro t ht
    simp [elementary,above i t ht]
  · simp [elementary,c,div_mul_cancel₀ _ (hp i)]

lemma reduceMon [DecidableEq k] [Fintype k] (g : G k n) :
    ∃ a b : G k n, Par 0 a ∧ Par 0 b ∧ ∃ p, Mon (a*g*b) p := by
  classical
  let s := Finset.univ.filter (fun z : G k n × G k n => Par 0 z.1 ∧ Par 0 z.2)
  have hn : s.Nonempty :=
    ⟨(1,1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,par_one _,par_one _⟩⟩
  obtain ⟨⟨a,b⟩,hab,e⟩ := s.exists_min_image (fun z => suppKey (z.1*g*z.2)) hn
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hab).2
  refine ⟨a,b,ha,hb,minimalMon _ ?_ ?_⟩
  · intro u hu
    simpa only [mul_assoc] using e (u*a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.mul ha,hb⟩)
  · intro u hu
    simpa only [mul_assoc] using e (a,b*u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb.mul hu⟩)

omit [Field k] in
lemma descend (f : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → k)
    (step : ∀ i j : Fin (n+1), i.val+1 = j.val → f j < f i →
      (f j).val+1 = (f i).val ∧ w i = w j) (d : ℕ)
    (i j : Fin (n+1)) (dist : j.val ≤ i.val + d) (lt : i < j) (down : f j < f i) :
    ∀ t, i ≤ t → t ≤ j → (f t).val + t.val = (f i).val + i.val ∧ w i = w t := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    let a : Fin (n+1) := ⟨i.val+1, by omega⟩
    have va : a.val = i.val+1 := rfl
    have ha : f a < f i := by
      by_contra! h
      have hne : f a ≠ f i := f.injective.ne (by omega)
      have hj : a < j := by
        have : a ≠ j := by intro eq; rw [eq] at h; omega
        omega
      have e := ih a (by omega) hj (by omega)
      have eb := (e j hj.le le_rfl).1
      let t : Fin (n+1) := ⟨(f a).val + a.val - (f i).val, by omega⟩
      have vt : t.val = (f a).val + a.val - (f i).val := rfl
      have et := (e t (by omega) (by omega)).1
      have ht := f.injective (show f t = f i from Fin.ext (by omega))
      omega
    obtain ⟨eq,eqw⟩ := step i a rfl ha
    intro t hit htj
    rcases eq_or_ne i t with rfl|ne
    · exact ⟨rfl,rfl⟩
    rcases eq_or_ne a j with adj|ne'
    · have et : t = a := by omega
      subst t
      exact ⟨by omega,eqw⟩
    have nd : f a ≠ f j := f.injective.ne ne'
    obtain ⟨e,v⟩ := ih a (by omega) (by omega) (by omega) t (by omega) htj
    exact ⟨by omega,eqw.trans v⟩

omit [Field k] in
lemma band (f : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → k)
    (step : ∀ i j : Fin (n+1), i.val+1 = j.val → f j < f i →
      (f j).val+1 = (f i).val ∧ w i = w j) (i : Fin (n+1)) :
    f (f i) = i ∧ w i = w (f i) := by
  rcases lt_trichotomy i (f i) with h|h|h
  · obtain ⟨j,hj,hv⟩ : ∃ j, i ≤ j ∧ f j ≤ i := by
      by_contra! he
      let g : {j // i ≤ j} → {j // i ≤ j} := fun j => ⟨f j.val,(he j.val j.property).le⟩
      have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))
      obtain ⟨j,ej⟩ := (Finite.injective_iff_surjective.mp inj) ⟨i,le_rfl⟩
      exact (he j.val j.property).ne (congrArg Subtype.val ej).symm
    have hij : i < j := lt_of_le_of_ne hj (by intro e; subst j; omega)
    have e := descend f w step (n+1) i j (by omega) hij (by omega)
    have eb := (e j hj le_rfl).1
    obtain ⟨a,b⟩ := e (f i) h.le (by omega)
    exact ⟨Fin.ext (by omega),b⟩
  · rw [← h]
    exact ⟨h.symm,rfl⟩
  · obtain ⟨j,hj,hv⟩ : ∃ j, j ≤ i ∧ i ≤ f j := by
      by_contra! he
      let g : {j // j ≤ i} → {j // j ≤ i} := fun j => ⟨f j.val,(he j.val j.property).le⟩
      have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))
      obtain ⟨j,ej⟩ := (Finite.injective_iff_surjective.mp inj) ⟨i,le_rfl⟩
      exact (he j.val j.property).ne (congrArg Subtype.val ej)
    have hji : j < i := lt_of_le_of_ne hj (by intro e; subst j; omega)
    have e := descend f w step (n+1) j i (by omega) hji (by omega)
    obtain ⟨eb,wb⟩ := e i hj le_rfl
    obtain ⟨a,b⟩ := e (f i) (by omega) h.le
    exact ⟨Fin.ext (by omega),wb.symm.trans b⟩

def back (g : Mat k n) : Mat k n :=
  Matrix.of fun i j => g j.rev i.rev

lemma back_prod (g h : Mat k n) : back (g*h) = back h * back g := by
  ext i j
  simp only [back, Matrix.of_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro x
  change _ = h x.rev.rev i.rev * g j.rev x.rev.rev
  rw [Fin.rev_rev,mul_comm]

lemma back_one : back (1 : Mat k n) = 1 := by
  ext i j
  simp [back,Matrix.one_apply,Fin.rev_injective.eq_iff,eq_comm]

def mirror (g : G k n) : G k n where
  val := back g.val
  inv := back (g⁻¹).val
  val_inv := by rw [← back_prod, Units.inv_mul,back_one]
  inv_val := by rw [← back_prod, Units.mul_inv,back_one]

lemma mirror_entry (g : G k n) (i j : J n) :
    (mirror g).val i j = g.val j.rev i.rev := rfl

lemma mirror_mul (g h : G k n) : mirror (g*h) = mirror h * mirror g :=
  Units.ext (back_prod _ _)

lemma twice (g : G k n) : mirror (mirror g) = g := by
  apply Units.ext
  ext i j
  rw [mirror_entry,mirror_entry,Fin.rev_rev,Fin.rev_rev]

lemma mirror_par {g : G k n} (h : Par 0 g) : Par 0 (mirror g) := by
  intro i j _ e
  rw [mirror_entry,h _ _ (Nat.zero_le _) (Fin.rev_le_rev.mpr e)]
  exact congrArg (fun M : Mat k n => M i j) back_one

def chi (ψ : k → ℂ) (g : G k n) : ℂ := ψ (∑ i : Fin n, g.val i.castSucc i.succ)

lemma chiBack (ψ : k → ℂ) (g : G k n) : chi ψ (mirror g) = chi ψ g := by
  unfold chi
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  rw [mirror_entry,Fin.rev_succ,Fin.rev_castSucc]
  rfl

lemma chiElem (ψ : k → ℂ) {i j : J n} (h : i < j) (a : k) :
    chi ψ (elementary h a) = ψ (if i.val + 1 = j.val then a else 0) := by
  unfold chi
  congr 1
  have hh : i.val < j.val := h
  let u : Fin n := ⟨i.val,by omega⟩
  rw [Finset.sum_eq_single u]
  · change Matrix.transvection i j a u.castSucc u.succ = _
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne,
      zero_add,Matrix.single_apply]
    have hu : u.castSucc = i := rfl
    have e : j = u.succ ↔ i.val+1 = j.val := ⟨fun e => (congrArg Fin.val e).symm,
      fun e => Fin.ext e.symm⟩
    simp only [e,hu,true_and]
  · intro x _ hx
    have he : i ≠ x.castSucc := fun e => hx (Fin.ext (congrArg (fun i : J n => i.val) e.symm))
    change Matrix.transvection i j a x.castSucc x.succ = _
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne]
    simp [he]
  · simp

lemma slide {g : G k n} {p : Equiv.Perm (J n)} (hm : Mon g p)
    {i j : J n} (h : i < j) (l : p i < p j) (a : k) :
    elementary h (a * g.val i (p i)) * g = g * elementary l (a * g.val j (p j)) := by
  apply Units.ext
  ext x y
  change (Matrix.transvection i j (a * g.val i (p i)) * g.val) x y =
    (g.val * Matrix.transvection (p i) (p j) (a * g.val j (p j))) x y
  rcases eq_or_ne x i with rfl|e
  · rw [Matrix.transvection_mul_apply_same]
    rcases eq_or_ne y (p j) with rfl|d
    · rw [Matrix.mul_transvection_apply_same]
      ring
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ d,not_ne_iff.mp (mt (hm j y).mp d),mul_zero,add_zero]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ e]
    rcases eq_or_ne y (p j) with rfl|d
    · rw [Matrix.mul_transvection_apply_same,not_ne_iff.mp (mt (hm x (p i)).mp (p.injective.ne e.symm)),
        mul_zero,add_zero]
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ d]

lemma separate (ψ : k → ℂ) (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ x, ψ x ≠ 1) {a b : k} (he : ∀ t, ψ (t*a) = ψ (t*b)) : a = b := by
  by_contra ne
  obtain ⟨x,hx⟩ := nt
  let t := x / (a - b)
  have e : t*a = x+t*b := by
    rw [← sub_eq_iff_eq_add, ← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have h : ψ (t*b) ≠ 0 := by
    intro h
    have u := add (t*b) (-(t*b))
    simp [z,h] at u
  have v := he t
  rw [e,add] at v
  exact hx ((mul_eq_right₀ h).mp v)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ψ : k → ℂ} {F : G k n → V}

def Bi (ψ : k → ℂ) (F : G k n → V) :=
  ∀ u, Par 0 u → ∀ g, F (u*g) = chi ψ u • F g ∧ F (g*u) = chi ψ u • F g

lemma active (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ x, ψ x ≠ 1)
    (bi : Bi ψ F) {g : G k n} {p : Equiv.Perm (J n)} (hm : Mon g p)
    (nz : F g ≠ 0) : mirror g = g := by
  let f := p.trans Fin.revPerm
  let w := fun i => g.val i (p i)
  have hf (i : J n) : f i = (p i).rev := rfl
  have st (i j : J n) (ij : i.val + 1 = j.val) (h : f j < f i) :
      (f j).val + 1 = (f i).val ∧ w i = w j := by
    have h1 : i < j := Fin.lt_def.mpr (by omega)
    have h2 : p i < p j := Fin.rev_lt_rev.mp h
    have e (a : k) : ψ (a * w i) = ψ (a * (if (p i).val+1 = (p j).val then w j else 0)) := by
      have e1 := (bi _ (elemPar h1 (a * w i)) g).1
      have e2 := (bi _ (elemPar h2 (a * w j)) g).2
      have he : elementary h1 (a*w i) * g = g * elementary h2 (a*w j) := slide hm h1 h2 a
      rw [he,e2,chiElem,chiElem,ite_eq_left ij] at e1
      apply smul_left_injective ℂ nz
      rw [mul_ite,mul_zero]
      exact e1.symm
    have eq := separate ψ z add nt e
    split at eq
    · next q =>
      refine ⟨?_,eq⟩
      simp only [hf,Fin.val_rev]
      omega
    · exact False.elim (((hm i _).mpr rfl) eq)
  have b := band f w st
  apply Units.ext
  ext i j
  rw [mirror_entry]
  rcases eq_or_ne j (p i) with rfl|ne
  · have a := (b i).2.symm
    have d : p (f i) = i.rev :=
      Fin.rev_injective ((b i).1.trans (Fin.rev_rev i).symm)
    unfold w at a
    rw [d,hf] at a
    exact a
  · have bad : i.rev ≠ p j.rev := by
      intro he
      have h : f j.rev = i := by rw [hf, ← he,Fin.rev_rev]
      have hj := (b j.rev).1
      rw [h,hf] at hj
      exact ne (Fin.rev_injective hj.symm)
    rw [not_ne_iff.mp (mt (hm j.rev i.rev).mp bad),not_ne_iff.mp (mt (hm i j).mp ne)]

lemma biMirror [Fintype k] [DecidableEq k] (z : ψ 0 = 1)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ x, ψ x ≠ 1)
    (bi : Bi ψ F) (g : G k n) : F (mirror g) = F g := by
  have rev : Bi ψ (fun x => F (mirror x)) := by
    intro u hu x
    simp only [mirror_mul]
    rw [(bi _ (mirror_par hu) _).2,(bi _ (mirror_par hu) _).1,chiBack]
    exact ⟨rfl,rfl⟩
  obtain ⟨a,b,ha,hb,p,hm⟩ := reduceMon g
  let m := a*g*b
  have eq : F (mirror m) = F m := by
    by_cases he : F m = 0
    · by_cases h : F (mirror m) = 0
      · exact h.trans he.symm
      rw [active z add nt rev hm h]
    rw [active z add nt bi hm he]
  have em : g = a⁻¹*m*b⁻¹ := by simp [m,mul_assoc]
  rw [em]
  have er := (rev _ hb.inv (a⁻¹*m)).2
  have el := (rev _ ha.inv m).1
  exact er.trans ((congrArg (fun x => chi ψ b⁻¹ • x)
    (el.trans ((congrArg (fun x => chi ψ a⁻¹ • x) eq).trans (bi _ ha.inv m).1.symm))).trans
      (bi _ hb.inv _).2.symm)

end Reduction

section Averages
variable {k : Type} [Field k] {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Tail (r : ℕ) (g : G k n) :=
  ∀ i j : J n, j.val < r+1 ∨ j ≤ i → g.val i j = (1 : Mat k n) i j

lemma Tail.par {g : G k n} {r : ℕ} (h : Tail r g) : Par 0 g :=
  fun i j _ hj => h i j (.inr hj)

lemma tail_zero {g : G k n} : Tail 0 g ↔ Par 0 g := by
  refine ⟨fun a => a.par,fun h i j e => h i j (Nat.zero_le _) ?_⟩
  rcases e with e|e
  · exact Fin.le_def.mpr (by omega)
  exact e

lemma tailOne (r : ℕ) : Tail r (1 : G k n) := fun _ _ _ => rfl


lemma Tail.mul {g h : G k n} {r : ℕ} (a : Tail r g) (b : Tail r h) : Tail r (g*h) := by
  rintro i j (e|e)
  · have v (x : J n) : h.val x j = (1 : Mat k n) x j := b _ _ (.inl e)
    rw [Units.val_mul,Matrix.mul_apply]
    simp only [v, ← Matrix.mul_apply, Matrix.mul_one]
    exact a _ _ (.inl e)
  exact (a.par.mul b.par) _ _ (Nat.zero_le _) e

lemma chiProd {ψ : k → ℂ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {g h : G k n} (a : Par 0 g) (b : Par 0 h) : chi ψ (g*h) = chi ψ g * chi ψ h := by
  unfold chi
  rw [← add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul,Matrix.mul_apply, ← Finset.sum_subset
    (Finset.subset_univ ({i.castSucc,i.succ} : Finset (J n))) ?_]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne, a _ _ (Nat.zero_le _) le_rfl,
      b _ _ (Nat.zero_le _) le_rfl,Matrix.one_apply_eq,Matrix.one_apply_eq,one_mul,mul_one,add_comm]
  · intro t _ nt
    simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at nt
    rcases lt_or_gt_of_ne nt.1 with h1|h1
    · rw [a _ _ (Nat.zero_le _) h1.le, Matrix.one_apply_ne h1.ne',zero_mul]
    · have le : i.succ ≤ t := h1
      rw [b _ _ (Nat.zero_le _) le, Matrix.one_apply_ne nt.2,mul_zero]

lemma chiNZ {ψ : k → ℂ} (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (g : G k n) : chi ψ g ≠ 0 := by
  have ne (x : k) : ψ x ≠ 0 := by
    intro h
    have e := add x (-x)
    simp [h,z] at e
  exact ne _

variable [Fintype k]

lemma Tail.inv {g : G k n} {r : ℕ} (h : Tail r g) : Tail r g⁻¹ := by
  have aux (a : ℕ) : Tail r (g ^ a) := by
    induction a with
    | zero => rw [pow_zero]; exact tailOne _
    | succ a ih => rw [pow_succ]; exact ih.mul h
  have e : g⁻¹ = g ^ (orderOf g - 1) := by
    apply mul_right_cancel (b := g)
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  exact e.symm ▸ aux _

variable [DecidableEq k]

noncomputable def pool (k : Type) [Field k] [Fintype k] [DecidableEq k] (n r : ℕ) :=
  @Finset.filter (G k n) (Tail r) (fun _ => Classical.propDecidable _) Finset.univ

lemma memPool {r : ℕ} {g : G k n} : g ∈ pool k n r ↔ Tail r g := by simp [pool]

noncomputable def q (ψ : k → ℂ) (ρ : G k n →* (V ≃ₗ[ℂ] V)) (r : ℕ) :
    V →ₗ[ℂ] V where
  toFun v := ((pool k n r).card : ℂ)⁻¹ • ∑ g ∈ pool k n r, (chi ψ g)⁻¹ • ρ g v
  map_add' v w := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    rw [smul_comm c, Finset.smul_sum (r := c)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm (chi ψ i)⁻¹ c (ρ i v)

variable {ψ : k → ℂ} (ρ : G k n →* (V ≃ₗ[ℂ] V))

lemma qLeft (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {r : ℕ} {g : G k n} (h : Tail r g) (v : V) :
    ρ g (q ψ ρ r v) = chi ψ g • q ψ ρ r v := by
  simp only [q, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  rw [smul_comm (chi ψ g),Finset.smul_sum (r := chi ψ g)]
  congr 1
  refine Finset.sum_equiv (Equiv.mulLeft g) ?_ ?_
  · intro u
    simp only [memPool, Equiv.coe_mulLeft]
    exact ⟨h.mul,fun e => by simpa using h.inv.mul e⟩
  intro u hu
  change _ = chi ψ g • ((chi ψ (g*u))⁻¹ • ρ (g*u) v)
  rw [chiProd add h.par (memPool.mp hu).par, act_prod, smul_smul,
    mul_inv,← mul_assoc,mul_inv_cancel₀ (chiNZ z add _),one_mul]

lemma qRight (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {r : ℕ} {g : G k n} (h : Tail r g) (v : V) :
    q ψ ρ r (ρ g v) = chi ψ g • q ψ ρ r v := by
  simp only [q, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_comm (chi ψ g),Finset.smul_sum (r := chi ψ g)]
  congr 1
  refine Finset.sum_equiv (Equiv.mulRight g) ?_ ?_
  · intro u
    simp only [memPool, Equiv.coe_mulRight]
    exact ⟨fun e => e.mul h,fun e => by simpa using e.mul h.inv⟩
  intro u hu
  change _ = chi ψ g • ((chi ψ (u*g))⁻¹ • ρ (u*g) v)
  rw [chiProd add (memPool.mp hu).par h.par, act_prod, smul_smul,
    mul_comm (chi ψ u), mul_inv,← mul_assoc,mul_inv_cancel₀ (chiNZ z add _),one_mul]

lemma qKeep (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {r : ℕ} (v : V) (h : ∀ g, Tail r g → ρ g v = chi ψ g • v) :
    q ψ ρ r v = v := by
  have hn : (pool k n r).Nonempty := ⟨1,memPool.mpr (tailOne _)⟩
  simp only [q,LinearMap.coe_mk,AddHom.coe_mk]
  have e : (∑ g ∈ pool k n r, (chi ψ g)⁻¹ • ρ g v) = ∑ _g ∈ pool k n r, v := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [h _ (memPool.mp hg),inv_smul_smul₀ (chiNZ z add _)]
  rw [e, Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
  exact_mod_cast hn.card_pos.ne'

lemma qBi (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {v : V} (hv : q ψ ρ 0 v = v) :
    Bi ψ (fun g => q ψ ρ 0 (ρ g v)) := by
  intro u hu g
  have e : ρ u v = chi ψ u • v := by
    simpa only [hv] using qLeft ρ z add (tail_zero.mpr hu) v
  simp only [act_prod, e, map_smul, qRight ρ z add (tail_zero.mpr hu)]
  trivial

lemma qComm (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ x, ψ x ≠ 1)
    {v : V} (hv : q ψ ρ 0 v = v) (g h : G k n) :
    q ψ ρ 0 (ρ g (q ψ ρ 0 (ρ h v))) = q ψ ρ 0 (ρ h (q ψ ρ 0 (ρ g v))) := by
  have s : ∀ {v : V}, q ψ ρ 0 v = v → ∀ a, q ψ ρ 0 (ρ (mirror a) v) = q ψ ρ 0 (ρ a v) :=
    fun h => biMirror z add nt (qBi ρ z add h)
  have t (u : V) : q ψ ρ 0 (q ψ ρ 0 u) = q ψ ρ 0 u :=
    qKeep ρ z add _ (fun _ a => qLeft ρ z add a _)
  have step (a b : G k n) :
      q ψ ρ 0 (ρ a (q ψ ρ 0 (ρ b v))) =
        ((pool k n 0).card : ℂ)⁻¹ • ∑ u ∈ pool k n 0,
          (chi ψ u)⁻¹ • q ψ ρ 0 (ρ (a*u*b) v) := by
    rw [show q ψ ρ 0 (ρ b v) =
      ((pool k n 0).card : ℂ)⁻¹ • ∑ u ∈ pool k n 0, (chi ψ u)⁻¹ • ρ u (ρ b v) from rfl]
    simp only [map_smul, map_sum, act_prod]
  rw [← s (t (ρ g v)) h, ← s hv g,step,step]
  congr 1
  let e : Equiv.Perm (G k n) := ⟨mirror,mirror,twice,twice⟩
  refine Finset.sum_equiv e ?_ ?_
  · intro u
    rw [memPool,memPool,tail_zero,tail_zero]
    exact ⟨fun a => mirror_par a,fun a => by simpa only [e,Equiv.coe_fn_mk,twice] using mirror_par a⟩
  intro u _
  change _ = (chi ψ (mirror u))⁻¹ • q ψ ρ 0 (ρ (mirror h * mirror u * mirror g) v)
  rw [chiBack,← mirror_mul, ← mirror_mul, s hv,mul_assoc]

end Averages

section Irreducible
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ρ : G k n →* (V ≃ₗ[ℂ] V))

def Irr := ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

lemma orbit (hi : Irr ρ) {v : V} (hv : v ≠ 0) (W : Submodule ℂ V)
    (hw : ∀ g, ρ g v ∈ W) (x : V) : x ∈ W := by
  let T := ⨅ g, W.comap (ρ g).toLinearMap
  have mem (y : V) : y ∈ T ↔ ∀ g, ρ g y ∈ W := by
    simp [T, Submodule.mem_iInf]
  have inv : ∀ g y, y ∈ T → ρ g y ∈ T := by
    intro g y hy
    rw [mem] at hy ⊢
    intro h
    rw [← act_prod]
    exact hy _
  rcases hi T inv with e|e
  · have h : v ∈ T := (mem _).mpr hw
    rw [e, Submodule.mem_bot] at h
    exact (hv h).elim
  · have a : x ∈ T := by rw [e]; trivial
    simpa using (mem _).mp a 1

lemma scalarComp [FiniteDimensional ℂ V] (hi : Irr ρ) (P : Module.End ℂ V)
    (idp : ∀ x, P (P x) = P x)
    (comm : ∀ v, P v = v → ∀ g h, P (ρ g (P (ρ h v))) = P (ρ h (P (ρ g v))))
    {x : V} (hx : P x ≠ 0) (g : G k n) :
    ∃ c : ℂ, ∀ v, P (ρ g (P v)) = c • P v := by
  let T := LinearMap.range P
  let _ : Nontrivial T :=
    ⟨⟨⟨P x,x,rfl⟩,0,fun h => hx (congrArg Subtype.val h)⟩⟩
  let f : Module.End ℂ T := P.rangeRestrict.comp ((ρ g).toLinearMap.comp T.subtype)
  obtain ⟨c,e⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v,hv⟩ := e.exists_hasEigenvector
  have hne : v.val ≠ 0 := fun he => hv.2 (Subtype.ext he)
  have fix : P v.val = v.val := by
    obtain ⟨y,hy⟩ := v.property
    rw [← hy,idp]
  have eig : P (ρ g v.val) = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  let W := LinearMap.ker ((P.comp ((ρ g).toLinearMap.comp P)) - c • P)
  have mem (w : V) : w ∈ W ↔ P (ρ g (P w)) = c • P w := by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  refine ⟨c,fun w => (mem w).mp (orbit ρ hi hne W ?_ w)⟩
  intro h
  rw [mem,comm _ fix,eig,map_smul,map_smul]

lemma rankAtMost [FiniteDimensional ℂ V] (hi : Irr ρ) (P : Module.End ℂ V)
    (idp : ∀ x, P (P x) = P x)
    (comm : ∀ v, P v = v → ∀ g h, P (ρ g (P (ρ h v))) = P (ρ h (P (ρ g v))))
    (v w : V) (hv : P v ≠ 0) : ∃ z : ℂ, P w = z • P v := by
  let U := Submodule.span ℂ ({P v} : Set V)
  have h : ∀ g, ρ g (P v) ∈ U.comap P := by
    intro g
    obtain ⟨c,e⟩ := scalarComp ρ hi P idp comm hv g
    exact Submodule.mem_span_singleton.mpr ⟨c,(e v).symm⟩
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp
    (show P w ∈ U from orbit ρ hi hv (U.comap P) h w)
  exact ⟨c,e.symm⟩

end Irreducible

end U05WhittakerThree

open U05WhittakerThree

theorem Conjectures.Liuxiv.V1Gl3WhittakerUniqueness : (∀ (k : Type) [Field k] [Fintype k] (ψ : k → ℂ),
  ψ 0 = 1 → (∀ a b, ψ (a + b) = ψ a * ψ b) → (∃ t, ψ t ≠ 1) →
  let G := Matrix.GeneralLinearGroup (Fin 3) k
  let U := fun g : G => ∀ i j, j ≤ i → g.val i j = if i = j then 1 else 0
  let χ := fun g : G => ψ (g.val 0 1 + g.val 1 2)
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗ[ℂ] V)),
    (∀ S : Submodule ℂ V, (∀ g : G, ∀ x ∈ S, ρ g x ∈ S) → S = ⊥ ∨ S = ⊤) →
    let W := fun l : V →ₗ[ℂ] ℂ => ∀ g, U g → ∀ x, l (ρ g x) = χ g * l x
    ∀ l m, W l → W m → l ≠ 0 → ∃! c : ℂ, m = c • l) := by
  intro k _ _ ψ z add nt H U χ V _ _ _ ρ irr W l m hl hm hn
  classical
  let P := q (n := 2) ψ ρ 0
  have keep (a : V →ₗ[ℂ] ℂ) (ha : W a) (x : V) : a (P x) = a x := by
    have hp : (pool k 2 0).Nonempty := ⟨1,memPool.mpr (tailOne _)⟩
    simp only [P,q,LinearMap.coe_mk,AddHom.coe_mk,map_smul,map_sum]
    have e : (∑ g ∈ pool k 2 0, (chi ψ g)⁻¹ • a (ρ g x)) = ∑ _g ∈ pool k 2 0, a x := by
      apply Finset.sum_congr rfl
      intro g hg
      have hu : U g := fun i j h => (memPool.mp hg).par i j (Nat.zero_le _) h
      have he : chi ψ g = χ g := by unfold chi; rw [Fin.sum_univ_two]; rfl
      rw [ha g hu, ← he, smul_eq_mul, inv_mul_cancel_left₀ (chiNZ z add g)]
    rw [e, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
    exact_mod_cast hp.card_pos.ne'
  obtain ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  have hnz : P v ≠ 0 := by
    intro h
    exact hv ((keep l hl v).symm.trans (by rw [h,map_zero]))
  refine ⟨m v / l v, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨c, hc⟩ := rankAtMost (n := 2) ρ (fun S h => irr S (fun g u hu => h g u hu)) P
      (fun y => qKeep ρ z add _ (fun _ h => qLeft ρ z add h y))
      (fun _ h => qComm ρ z add nt h) v x hnz
    rw [LinearMap.smul_apply, ← keep m hm x, ← keep l hl x, hc, map_smul, map_smul,
      keep l hl, keep m hm, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  · intro c hc
    apply (eq_div_iff hv).mpr
    exact (congrArg (fun a : V →ₗ[ℂ] ℂ => a v) hc).symm
