import Mathlib

namespace U05BraidLift

open Equiv
variable {n : ℕ}

abbrev I (n : ℕ) := Fin (n+1)
abbrev W (n : ℕ) := Perm (I n)

def s (i : Fin n) : W n := swap i.castSucc i.succ

def down (w : W n) (i : Fin n) := w i.succ < w i.castSucc

def lex (w : W n) : Lex (I n → I n) := toLex (fun i => w i)

lemma dec {w : W n} {i : Fin n} (h : down w i) : lex (w*s i) < lex w := by
  refine ⟨i.castSucc, ?_, ?_⟩
  · intro a ha
    change w (swap i.castSucc i.succ a) = w a
    rw [swap_apply_of_ne_of_ne ha.ne (ha.trans Fin.castSucc_lt_succ).ne]
  · change w (swap i.castSucc i.succ i.castSucc) < w i.castSucc
    rw [swap_apply_left]
    exact h

lemma des {w : W n} (h : w ≠ 1) : ∃ i, down w i := by
  by_contra! e
  have hm : StrictMono w := Fin.strictMono_iff_lt_succ.mpr fun i =>
    lt_of_le_of_ne (not_lt.mp (e i)) (w.injective.ne Fin.castSucc_lt_succ.ne)
  exact h (Equiv.ext (fun i => congrFun hm.eq_id i))

lemma eqbraid {i j : Fin n} (h : i.val+1 = j.val) : s i*s j*s i = s j*s i*s j := by
  have e : i.succ = j.castSucc := Fin.ext h
  have h1 : i.castSucc ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have h2 : i.castSucc ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have h3 : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  unfold s
  rw [e, swap_mul_swap_mul_swap h1 h2]
  rw [swap_comm i.castSucc, swap_comm j.castSucc j.succ, swap_mul_swap_mul_swap h3.symm h2.symm,
    swap_comm]

lemma eqfar {i j : Fin n} (h : i.val+1 < j.val) : s i*s j = s j*s i := by
  have a : i.castSucc ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have b : i.castSucc ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have c : i.succ ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have d : i.succ ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  unfold s
  rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne a.symm c.symm,
    swap_apply_of_ne_of_ne b.symm d.symm]

lemma stepNear {w : W n} {i j : Fin n} (hi : down w i) (hj : down w j)
    (h : i.val+1 = j.val) :
    down (w*s i) j ∧ down (w*s j) i ∧ down (w*s i*s j) i ∧ down (w*s j*s i) j := by
  have e : i.succ = j.castSucc := Fin.ext h
  have h1 : i.castSucc ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have h2 : i.castSucc ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have h3 : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  simp only [down,s,Perm.mul_apply,e,swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne h1 h2,swap_apply_of_ne_of_ne h2.symm h3.symm] at *
  exact ⟨hj.trans hi, hj.trans hi, hj, hi⟩

lemma stepFar {w : W n} {i j : Fin n} (hi : down w i) (hj : down w j)
    (h : i.val+1 < j.val) : down (w*s i) j ∧ down (w*s j) i := by
  have a : i.castSucc ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have b : i.castSucc ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have c : i.succ ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have d : i.succ ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  simp only [down,s,Perm.mul_apply,swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne c d,
    swap_apply_of_ne_of_ne a.symm c.symm,swap_apply_of_ne_of_ne b.symm d.symm]
  exact ⟨hj,hi⟩

lemma wf : WellFounded (fun u w : W n => lex u < lex w) :=
  InvImage.wf lex (Finite.wellFounded_of_trans_of_irrefl _)

lemma build {X : Type} (g : Fin n → X → X) (x : X)
    (inv : ∀ i a, g i (g i a) = a)
    (far : ∀ i j : Fin n, i.val+1 < j.val → ∀ a, g i (g j a) = g j (g i a))
    (near : ∀ i j : Fin n, i.val+1 = j.val → ∀ a, g i (g j (g i a)) = g j (g i (g j a))) :
    ∃ f : W n → X, f 1 = x ∧ ∀ w i, f (w*s i) = g i (f w) := by
  classical
  let recStep (w : W n) (prev : ∀ v, lex v < lex w → X) :=
    if h : w = 1 then x else
      g (des h).choose (prev _ (dec (des h).choose_spec))
  let f := wf.fix (C := fun _ : W n => X) recStep
  have recEq (w : W n) : f w = recStep w (fun v _ => f v) := wf.fix_eq _ _
  have main (w : W n) : ∀ i, down w i → f w = g i (f (w*s i)) := by
    induction w using wf.induction with
    | h w ih =>
      have exchange (i j : Fin n) (hi : down w i) (hj : down w j) (h : i < j) :
          g i (f (w*s i)) = g j (f (w*s j)) := by
        rcases (show i.val+1 ≤ j.val from h).eq_or_lt with e|e
        · obtain ⟨a,b,c,d⟩ := stepNear hi hj e
          rw [ih _ (dec hi) _ a, ih _ (dec hj) _ b,
            ih _ (lt_trans (dec a) (dec hi)) _ c, ih _ (lt_trans (dec b) (dec hj)) _ d,
            near i j e, mul_assoc w (s i) (s j), mul_assoc w (s j) (s i),
            mul_assoc w, mul_assoc w,eqbraid e]
        · obtain ⟨a,b⟩ := stepFar hi hj e
          rw [ih _ (dec hi) _ a, ih _ (dec hj) _ b, far i j e, mul_assoc w, mul_assoc w,eqfar e]
      intro i hi
      have hn : w ≠ 1 := by
        rintro rfl
        exact Fin.castSucc_lt_succ.not_ge hi.le
      rw [recEq w]
      unfold recStep
      rw [dite_eq_right hn]
      rcases lt_trichotomy (des hn).choose i with h|h|h
      · exact exchange _ _ (des hn).choose_spec hi h
      · exact congrArg (fun l => g l (f (w*s l))) h
      · exact (exchange _ _ hi (des hn).choose_spec h).symm
  refine ⟨f, by rw [recEq]; simp [recStep], fun w i => ?_⟩
  by_cases h : down w i
  · rw [main _ _ h, inv]
  have h' : down (w*s i) i := by
    simp only [down,s,Perm.mul_apply,swap_apply_right,swap_apply_left]
    exact lt_of_le_of_ne (not_lt.mp h) (w.injective.ne Fin.castSucc_lt_succ.ne)
  rw [main _ _ h', mul_assoc, s, swap_mul_self, mul_one]

variable {K : Type} [Field K] {d : ℕ}
abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

def rat (q : K) (T : Mat K d) (a b : K) :=
  (q*a-b)⁻¹ • ((a-b) • T + ((q-1)*b) • (1 : Mat K d))

lemma sq (q : K) (T : Mat K d) (a b : K) (ha : q*a ≠ b) (hb : q*b ≠ a)
    (ht : T^2 = (q-1) • T + q • (1 : Mat K d)) :
    rat q T b a * rat q T a b = 1 := by
  rw [pow_two] at ht
  have e : ((b-a) • T + ((q-1)*a) • (1 : Mat K d)) *
      ((a-b) • T + ((q-1)*b) • (1 : Mat K d)) =
      ((q*b-a) * (q*a-b)) • (1 : Mat K d) := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, ht, one_mul, mul_one]
    module
  unfold rat
  rw [Matrix.smul_mul, Matrix.mul_smul, e,smul_smul,smul_smul]
  rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr ha)),one_smul]

lemma comm (q : K) (S T : Mat K d) (h : S*T = T*S) (a b c e : K) :
    rat q S a b * rat q T c e = rat q T c e * rat q S a b := by
  simp only [rat,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,h]
  module

lemma braid (q : K) (S T : Mat K d) (a b c : K)
    (hs : S^2 = (q-1) • S + q • (1 : Mat K d))
    (ht : T^2 = (q-1) • T + q • (1 : Mat K d))
    (h : S*T*S = T*S*T) :
    rat q S b c * rat q T a c * rat q S a b =
      rat q T a b * rat q S a c * rat q T b c := by
  rw [pow_two] at hs ht
  simp only [rat,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,h,hs,ht]
  module

def reg (q : K) (x : I n → K) := ∀ i j, i ≠ j → q * x i ≠ x j

lemma regSwap {q : K} {x : I n → K} (hx : reg q x) (i : Fin n) :
    reg q (x ∘ s i) := fun _ _ e => hx _ _ ((s i).injective.ne e)

def R (q : K) (T : Fin n → Mat K d) (i : Fin n) (x : I n → K) :=
  rat q (T i) (x i.castSucc) (x i.succ)

omit [Field K] in
lemma mulRev (a b : W n) (x : I n → K) :
    (x ∘ a) ∘ b = x ∘ (a*b) := rfl

lemma farR (q : K) (T : Fin n → Mat K d) (i j : Fin n) (e : i.val+1 < j.val)
    (h : T i * T j = T j * T i) (x : I n → K) :
    R q T j (x ∘ s i) * R q T i x = R q T i (x ∘ s j) * R q T j x := by
  have a : i.castSucc ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have b : i.castSucc ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have c : i.succ ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have d' : i.succ ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  simp only [R,s,Function.comp_apply,swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne c d',
    swap_apply_of_ne_of_ne a.symm c.symm,swap_apply_of_ne_of_ne b.symm d'.symm]
  exact comm _ _ _ h.symm _ _ _ _

lemma nearR (q : K) (T : Fin n → Mat K d) (i j : Fin n) (h : i.val+1 = j.val)
    (ht : ∀ i, T i ^ 2 = (q-1) • T i + q • (1 : Mat K d))
    (hb : T i * T j * T i = T j * T i * T j) (x : I n → K) :
    R q T i ((x ∘ s i) ∘ s j) * R q T j (x ∘ s i) * R q T i x =
      R q T j ((x ∘ s j) ∘ s i) * R q T i (x ∘ s j) * R q T j x := by
  have e : i.succ = j.castSucc := Fin.ext h
  have h1 : i.castSucc ≠ j.castSucc := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have h2 : i.castSucc ≠ j.succ := by intro he; have ev := congrArg Fin.val he; simp at ev; omega
  have h3 : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  simp only [R,s,Function.comp_apply,e,swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne h1 h2,swap_apply_of_ne_of_ne h2.symm h3.symm]
  exact braid _ _ _ _ _ _ (ht i) (ht j) hb

lemma family (q : K) (T : Fin n → Mat K d)
    (ht : ∀ i, T i ^ 2 = (q-1) • T i + q • (1 : Mat K d))
    (hc : ∀ i j : Fin n, i.val+1 < j.val → T i*T j = T j*T i)
    (hb : ∀ i j : Fin n, i.val+1 = j.val → T i*T j*T i = T j*T i*T j) :
    ∃ f : W n → (I n → K) → Mat K d, f 1 = (fun _ => 1) ∧
      ∀ w i x, reg q x → f (w*s i) x = f w (x ∘ s i) * R q T i x := by
  classical
  let g (i : Fin n) (a : (I n → K) → Mat K d) (x : I n → K) :=
    if reg q x then a (x ∘ s i) * R q T i x else a x
  suffices h : ∃ f : W n → (I n → K) → Mat K d, f 1 = (fun _ => 1) ∧
      ∀ w i, f (w*s i) = g i (f w) by
    obtain ⟨f,h1,hf⟩ := h
    exact ⟨f,h1,fun w i x hx => by rw [hf]; simp [g,hx]⟩
  apply build
  · intro i a
    funext x
    by_cases hx : reg q x
    · have hr : R q T i (x ∘ s i) * R q T i x = 1 := by
        simp only [R,Function.comp_apply,s,swap_apply_left,swap_apply_right]
        exact sq _ _ _ _ (hx _ _ Fin.castSucc_lt_succ.ne)
          (hx _ _ Fin.castSucc_lt_succ.ne') (ht i)
      simp only [g,ite_eq_left hx,ite_eq_left (regSwap hx i)]
      rw [mul_assoc,hr,mul_one,mulRev,s,swap_mul_self]
      rfl
    · simp [g,hx]
  · intro i j e a
    funext x
    by_cases hx : reg q x
    · simp only [g,ite_eq_left hx,ite_eq_left (regSwap hx i),ite_eq_left (regSwap hx j)]
      rw [mul_assoc,mul_assoc,farR q T i j e (hc i j e),mulRev,mulRev,eqfar e]
    · simp [g,hx]
  · intro i j e a
    funext x
    by_cases hx : reg q x
    · simp only [g,ite_eq_left hx,ite_eq_left (regSwap hx i),ite_eq_left (regSwap hx j),
        ite_eq_left (regSwap (regSwap hx i) j), ite_eq_left (regSwap (regSwap hx j) i)]
      have hev : ((x ∘ s i) ∘ s j) ∘ s i = ((x ∘ s j) ∘ s i) ∘ s j := by
        change x ∘ (s i*s j*s i) = x ∘ (s j*s i*s j)
        rw [eqbraid e]
      rw [hev]
      have f := nearR q T i j e ht (hb i j e) x
      simp only [mul_assoc] at f ⊢
      rw [f]
    · simp [g,hx]

lemma permInd (P : W n → Prop) (one : P 1)
    (mul : ∀ (w : W n) i, P w → P (w*s i)) (w : W n) : P w := by
  induction w using wf.induction with
  | h w ih =>
    by_cases h : w = 1
    · exact h.symm ▸ one
    obtain ⟨i,hi⟩ := des h
    have e := mul _ i (ih _ (dec hi))
    rw [mul_assoc,s,swap_mul_self,mul_one] at e
    exact e

end U05BraidLift

open U05BraidLift

theorem Conjectures.Liuxiv.V1HeckeMatrixIntertwiningCocycle : (∀ (K : Type) [Field K] (n d : ℕ) (q : K) (T : Fin n → Matrix (Fin d) (Fin d) K),
  (∀ i, T i ^ 2 = (q-1) • T i + q • (1 : Matrix (Fin d) (Fin d) K)) →
  (∀ i j : Fin n, i.val + 1 < j.val → T i * T j = T j * T i) →
  (∀ i j : Fin n, i.val + 1 = j.val → T i * T j * T i = T j * T i * T j) →
  let I := Fin (n+1)
  let W := Equiv.Perm I
  let M := Matrix (Fin d) (Fin d) K
  let act := fun (u : W) (x : I → K) => x ∘ u.symm
  let reg := fun x : I → K => ∀ i j, i ≠ j → q * x i ≠ x j
  ∃! A : W → (I → K) → M,
    (∀ u x, ¬reg x → A u x = 0) ∧
    (∀ x, reg x → A 1 x = 1) ∧
    (∀ (i : Fin n) x, reg x →
      let a := x i.castSucc
      let b := x i.succ
      A (Equiv.swap i.castSucc i.succ) x =
        (q*a-b)⁻¹ • ((a-b) • T i + ((q-1)*b) • (1 : M))) ∧
    ∀ u v x, reg x → A (u*v) x = A u (act v x) * A v x) := by
  intro K _ n d q T ht hc hb J G M act good
  classical
  obtain ⟨f,h1,hf⟩ := family q T ht hc hb
  let A : G → (J → K) → M := fun w x => if good x then f w x else 0
  have ok (w : G) (x : J → K) (h : good x) : A w x = f w x := ite_eq_left h
  have base (x : J → K) (h : good x) : A 1 x = 1 := by rw [ok _ _ h,h1]
  have step (w : G) (i : Fin n) (x : J → K) (h : good x) :
      A (w*s i) x = A w (x ∘ s i) * R q T i x := by
    rw [ok _ _ h,hf _ _ _ h,ok _ _ (regSwap (q := q) h i)]
  have gen (i : Fin n) (x : J → K) (h : good x) : A (s i) x = R q T i x := by
    have e := step 1 i x h
    rw [one_mul,base _ (regSwap (q := q) h i),one_mul] at e
    exact e
  refine ⟨A,⟨fun _ _ h => ite_eq_right h,base,gen,?_⟩,?_⟩
  · intro u
    apply permInd (n := n)
    · intro x hx
      rw [mul_one,base x hx,mul_one]
      rfl
    · intro v i ih x hx
      rw [← mul_assoc,step _ _ _ hx,step v i _ hx,ih _ (regSwap (q := q) hx i),mul_assoc]
      rfl
  · rintro B ⟨hz,hb1,hg,hm⟩
    funext w
    apply permInd (n := n) (fun v => B v = A v) _ _ w
    · funext x
      by_cases h : good x
      · rw [base x h,hb1 x h]
      · exact (hz _ _ h).trans (ite_eq_right h).symm
    · intro v i ih
      funext x
      by_cases h : good x
      · rw [hm _ _ x h,ih,step v i _ h]
        have he : B (s i) x = R q T i x := hg i x h
        rw [he]
        rfl
      · exact (hz _ _ h).trans (ite_eq_right h).symm
