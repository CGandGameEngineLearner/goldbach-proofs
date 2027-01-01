import Conjectures.TriangleLogSaving.Gz02.Sweep
import Conjectures.TriangleLogSaving.Gz02.Weights

namespace GZ02
open Finset

def coef (n k : ℕ) (F : ℕ → ℕ → ℤ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if i+j=k then F i j else 0

def prodAt (n k : ℕ) (f g : ℕ → ℤ) := coef n k (fun i j => f i * g j)
def iz (f : ℕ → ℕ) (i : ℕ) := (f i : ℤ)
def preZ (k : ℕ) (f : ℕ → ℤ) (i : ℕ) := if i < k then f i else 0

variable {n m i j k r : ℕ} {z : ℕ → ℕ} {f g : ℕ → ℤ} {F G : ℕ → ℕ → ℤ}

lemma coef_ext (h : ∀ a ≤ n, ∀ b ≤ n, a+b=k → F a b = G a b) :
    coef n k F = coef n k G := by
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  simp only [mem_range] at ha hb
  split
  · next e => exact h a (by omega) b (by omega) e
  · rfl

lemma coef_add (n k) (F G : ℕ → ℕ → ℤ) :
    coef n k F + coef n k G = coef n k (fun a b => F a b + G a b) := by
  unfold coef
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  dsimp
  split <;> simp

lemma coef_sub (n k) (F G : ℕ → ℕ → ℤ) :
    coef n k F - coef n k G = coef n k (fun a b => F a b - G a b) := by
  unfold coef
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  dsimp
  split <;> simp

lemma coef_point (hi : i ≤ n) (hj : j ≤ n) (e : i+j=k) (w : ℤ) :
    coef n k (fun a b => if a=i ∧ b=j then w else 0) = w := by
  unfold coef
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp [e]
    · intro b _ hb; simp [hb]
    · simp [show j<n+1 by omega]
  · intro a _ ha; simp [ha]
  · simp [show i<n+1 by omega]

lemma cv_int (n k : ℕ) (a b : ℕ → ℕ) :
    (cv n n a b k : ℤ) = prodAt n k (iz a) (iz b) := by
  rw [cv_double]
  simp only [prodAt, coef, iz, Nat.cast_sum, apply_ite ((↑) : ℕ → ℤ),
    Int.natCast_mul, Int.natCast_zero]

lemma prodAt_comm (n k : ℕ) (f g : ℕ → ℤ) : prodAt n k f g = prodAt n k g f := by
  unfold prodAt coef
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  dsimp only
  rw [add_comm b a, mul_comm (f b)]

lemma Trace.product (h : Trace n m z) (k : ℕ) :
    prodAt n k (P ∘ z) (Q ∘ z) + prodAt n k (iz (U ∘ z)) (C ∘ z) = 0 := by
  let a := iz (A ∘ z)
  let b := iz (D ∘ z)
  let u := iz (U ∘ z)
  let v := iz (V ∘ z)
  have he : prodAt n k a b = prodAt n k u v := by
    simpa only [cv_int,a,b,u,v] using congrArg (fun d : ℕ => (d : ℤ)) (h.corr k)
  have he' := prodAt_comm n k u a
  calc
    _ = prodAt n k a b - prodAt n k u v + (prodAt n k u a - prodAt n k a u) := by
      unfold prodAt
      rw [coef_add,coef_sub,coef_sub,coef_add]
      apply coef_ext
      intro i _ j _ _
      simp only [a,b,u,v,P,Q,C,iz,Function.comp_apply]
      ring
    _ = 0 := by rw [he, he']; ring

lemma prodAt_zero (h : ∀ a ≤ n, ∀ b ≤ n, a+b=k → f a = 0 ∨ g b = 0) :
    prodAt n k f g = 0 := by
  unfold prodAt
  have eq : coef n k (fun a b => f a*g b) = coef n k (fun _ _ => 0) := by
    apply coef_ext
    intro a ha b hb e
    rcases h a ha b hb e with hz|hz <;> simp [hz]
  rw [eq]
  simp [coef]

lemma prodAt_first (hi : i≤n) (hj : j≤n) (e : i+j=k) (hf : ∀ a<i, f a=0) (hg : ∀ b<j, g b=0) :
    prodAt n k f g = f i*g j := by
  rw [←coef_point hi hj e (f i*g j)]
  apply coef_ext
  intro a ha b hb hab
  split
  · next h => rw [h.1,h.2]
  · next h =>
      by_cases h1 : a<i
      · rw [hf _ h1,zero_mul]
      · rw [hg _ (show b<j by omega),mul_zero]

lemma prodAt_step (hi : i+r≤n) (hj : j+r≤n) (hr : 0<r) (e : i+j+r=k)
    (hf : ∀ a<i, f a=0) (hg : ∀ b<j, g b=0) :
    prodAt n k f g = prodAt n k (preZ (i+r) f) (preZ (j+r) g) +
      f i * g (j+r) + f (i+r) * g j := by
  rw [←coef_point (show i≤n by omega) hj (show i+(j+r)=k by omega) (f i*g (j+r)),
      ←coef_point hi (show j≤n by omega) (show i+r+j=k by omega) (f (i+r)*g j)]
  unfold prodAt
  rw [coef_add,coef_add]
  apply coef_ext
  intro a ha b hb hab
  dsimp only [preZ]
  by_cases ha1 : a<i
  · simp [hf a ha1,ha1.ne,show a≠i+r by omega]
  by_cases hb1 : b<j
  · simp [hg b hb1,hb1.ne,show b≠j+r by omega]
  by_cases ha2 : a=i
  · subst a; subst k; have eb : b=j+r := by omega
    subst b
    simp [hr.ne']
  by_cases hb2 : b=j
  · subst b; subst k; have ea : a=i+r := by omega
    subst a
    simp [hr.ne']
  simp [ha2,hb2, show a<i+r by omega, show b<j+r by omega]

structure Head (n : ℕ) (z : ℕ → ℕ) (i j : ℕ) : Prop where
  start : U (z 0)=1
  posI : 0<i
  posJ : 0<j
  limI : i≤n
  limJ : j≤n
  pi : P (z i) ≠ 0
  qj : Q (z j) ≠ 0
  initP : ∀ a<i, P (z a)=0
  initQ : ∀ a<j, Q (z a)=0

lemma Head.early (d : Head n z i j) (h : Trace n m z) (hk : k≤n) (hk' : k<i+j) :
    C (z k) = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he := h.product k
    have h0 : prodAt n k (P ∘ z) (Q ∘ z) = 0 := by
      apply prodAt_zero
      intro a ha b hb e
      by_cases e' : a<i
      · exact Or.inl (d.initP _ e')
      · exact Or.inr (d.initQ _ (by omega))
    rw [h0, prodAt_first (f:=iz (U ∘ z)) (g:=C ∘ z) (show 0≤n by omega) hk (zero_add k)
      (fun a ha => by omega) (fun b hb => ih b hb (by omega) (by omega))] at he
    simpa [iz,d.start] using he

lemma Head.atC (d : Head n z i j) (h : Trace n m z) :
    i+j≤n ∧ C (z (i+j)) = -(P (z i) * Q (z j)) := by
  have he := h.product (i+j)
  rw [prodAt_first (f:=P ∘ z) (g:=Q ∘ z) d.limI d.limJ rfl d.initP d.initQ] at he
  have hle : i+j ≤ n := by
    by_contra hbad
    rw [prodAt_zero (f:=iz (U ∘ z)) (g:=C ∘ z) (fun a ha b hb _ => Or.inr (d.early h hb (by omega))), add_zero] at he
    exact mul_ne_zero d.pi d.qj he
  rw [prodAt_first (f:=iz (U ∘ z)) (g:=C ∘ z) (show 0≤n by omega) hle (zero_add _)
    (fun a ha => by omega) (fun b hb => d.early h (by omega) hb)] at he
  simp only [Function.comp_apply,iz,d.start,Int.natCast_one,one_mul] at he
  exact ⟨hle, by omega⟩

lemma Trace.C_rev (h : Trace n m z) (hk : k≤n) : C (z (n-k)) = C (z k) := by
  have ht := h.bound _ hk
  rw [h.symm k hk,C,C,A_flip ht,D_flip ht,U_flip ht,V_flip ht]
  ring

lemma Head.half (d : Head n z i j) (h : Trace n m z) : 2*(i+j) ≤ n := by
  obtain ⟨hle,hc⟩ := d.atC h
  by_contra hbad
  have he := d.early h (by omega : n-(i+j)≤n) (by omega)
  rw [h.C_rev hle, hc, neg_eq_zero] at he
  exact mul_ne_zero d.pi d.qj he

lemma Head.ne (d : Head n z i j) (h : Trace n m z) : i ≠ j := by
  rintro rfl
  have h1 := d.pi
  have h2 := d.qj
  have h3 := d.early h d.limI (by have := d.posI; omega)
  have aux (t) (ht : t<16) : P t ≠ 0 → Q t ≠ 0 → C t ≠ 0 := by
    interval_cases t <;> decide
  exact aux _ (h.bound _ d.limI) h1 h2 h3

end GZ02

namespace GZ02

variable {n m i j k r x : ℕ} {z w : ℕ → ℕ} {a b c d u v l : ℕ → ℕ}

lemma Grid.pick (g : Grid n x) (h : Keeps n x z) :
    ∃ w, Keeps n x w ∧ cut x (x-unit n) = pack n (fun k => 2^(w k)) := by
  have hx (k) (hk : k≤n) : 0 < dig x k := by
    by_contra! hz
    have he := h k hk
    simp [Has, Nat.eq_zero_of_le_zero hz] at he
  have ex (k : ℕ) : ∃ t, k ≤ n → Has x k t ∧ cut (dig x k) (dig x k-1) = 2^t := by
    by_cases hk : k ≤ n
    · obtain ⟨t,ht,he⟩ := lowbit_exists (hx k hk)
      exact ⟨t,fun _ => ⟨ht,he⟩⟩
    · exact ⟨0,fun h => False.elim (hk h)⟩
  choose w hw using ex
  refine ⟨w,fun k hk => (hw _ hk).1,?_⟩
  have hb (k) (hk : k≤n) : 2^(w k) < B := by
    rw [←(hw k hk).2]
    exact (cut_le _ _).trans_lt (g.fit _ hk)
  have h1 : x-unit n = pack n (fun k => dig x k-1) := by
    rw [←g.packed,unit_pack]
    rw [g.packed]
    exact (congrArg (fun a => a - pack n (fun _ => 1)) g.packed.symm).trans
      (pack_sub (fun k hk => hx k hk))
  apply dig_ext
  intro i
  rw [dig_cut]
  by_cases hi : i≤n
  · rw [h1,dig_pack (fun k hk => (Nat.sub_le _ _).trans_lt (g.fit k hk)) hi,
      dig_pack hb hi, (hw i hi).2]
  · have hs : dig x i=0 := by
      have hh := dig_large g.fit (by omega : n<i)
      rwa [g.packed] at hh
    rw [hs,dig_large hb (by omega)]
    simp [cut]

lemma Grid.read (g : Grid n x) (h : Keeps n x w)
    (he : cut x (x-unit n) = pack n (fun k => 2^(w k))) (f) (hf : f ≤ 65535) :
    take1 (unit n) (cut x (x-unit n)) f = pack n (col f ∘ w) := by
  have hb (k) (hk : k≤n) : 2^(w k) ≤ 65535 :=
    Nat.le_of_lt_succ (Nat.pow_lt_pow_right (by decide : 1<2) (g.has_bound hk (h k hk)))
  rw [he,take1_pack hb hf]
  apply pack_eq
  intro k hk
  change (if 2^(w k) &&& f = 0 then 0 else 1) = col f (w k)
  rw [Nat.and_comm, Nat.and_two_pow]
  cases hf : f.testBit (w k) <;> simp [col,hf]

def extract (x k : ℕ) := Nat.land 131071 (Nat.shiftRight x (17*k))

lemma extract_eq (x k : ℕ) : extract x k = dig x k := by
  change (2^17-1) &&& (x >>> (17*k)) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, ←powB]
  rfl

lemma extract_diff (hk : k≤n+n) (ha : ∀ j, a j ≤ 484) (hb : ∀ j, b j ≤ 484) :
    (extract (unit (n+n)*1024 + pack (n+n) a - pack (n+n) b) k : ℤ) =
      1024 + (a k : ℤ) - b k := by
  have hle (j : ℕ) : b j ≤ 1024 + a j := by have := hb j; omega
  rw [extract_eq, unit_mul, pack_add, pack_sub (fun j _ => hle j)]
  rw [dig_pack (fun j _ => by have := ha j; unfold B; omega) hk]
  have := hb k
  omega

def slice (k : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i<k then f i else 0

lemma slice_le (k : ℕ) (hf : Bits n a) : Bits n (slice k a) := by
  intro i hi
  unfold slice; split
  · exact hf _ hi
  · decide

lemma clip_pair (n k : ℕ) (a b : ℕ → ℕ) (ha : Bits n a) (hb : Bits n b) :
    pre (pack n a + pack n b) k = pack n (slice k (fun i => a i + b i)) := by
  rw [pack_add]
  apply pre_pack
  intro i hi
  change a i + b i < B
  have := ha i hi
  have := hb i hi
  unfold B; omega

lemma bound_three (hn : n≤120) (ha : Bits n a) (hb : Bits n b) (hc : Bits n c) (hd : Bits n d)
    (hu : Bits n u) (hl : ∀ j≤n, l j≤2) (k : ℕ) :
    cv n n a b k + cv n n c d k + cv n n u l k ≤ 484 := by
  have := cv_le ha hb k
  have := cv_le hc hd k
  have := cv_le hu hl k
  omega

lemma read_three (hn : n≤120) (hk : k ≤ n+n)
    (ha : Bits n a) (hb : Bits n b) (hc : Bits n c) (hd : Bits n d)
    (hu : Bits n u) (hv : ∀ j≤n, v j≤2) (hl : ∀ j≤n, l j≤2) :
    (extract (unit (n+n)*1024 + (pack n a * pack n d + pack n b * pack n c +
      pack n u * pack n l) - (pack n a * pack n c + pack n b * pack n d +
      pack n u * pack n v)) k : ℤ) =
    1024 - prodAt n k (fun j => iz a j - iz b j) (fun j => iz c j - iz d j) -
        prodAt n k (iz u) (fun j => iz v j - iz l j) := by
  simp only [pack_mul, pack_add]
  rw [extract_diff hk (bound_three hn ha hd hb hc hu hl) (bound_three hn ha hc hb hd hu hv)]
  simp only [Int.natCast_add, cv_int]
  have aux : prodAt n k (fun j => iz a j - iz b j) (fun j => iz c j - iz d j) =
      prodAt n k (iz a) (iz c) - prodAt n k (iz a) (iz d) -
      (prodAt n k (iz b) (iz c) - prodAt n k (iz b) (iz d)) := by
    unfold prodAt
    rw [coef_sub,coef_sub,coef_sub]
    apply coef_ext
    intro i _ j _ _
    ring
  have aux' : prodAt n k (iz u) (fun j => iz v j - iz l j) =
      prodAt n k (iz u) (iz v) - prodAt n k (iz u) (iz l) := by
    unfold prodAt
    rw [coef_sub]
    apply coef_ext
    intro i _ j _ _
    exact mul_sub _ _ _
  rw [aux,aux']
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma disc_formula (hn : n≤120) (hk : i+j+r≤n) (g : Grid n x) (hz : Keeps n x w)
    (he : cut x (x-unit n) = pack n (fun k => 2^(w k))) :
    (discrepancy n i j r x : ℤ) =
      1024 - prodAt n (i+j+r) (preZ (i+r) (P ∘ w)) (preZ (j+r) (Q ∘ w)) -
        prodAt n (i+j+r) (preZ r (iz (U ∘ w))) (preZ (i+j+r) (C ∘ w)) := by
  let a := A ∘ w
  let b := D ∘ w
  let u := U ∘ w
  let v := V ∘ w
  have ha : Bits n a := fun _ _ => col_le _ _
  have hb : Bits n b := fun _ _ => col_le _ _
  have hu : Bits n u := fun _ _ => col_le _ _
  have hv : Bits n v := fun _ _ => col_le _ _
  have sum2 {f g : ℕ → ℕ} (hf : Bits n f) (hg : Bits n g) (k) (j) (hj : j≤n) :
      slice k (fun i => f i + g i) j ≤ 2 := by
    unfold slice
    dsimp only
    have := hf j hj; have := hg j hj
    split <;> omega
  have pa : (fun k => iz (slice (i+r) a) k - iz (slice (i+r) u) k) = preZ (i+r) (P ∘ w) := by
    funext k; simp only [iz,slice,preZ,a,u,Function.comp_apply,P]; split <;> simp
  have qb : (fun k => iz (slice (j+r) b) k - iz (slice (j+r) u) k) = preZ (j+r) (Q ∘ w) := by
    funext k; simp only [iz,slice,preZ,b,u,Function.comp_apply,Q]; split <;> simp
  have uu : iz (slice r u) = preZ r (iz (U ∘ w)) := by
    funext k; simp [iz,slice,preZ,u]
  have cc : (fun k => iz (slice (i+j+r) (fun t => a t+b t)) k -
      iz (slice (i+j+r) (fun t => u t+v t)) k) = preZ (i+j+r) (C ∘ w) := by
    funext k; simp only [iz,slice,preZ,a,b,u,v,Function.comp_apply,C]; split <;> simp <;> ring
  have hr := read_three hn (show i+j+r≤n+n by omega) (slice_le (i+r) ha) (slice_le (i+r) hu)
    (slice_le (j+r) hb) (slice_le (j+r) hu) (slice_le r hu)
    (sum2 ha hb (i+j+r)) (sum2 hu hv (i+j+r))
  rw [pa,qb,uu,cc] at hr
  unfold discrepancy
  dsimp only
  have e1 : take1 (unit n) (cut x (Nat.sub x (unit n))) 0xff00 = pack n a :=
    g.read hz he 0xff00 (by decide)
  have e2 : take1 (unit n) (cut x (Nat.sub x (unit n))) 0xf0f0 = pack n b :=
    g.read hz he 0xf0f0 (by decide)
  have e3 : take1 (unit n) (cut x (Nat.sub x (unit n))) 0xcccc = pack n u :=
    g.read hz he 0xcccc (by decide)
  have e4 : take1 (unit n) (cut x (Nat.sub x (unit n))) 0xaaaa = pack n v :=
    g.read hz he 0xaaaa (by decide)
  have e5 : pre (Nat.add (pack n a) (pack n b)) (Nat.add (Nat.add i j) r) =
      pack n (slice (i+j+r) (fun t => a t+b t)) := clip_pair n (i+j+r) a b ha hb
  have e6 : pre (Nat.add (pack n u) (pack n v)) (Nat.add (Nat.add i j) r) =
      pack n (slice (i+j+r) (fun t => u t+v t)) := clip_pair n (i+j+r) u v hu hv
  rw [e1,e2,e3,e4,e5,e6]
  rw [pre_pack ha.fit, pre_pack hb.fit, pre_pack hu.fit, pre_pack hu.fit, pre_pack hu.fit]
  exact hr

end GZ02

namespace GZ02

def Iu (t : ℕ) := (U t : ℤ)
def pval (t : ℕ) := A t + 1 - U t
def qval (t : ℕ) := D t + 1 - U t
def cval (t : ℕ) := A t + D t + 2 - U t - V t

def Knows (n x : ℕ) (z : ℕ → ℕ) (k : ℕ) (F : ℕ → ℤ) :=
  ∀ i<k, i≤n → ∀ t<16, Has x i t → F t = F (z i)

structure Window (n i j r x : ℕ) (z : ℕ → ℕ) : Prop where
  grid : Grid n x
  keeps : Keeps n x z
  up : Knows n x z r Iu
  pp : Knows n x z (i+r) P
  qp : Knows n x z (j+r) Q
  cp : Knows n x z (i+j+r) C

structure Params (n m i j a b e : ℕ) (z : ℕ → ℕ) : Prop where
  tr : Trace n m z
  hd : Head n z i j
  codeP : a = pval (z i)
  codeQ : b = qval (z j)
  codeE : (e : ℤ) = 1-C (z (i+j))

variable {n m i j a b e r x y k t : ℕ} {z w : ℕ → ℕ} {F : ℕ → ℤ}

lemma pval_int (t) : (pval t : ℤ) = 1 + P t := by
  have : U t ≤ 1 := col_le _ _
  unfold pval P
  omega

lemma qval_int (t) : (qval t : ℤ) = 1 + Q t := by
  have : U t ≤ 1 := col_le _ _
  unfold qval Q
  omega

lemma cval_int (t) : (cval t : ℤ) = 2 + C t := by
  have : U t ≤ 1 := col_le _ _
  have : V t ≤ 1 := col_le _ _
  unfold cval C
  omega

lemma pval_le (t) : pval t ≤ 2 := by
  unfold pval; have : A t ≤ 1 := col_le _ _; omega

lemma qval_le (t) : qval t ≤ 2 := by
  unfold qval; have : D t ≤ 1 := col_le _ _; omega

lemma cval_le (t) : cval t ≤ 4 := by
  unfold cval
  have : A t ≤ 1 := col_le _ _
  have : D t ≤ 1 := col_le _ _
  omega

lemma Knows.sub (h : Knows n x z k F) (s : Sub n y x) : Knows n y z k F :=
  fun i hi hin t ht he => h i hi hin t ht (s i hin t ht he)

lemma Knows.equal (h : Knows n x z k F) (hw : Keeps n x w) (gx : Grid n x) (hk : k ≤ n) :
    preZ k (F ∘ w) = preZ k (F ∘ z) := by
  funext i
  unfold preZ
  split
  · next hi =>
    have hin : i≤n := by omega
    exact h i hi hin _ (gx.has_bound hin (hw i hin)) (hw i hin)
  · rfl

lemma Window.reduce (W : Window n i j r x z) (d : Red n z x y) : Window n i j r y z :=
  ⟨d.grid,d.keeps,W.up.sub d.sub,W.pp.sub d.sub,W.qp.sub d.sub,W.cp.sub d.sub⟩

lemma Window.equation (W : Window n i j r x z) (D0 : Params n m i j a b e z)
    (hr : 0 < r) (hn : i+j+r ≤ n) :
    (discrepancy n i j r x : ℤ) = 1024 + C (z (i+j+r)) +
      P (z i) * Q (z (j+r)) + P (z (i+r)) * Q (z j) + U (z r) * C (z (i+j)) := by
  have h := D0.tr
  have d := D0.hd
  obtain ⟨w,hw,he⟩ := W.grid.pick W.keeps
  have hu : preZ r (iz (U ∘ w)) = preZ r (iz (U ∘ z)) :=
    W.up.equal hw W.grid (by omega)
  rw [disc_formula h.small hn W.grid hw he, W.pp.equal hw W.grid (by omega),
    W.qp.equal hw W.grid (by omega), hu, W.cp.equal hw W.grid hn]
  have hh := h.product (i+j+r)
  rw [prodAt_step (f:=P ∘ z) (g:=Q ∘ z) (by omega : i+r≤n) (by omega : j+r≤n)
    hr rfl d.initP d.initQ,
    prodAt_step (f:=iz (U ∘ z)) (g:=C ∘ z) (by omega : 0+r≤n) hn
      hr (by omega) (fun _ h0 => by omega) (fun k hk => d.early h (by omega) hk)] at hh
  simp only [zero_add,Function.comp_apply,iz,d.start,Int.natCast_one,one_mul] at hh
  omega

def upd (d a s : ℕ) :=
  if s=0 then d+a-1 else if s=1 then d else d+(2-a)-1

def upU (d e t : ℕ) := if t=0 then d else d+e-1

lemma upd_eq (d a s : ℕ) (hd : 1 ≤ d) (ha : a≤2) (hs : s≤2) :
    (upd d a s : ℤ) = d - ((a:ℤ)-1)*((s:ℤ)-1) := by
  interval_cases s <;> simp [upd] <;> omega

lemma upd_bound (d a s : ℕ) : d ≤ upd d a s + 1 := by unfold upd; split_ifs <;> omega

lemma upU_eq (d e t : ℕ) (hd : 1 ≤ d) (ht : t ≤ 1) :
    (upU d e t : ℤ) = d + ((e:ℤ)-1)*t := by
  interval_cases t <;> simp [upU] <;> omega

def delta (d a b e u q p : ℕ) :=
  upd (upd (upU d e u) a q) b p

lemma Window.delta_eq (W : Window n i j r x z) (D0 : Params n m i j a b e z)
    (hr : 0 < r) (hn : i+j+r ≤ n) :
    delta (discrepancy n i j r x) a b e (U (z r)) (qval (z (j+r))) (pval (z (i+r))) =
      1022 + cval (z (i+j+r)) := by
  have hd := W.equation D0 hr hn
  have hp (t) : -1 ≤ P t ∧ P t ≤ 1 := by have := pval_int t; have := pval_le t; omega
  have hq (t) : -1 ≤ Q t ∧ Q t ≤ 1 := by have := qval_int t; have := qval_le t; omega
  have hc (t) : -2 ≤ C t ∧ C t ≤ 2 := by have := cval_int t; have := cval_le t; omega
  have h1 : -1 ≤ P (z i)*Q (z (j+r)) := by
    have := hp (z i); have := hq (z (j+r)); nlinarith
  have h2 : -1 ≤ P (z (i+r))*Q (z j) := by
    have := hp (z (i+r)); have := hq (z j); nlinarith
  have h3 : -2 ≤ (U (z r):ℤ)*C (z (i+j)) := by
    have : U (z r) ≤ 1 := col_le _ _
    have := hc (z (i+j)); nlinarith
  have h4 := hc (z (i+j+r))
  let d := discrepancy n i j r x
  have h5 : 6 ≤ d := by dsimp [d]; omega
  have h6 : 5 ≤ upU d e (U (z r)) := by unfold upU; split <;> omega
  have h7 := upd_bound (upU d e (U (z r))) a (qval (z (j+r)))
  have ha := D0.codeP.trans_le (pval_le _)
  have hb := D0.codeQ.trans_le (qval_le _)
  apply Int.ofNat_inj.mp
  change (upd (upd (upU d e (U (z r))) a (qval (z (j+r)))) b (pval (z (i+r))) : ℤ) =
    (↑(1022 + cval (z (i+j+r)) : ℕ) : ℤ)
  rw [upd_eq _ _ _ (by omega) hb (pval_le _), upd_eq _ _ _ (by omega) ha (qval_le _),
    upU_eq _ _ _ (by omega) (col_le _ _), D0.codeP, D0.codeQ,
    pval_int,pval_int,qval_int,qval_int,D0.codeE,Int.natCast_add,cval_int]
  dsimp [d]
  rw [hd]
  ring

end GZ02

namespace GZ02

structure Selects (f g : ℕ) (F : ℕ → ℤ) (d : ℤ) : Prop where
  bound : f<65536
  bound' : g<65536
  twins : Twin f g
  read : ∀ t<16, f.testBit t=true ↔ F t=d

variable {f g a b k i j x y m n r s t : ℕ} {F : ℕ → ℤ} {d : ℤ} {z : ℕ → ℕ}

lemma selU (h : k ≤ 1) : Selects (ud k) (ur k) Iu (k : ℤ) := by
  interval_cases k <;> constructor
    <;> first | decide | (intro t ht; interval_cases t <;> decide)

lemma selP (h : k ≤ 2) : Selects (pd k) (pr k) P ((k : ℤ)-1) := by
  interval_cases k <;> constructor
    <;> first | decide | (intro t ht; interval_cases t <;> decide)

lemma selQ (h : k ≤ 2) : Selects (qd k) (qr k) Q ((k : ℤ)-1) := by
  interval_cases k <;> constructor
    <;> first | decide | (intro t ht; interval_cases t <;> decide)

lemma selC (h : k ≤ 4) : Selects (cd k) (cd k) C ((k : ℤ)-2) := by
  interval_cases k <;> constructor
    <;> first | decide | (intro t ht; interval_cases t <;> decide)

lemma selU_at (t) : Selects (ud (U t)) (ur (U t)) Iu (Iu t) := selU (col_le _ _)
lemma selP_at (t) : Selects (pd (pval t)) (pr (pval t)) P (P t) := by
  simpa only [pval_int, add_sub_cancel_left] using selP (pval_le t)
lemma selQ_at (t) : Selects (qd (qval t)) (qr (qval t)) Q (Q t) := by
  simpa only [qval_int, add_sub_cancel_left] using selQ (qval_le t)
lemma selC_at (t) : Selects (cd (cval t)) (cd (cval t)) C (C t) := by
  simpa only [cval_int, add_sub_cancel_left] using selC (cval_le t)

lemma Selects.can (h : Selects f g F (F (z k))) (w : Trace n m z) (hk : k≤n)
    (kx : Keeps n x z) : valid x k f ≠ 0 :=
  valid_ne (kx k hk) (w.bound _ hk) ((h.read _ (w.bound _ hk)).mpr rfl)

lemma Selects.filter (h : Selects f g F (F (z k))) (w : Trace n m z) (hk : k≤n)
    (gx : Grid n x) (kx : Keeps n x z) : Red n z x (pin n k x f g) where
  grid := gx.clip_ok hk h.bound h.bound' h.twins
  keeps := keep_clip kx w.bound w.symm hk h.bound h.bound' h.twins ((h.read _ (w.bound k hk)).mpr rfl)
  sub i _ t _ e := ((has_land _ _ _ _).mp e).1

lemma Selects.fixed (h : Selects f g F d) (hk : k≤n) (ht : t<16)
    (e : Has (pin n k x f g) k t) : F t=d := by
  have hy := ((has_land _ _ _ _).mp e).2
  exact (h.read t ht).mp (((has_clip hk hk ht h.bound h.bound').mp hy).1 rfl)

lemma Sub.trans (h : Sub n x y) (h' : Sub n y a) : Sub n x a :=
  fun i hi t ht e => h' _ hi _ ht (h _ hi _ ht e)

lemma Knows.more (h : Knows n x z k F) (hk : k≤n) (w : Selects f g F (F (z k))) :
    Knows n (pin n k x f g) z (k+1) F := by
  intro i hi hin t ht e
  by_cases he : i=k
  · subst i; exact w.fixed hk ht e
  · exact h _ (by omega) hin _ ht (((has_land _ _ _ _).mp e).1)

lemma step_imp {go : ℕ → ℕ → Bool} (h : step n k x f g a go = true)
    (hv : valid x k f ≠ 0) : go (pin n k x f g) a = true := by
  have hh : Nat.beq (valid x k f) 0 = false := Bool.eq_false_iff.mpr fun e => hv (Nat.beq_eq.mp e)
  unfold step at h
  rw [hh] at h
  exact h

lemma test_imp {go : ℕ → ℕ → Bool} {u v w l t' w' : ℕ}
    (h : test3 n k x a b (Nat.sub 2 b) u v w l t' w' go = true) (hs : s≤2)
    (hv : valid x k (choose3 s u w t') ≠ 0) :
    go (pin n k x (choose3 s u w t') (choose3 s v l w')) (upd a b s) = true := by
  unfold test3 at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  interval_cases s
  · exact step_imp h.1.1 hv
  · exact step_imp h.1.2 hv
  · exact step_imp h.2 hv

lemma try_imp {go : ℕ → Bool} {u : ℕ}
    (h : tryC n k x a go = true) (he : a=1022+u)
    (hv : valid x k (cd u) ≠ 0) : go (pin n k x (cd u) (cd u)) = true := by
  have hh : Nat.blt a 1022 = false :=
    Bool.eq_false_iff.mpr fun e => (by have := Nat.blt_eq.mp e; omega)
  have hx : Nat.sub a 1022 = u := by change a-1022=u; omega
  have hy : Nat.beq (valid x k (cd u)) 0 = false := Bool.eq_false_iff.mpr fun e => hv (Nat.beq_eq.mp e)
  unfold tryC at h
  rw [hh,hx] at h
  dsimp only at h
  unfold cd at hy
  rw [hy] at h
  exact h

lemma trace_u_imp {go : ℕ → ℕ → Bool} {e : ℕ}
    (h : (step n k x 0x3333 0x5555 a go &&
      step n k x 0xcccc 0xaaaa (Nat.sub (Nat.add a e) 1) go) = true)
    (hs : s≤1) (hv : valid x k (ud s) ≠ 0) :
    go (pin n k x (ud s) (ur s)) (upU a e s) = true := by
  rw [Bool.and_eq_true] at h
  interval_cases s
  · exact step_imp h.1 hv
  · exact step_imp h.2 hv


/-- If the opposite choice has already disappeared, there is no need to cut the mask. -/
lemma Grid.fixed_pin (hx : Grid n x) (hk : k≤n) (hf : f<65536) (hg : g<65536)
    (tw : Twin f g) (ng : NegPair f t) (zt : valid x k t=0) : pin n k x f g = x := by
  have here {i} (hi : Has x k i) : f.testBit i=true := by
    have hit := hx.has_bound hk hi
    by_contra bad
    have bit : t.testBit i = true := by simp [ng _ hit,Bool.eq_false_iff.mpr bad]
    exact valid_ne hi hit bit zt
  apply dig_ext
  intro i
  by_cases hi : i ≤ n
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    change Has (Nat.land x (clip n k f g)) i j ↔ Has x i j
    rw [has_land]
    refine and_iff_left_of_imp ?_
    intro e
    have hj := hx.has_bound hi e
    rw [has_clip hk hi hj hf hg]
    constructor
    · rintro rfl
      exact here e
    · rintro rfl
      have h := (hx.has_flip hi hj).mp e
      rw [Nat.sub_sub_self hk] at h
      rw [tw.rev _ hj]
      exact here h
  · have he := dig_large hx.fit (show n<i by omega)
    rw [hx.packed] at he
    unfold pin
    rw [dig_land,he]
    exact Nat.zero_and _

lemma valid_sub (h : valid x k t=0) (hf : Nat.land t f=f) : valid x k f=0 := by
  unfold valid at *
  change t &&& f=f at hf
  have e := congrArg (fun j => j &&& f) h
  change ((Nat.shiftRight x (Nat.mul k 17) &&& t) &&& f) = (0 &&& f) at e
  rw [Nat.and_assoc,hf,Nat.zero_and] at e
  exact e

lemma trace_u_direct {go : ℕ → ℕ → Bool} {e : ℕ} (gx : Grid n x) (hk : k≤n)
    (h : (bif Nat.beq (valid x k 0xcccc) 0 then go x a else
      step n k x 0x3333 0x5555 a go &&
      step n k x 0xcccc 0xaaaa (Nat.sub (Nat.add a e) 1) go) = true)
    (hs : s≤1) (hv : valid x k (ud s) ≠ 0) :
    go (pin n k x (ud s) (ur s)) (upU a e s) = true := by
  cases ht : Nat.beq (valid x k 0xcccc) 0 with
  | false => rw [ht] at h; exact trace_u_imp h hs hv
  | true =>
    rw [ht] at h
    have hz := Nat.beq_eq.mp ht
    interval_cases s
    · change go (pin n k x 0x3333 0x5555) a = true
      rw [gx.fixed_pin hk (by decide) (by decide) twinNU
        (show NegPair 0x3333 0xcccc by intro i hi; interval_cases i <;> decide) hz]
      exact h
    · exact False.elim (hv hz)

lemma test_direct {go : ℕ → ℕ → Bool} {u v w l t' w' : ℕ} (gx : Grid n x) (hk : k≤n)
    (h : (bif Nat.beq (valid x k t) 0 then go x a else
      test3 n k x a b (Nat.sub 2 b) u v w l t' w' go) = true) (hs : s≤2)
    (hv : valid x k (choose3 s u w t') ≠ 0)
    (hw : w<65536) (hl : l<65536) (tw : Twin w l) (ng : NegPair w t)
    (hu : Nat.land t u=u) (ht' : Nat.land t t'=t') :
    go (pin n k x (choose3 s u w t') (choose3 s v l w')) (upd a b s) = true := by
  cases ht : Nat.beq (valid x k t) 0 with
  | false => rw [ht] at h; exact test_imp h hs hv
  | true =>
    rw [ht] at h
    have hz := Nat.beq_eq.mp ht
    interval_cases s
    · exact False.elim (hv (valid_sub hz hu))
    · change go (pin n k x w l) a = true
      rw [gx.fixed_pin hk hw hl tw ng hz]
      exact h
    · exact False.elim (hv (valid_sub hz ht'))

lemma Window.successor {e : ℕ} (W : Window n i j r x z) (D0 : Params n m i j a b e z)
    (hr : 0<r) (hn : i+j+r≤n) :
    ∃ y, Window n i j (r+1) y z ∧
       ∀ code (go : ℕ → Bool), bump code n m i j a b e r x go = true → go y = true := by
  have tr := D0.tr
  let xu := fastSieve n m x
  let xq := pin n r xu (ud (U (z r))) (ur (U (z r)))
  let xp := pin n (j+r) xq (qd (qval (z (j+r)))) (qr (qval (z (j+r))))
  let xc := pin n (i+r) xp (pd (pval (z (i+r)))) (pr (pval (z (i+r))))
  let y := pin n (i+j+r) xc (cd (cval (z (i+j+r)))) (cd (cval (z (i+j+r))))
  have Wu : Window n i j r xu z := W.reduce (fastSieve_ok tr W.grid W.keeps)
  have su := selU_at (z r)
  have sq := selQ_at (z (j+r))
  have sp := selP_at (z (i+r))
  have sc := selC_at (z (i+j+r))
  have lr : r≤n := by omega
  have lq : j+r≤n := by omega
  have lp : i+r≤n := by omega
  have Rq : Red n z xu xq := su.filter tr lr Wu.grid Wu.keeps
  have Rp : Red n z xq xp := sq.filter tr lq Rq.grid Rq.keeps
  have Rc : Red n z xp xc := sp.filter tr lp Rp.grid Rp.keeps
  have Ry : Red n z xc y := sc.filter tr hn Rc.grid Rc.keeps
  refine ⟨y,⟨Ry.grid,Ry.keeps,?_,?_,?_,?_⟩,?_⟩
  · exact (Wu.up.more lr su).sub ((Ry.sub.trans Rc.sub).trans Rp.sub)
  · exact ((Wu.pp.sub (Rp.sub.trans Rq.sub)).more lp sp).sub Ry.sub
  · exact ((Wu.qp.sub Rq.sub).more lq sq).sub (Ry.sub.trans Rc.sub)
  · exact (Wu.cp.sub ((Rc.sub.trans Rp.sub).trans Rq.sub)).more hn sc
  · intro code go hg
    have hx : Nat.beq xu 0 = false := Bool.eq_false_iff.mpr fun h => Wu.keeps.ne (Nat.beq_eq.mp h)
    change (Nat.beq xu 0 || Cuts.probe n m xu code || expand n i j a b e r xu go)=true at hg
    rw [hx,Cuts.probe_false tr Wu.grid Wu.keeps code] at hg
    change expand n i j a b e r xu go = true at hg
    rw [expand_eq] at hg
    unfold expandSpec at hg
    dsimp only at hg
    let cg := tryC n (i+j+r) (go:=go)
    let pg (x v : ℕ) := bif Nat.beq (valid x (i+r) 0x33cc) 0 then cg x v else
      test3 n (i+r) x v b (2-b) 0xcc 0xa0a 0xcc33 0xa5a5 0x3300 0x5050 cg
    let qg (x v : ℕ) := bif Nat.beq (valid x (j+r) 0x3c3c) 0 then pg x v else
      test3 n (j+r) x v a (2-a) 0xc0c 0xaa 0xc3c3 0xaa55 0x3030 0x5500 pg
    have hq := trace_u_direct (go:=qg) (a:=discrepancy n i j r xu) (e:=e) Wu.grid lr hg (show U (z r) ≤ 1 from col_le _ _) (su.can tr lr Wu.keeps)
    have hp := test_direct (go:=pg) (b:=a) (t:=0x3c3c)
      (u:=0xc0c) (v:=0xaa) (w:=0xc3c3) (l:=0xaa55) (t':=0x3030) (w':=0x5500)
      Rq.grid lq hq (qval_le (z (j+r))) (sq.can tr lq Rq.keeps)
      (by decide) (by decide) (selQ (k:=1) (by decide)).twins
      (by intro t ht; interval_cases t <;> decide) (by decide) (by decide)
    have hc := test_direct (go:=cg) (b:=b) (t:=0x33cc)
      (u:=0xcc) (v:=0xa0a) (w:=0xcc33) (l:=0xa5a5) (t':=0x3300) (w':=0x5050)
      Rp.grid lp hp (pval_le (z (i+r))) (sp.can tr lp Rp.keeps)
      (by decide) (by decide) (selP (k:=1) (by decide)).twins
      (by intro t ht; interval_cases t <;> decide) (by decide) (by decide)
    exact try_imp hc (Wu.delta_eq D0 hr hn) (sc.can tr hn Rc.keeps)

end GZ02

namespace GZ02

variable {n m i j a b e r x y : ℕ} {z : ℕ → ℕ}

lemma width_pos (r : ℕ) : 0 < width r := by
  change 0 < 1 <<< (5*(121-r))
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.two_pow_pos _

lemma width_step (hr : r ≤ 120) : width r = 32 * width (r+1) := by
  change 1 <<< (5*(121-r)) = 32 * (1 <<< (5*(121-(r+1))))
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    show 5*(121-r)=5+5*(121-(r+1)) by omega,pow_add]
  rfl

lemma ord3_le (x k f g : ℕ) : ord3 x k f g ≤ 2 := by
  unfold ord3
  cases Nat.beq (valid x k f) 0 <;> cases Nat.beq (valid x k g) 0 <;> decide

lemma tag_le (i j r x : ℕ) : tag i j r x < 32 := by
  have h := ord3_le x (j+r) 0xc0c 0xc3c3
  have h' := ord3_le x (i+r) 0xcc 0xcc33
  change (bif Nat.beq (valid x r 0x3333) 0 then 9 else 0) +
    3 * ord3 x (j+r) 0xc0c 0xc3c3 + ord3 x (i+r) 0xcc 0xcc33 < 32
  cases Nat.beq (valid x r 0x3333) 0 <;> simp <;> omega

lemma off_lt (hr : r ≤ 120) (x t : ℕ) (ht : t < width (r+1)) :
    off i j r x + t < width r := by
  rw [width_step hr]
  change (tag i j r x)*width (r+1) + t < _
  calc
    _ < (tag i j r x)*width (r+1) + width (r+1) := Nat.add_lt_add_left ht _
    _ = (tag i j r x + 1)*width (r+1) := by rw [Nat.succ_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (tag_le _ _ _ _)

lemma Window.path (W : Window n i j r x z) (h : Params n m i j a b e z)
    (hr : 0 < r) {d : ℕ} (hd : i+j+r+d ≤ n+1) :
    ∃ idx < width r,
      (∀ code, full code n m i j a b e d r x = true → False) ∧
      ∀ code lo hi : ℕ, lo ≤ idx → idx < hi → visit code n m i j a b e d r x lo hi = true → False := by
  induction d generalizing r x with
  | zero => exact ⟨0,width_pos _,by simp [full],by simp [visit]⟩
  | succ d ih =>
    obtain ⟨y,Wy,hy⟩ := W.successor h hr (by omega)
    obtain ⟨idx,hidx,fullBad,cutBad⟩ := ih Wy (by omega) (by omega)
    have hw := off_lt (i:=i) (j:=j) (r:=r) (by have := h.tr.small; omega) y idx hidx
    have bad : ∀ code, full code n m i j a b e (d+1) r x = true → False := by
      intro code hh; rw [full] at hh
      exact fullBad code (hy code _ hh)
    refine ⟨off i j r y + idx,hw,bad,?_⟩
    intro code lo hi hlo hhi hv
    have q1 : Nat.beq hi 0 = false := Bool.eq_false_iff.mpr fun e => by
      have := Nat.beq_eq.mp e; omega
    have q2 : Nat.ble (width r) lo = false := Bool.eq_false_iff.mpr fun e => by
      have := Nat.ble_eq.mp e; omega
    rw [visit,q1,q2] at hv
    cases he : Nat.beq lo 0 && Nat.ble (width r) hi with
    | true =>
      rw [he] at hv
      exact bad code hv
    | false =>
      rw [he] at hv
      have hm := hy code (fun z => visit code n m i j a b e d (r+1) z (lo-off i j r z) (hi-off i j r z)) hv
      exact cutBad code (lo-off i j r y) (hi-off i j r y) (by omega) (by omega) hm

end GZ02
