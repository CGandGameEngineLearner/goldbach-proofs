import Mathlib
import Conjectures.Collatz.CensusDoubleCorrection

open Finset
namespace LingzeBox

/- For each slope look at the image of a small square. Off the diagonal, the gcd divides the side length. Translate a collision to pack D/t copies into the slope set. -/
variable {D : ℕ} [NeZero D]

def box (t : ℕ) := range t ×ˢ range t
def pr (s : ZMod D) (p : ℕ × ℕ) := s * p.1 + p.2
def img (s : ZMod D) (t : ℕ) := (box t).image (pr s)
def E (s : ZMod D) (t : ℕ) : ℕ :=
  ∑ p ∈ box t, ∑ q ∈ box t, if pr s q = pr s p then 1 else 0

lemma smallCast {i j : ℕ} (hi : i < D) (hj : j < D)
    (e : (i : ZMod D) = j) : i = j := by
  simpa [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using congrArg ZMod.val e

lemma shiftC {i j t : ℕ} (ht : t ∣ D) (hd : ∃ r, D=3^r)
    (h : j < i) (hi : i < t) : ∃ c : ZMod D, c*(i-j)=t := by
  have g : Nat.gcd (i-j) D ∣ t := by
    obtain ⟨r,hr⟩ := hd
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show Nat.gcd (i-j) D ∣ 3^r by rw [←hr];exact Nat.gcd_dvd_right _ _)
    obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show t ∣ 3^r by rwa [←hr])
    have hg := Nat.le_of_dvd (show 0 < i-j by omega) (Nat.gcd_dvd_left (i-j) D)
    rw [ha,hb]
    exact pow_dvd_pow _ (by
      by_contra! ho
      have := Nat.pow_lt_pow_right (by decide : 1 < 3) ho
      omega)
  obtain ⟨n,hn⟩ := g
  refine ⟨(Nat.gcdA (i-j) D : ZMod D)*n, ?_⟩
  have e := congrArg (fun x : ℤ => (x : ZMod D)) (Nat.gcd_eq_gcd_ab (i-j) D)
  simp only [Int.cast_natCast,Int.cast_sub,Int.cast_add,Int.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
    Nat.cast_sub h.le] at e
  rw [hn,Nat.cast_mul,e]
  ring

lemma shiftC' {i j t : ℕ} (ht : t ∣ D) (hd : ∃ r, D=3^r)
    (h : i ≠ j) (hi : i < t) (hj : j < t) : ∃ c : ZMod D, c*(i-j)=t := by
  rcases lt_or_gt_of_ne h with hh|hh
  · obtain ⟨c,hc⟩ := shiftC ht hd hh hj
    exact ⟨-c,by rw [neg_mul,← mul_neg,neg_sub,hc]⟩
  exact shiftC ht hd hh hi

lemma collisions {t i j a : ℕ} (ht : t ∣ D) (hd : ∃ r, D=3^r)
    (hi : i < t) (hj : j < t) (h : i ≠ j) :
    ∑ s : ZMod D, ∑ b ∈ range t, (if pr s (j,b) = pr s (i,a) then 1 else 0 : ℕ) ≤ t := by
  obtain ⟨c,hc⟩ := shiftC' ht hd h hi hj
  let X := (univ ×ˢ range t).filter fun z : ZMod D × ℕ => pr z.1 (j,z.2) = pr z.1 (i,a)
  have card : X.card ≤ t := by
    let f := fun z : (ZMod D × ℕ) × ℕ => z.1.1 + c * z.2
    have hin : Set.InjOn f ↑(X ×ˢ range (D/t)) := by
      rintro ⟨⟨s,b⟩,k⟩ hx ⟨⟨u,d⟩,w⟩ hy he
      have h1 : b<t ∧ s*j+b = s*i+a ∧ k<D/t :=
        ⟨mem_range.mp (mem_product.mp (mem_filter.mp (mem_product.mp hx).1).1).2,
          (mem_filter.mp (mem_product.mp hx).1).2,mem_range.mp (mem_product.mp hx).2⟩
      have h2 : d<t ∧ u*j+d = u*i+a ∧ w<D/t :=
        ⟨mem_range.mp (mem_product.mp (mem_filter.mp (mem_product.mp hy).1).1).2,
          (mem_filter.mp (mem_product.mp hy).1).2,mem_range.mp (mem_product.mp hy).2⟩
      change s + c*k = u + c*w at he
      have bd (b k : ℕ) (hb : b < t) (hk : k < D/t) : b+t*k < D := by
        have z := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hk)
        rw [Nat.mul_succ,Nat.mul_div_cancel' ht] at z
        omega
      have e : b+t*k = d+t*w := by
        apply smallCast (bd b k h1.1 h1.2.2) (bd d w h2.1 h2.2.2)
        push_cast
        rw [←hc]
        linear_combination (h1.2.1) - (h2.2.1) + ((i:ZMod D)-j)*he
      have kw : k = w := by
        rcases lt_trichotomy k w with q|q|q
        · have z := Nat.mul_le_mul_left t (Nat.succ_le_of_lt q)
          rw [Nat.mul_succ] at z; omega
        · exact q
        · have z := Nat.mul_le_mul_left t (Nat.succ_le_of_lt q)
          rw [Nat.mul_succ] at z; omega
      subst w
      have su := add_right_cancel he
      simp [su,show b=d by omega]
    have le := card_le_card_of_injOn (t:=univ) f (fun _ _ => mem_univ _) hin
    rw [card_product,card_range,card_univ,ZMod.card] at le
    have e := Nat.mul_div_cancel' ht
    have p : 0 < D/t := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) ht) (by omega)
    exact Nat.le_of_mul_le_mul_right (le.trans_eq e.symm) p
  convert card using 1
  rw [show X.card = ∑ z ∈ X, 1 by simp]
  unfold X
  rw [sum_filter,sum_product]

/- Count ordered coincidences in two ways. -/
lemma energy_lb (s : ZMod D) (t : ℕ) :
    t^4 ≤ (img s t).card * E s t := by
  let f := fun x => ((box t).filter (fun p => pr s p = x)).card
  have h1 : ∑ x ∈ img s t, f x = t*t := by
    unfold img
    rw [sum_image' (fun _ => (1:ℕ)) (by intro i _; simp [f])]
    simp [box]
  have h2 : ∑ x ∈ img s t, f x ^ 2 = E s t := by
    unfold img E
    rw [sum_image' (fun i => f (pr s i)) ?_]
    · simp [sum_boole,f]
    · intro i _
      rw [sum_congr (s₂:=((box t).filter (fun p => pr s p = pr s i)))
        (g:=fun _ => f (pr s i)) rfl (by intro j hj;rw [(mem_filter.mp hj).2])]
      simp [f,sq]
  have c := sum_mul_sq_le_sq_mul_sq (img s t) (fun _ => 1) f
  simpa [h1,h2,show (t*t)^2=t^4 by ring] using c

lemma energy_ub {t : ℕ} (ht : t ∣ D) (hd : ∃ r, D=3^r) :
    ∑ s : ZMod D, E s t ≤ t^2*(t^2+D) := by
  have le := Nat.le_of_dvd (NeZero.pos D) ht
  have aux (i a : ℕ) (hi : i < t) (ha : a < t) :
      ∑ s : ZMod D, ∑ q ∈ box t, (if pr s q = pr s (i,a) then 1 else 0 : ℕ) ≤ t^2+D := by
    simp only [box,sum_product]
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ range t, (t + if j=i then D else 0) := by
        refine sum_le_sum fun j hj => ?_
        by_cases h : j = i
        · subst j
          have e (s : ZMod D) : ∑ b ∈ range t,
              (if pr s (i,b) = pr s (i,a) then 1 else 0 : ℕ) = 1 := by
            rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
            · simp
            · intro b hb hb'
              exact ite_eq_right fun g => hb' (smallCast ((mem_range.mp hb).trans_le le)
                (ha.trans_le le) (add_left_cancel g))
          simp [e,ZMod.card]
        · exact (collisions ht hd hi (mem_range.mp hj) (Ne.symm h)).trans (by omega)
      _ = _ := by simp [sum_add_distrib,hi,sq]
  unfold E
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ box t, (t^2+D) := by
      refine sum_le_sum fun ⟨i,a⟩ hi => ?_
      simp [box] at hi
      exact aux i a hi.1 hi.2
    _ = _ := by simp [box,sq]

/- Double density on some scale forces coverage by differences. Charge the square of the scale to the deficient levels. -/
def waste (s : ZMod D) (t : ℕ) :=
  if D < 2*(img s t).card then 0 else t^2

lemma total_waste {t : ℕ} (ht : t ∣ D) (hd : ∃ r, D=3^r) :
    ∑ s : ZMod D, waste s t ≤ D^2 := by
  have row (s : ZMod D) : t^4 + t^2 * waste s t ≤ D * E s t := by
    have a := energy_lb s t
    have h := (card_le_univ (img s t)).trans_eq (ZMod.card D)
    unfold waste
    split
    · simpa using a.trans (Nat.mul_le_mul_right _ h)
    · next hn =>
      have g := Nat.mul_le_mul_right (E s t) (le_of_not_gt hn)
      nlinarith
  have tpos := Nat.pos_of_dvd_of_pos ht (NeZero.pos D)
  have h := sum_le_sum (s:=univ) fun s _ => row s
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,← mul_sum,← mul_sum] at h
  have g := h.trans (Nat.mul_le_mul_left _ (energy_ub ht hd))
  apply Nat.le_of_mul_le_mul_left _ (show 0<t^2 by positivity)
  nlinarith only [g]

def size (s : ZMod D) : ℕ → ℕ
  | 0 => 1
  | n+1 => if D < 2*(img s (3^n)).card then size s n else 3^(n+1)

lemma size_prop (s : ZMod D) (n : ℕ) :
    0 < size s n ∧ size s n ≤ 3^n ∧ (size s n = 3^n ∨ D < 2*(img s (size s n)).card) := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [size]
    split
    · next h =>
      refine ⟨ih.1,ih.2.1.trans (Nat.pow_le_pow_right (by decide) (by omega)), Or.inr ?_⟩
      exact ih.2.2.elim (fun e => by rw [e]; exact h) id
    · exact ⟨by positivity,le_rfl,Or.inl rfl⟩

lemma sum_size {r n : ℕ} (hd : D=3^r) (hn : n ≤ r) :
    ∑ s : ZMod D, (size s n)^2 ≤ D + n*9*D^2 := by
  induction n with
  | zero => simp [size,ZMod.card]
  | succ n ih =>
    have hw := total_waste (show 3^n ∣ D by rw [hd]; exact pow_dvd_pow _ (by omega)) ⟨r,hd⟩
    calc
      _ ≤ ∑ s : ZMod D, ((size s n)^2 + 9*waste s (3^n)) := by
        refine sum_le_sum fun s _ => ?_
        rw [size,waste]
        split
        · simp
        · rw [pow_succ 3 n];nlinarith
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum]
        nlinarith only [ih (by omega),hw]

lemma covers {r : ℕ} (hd : D=3^r) (s z : ZMod D) :
    ∃ p ∈ box (2*size s r), pr s p = z := by
  let t := size s r
  rcases (size_prop s r).2.2 with eq|more
  · refine ⟨(0,z.val),?_,by simp [pr]⟩
    simp [box, eq, ←hd]
    have := z.val_lt
    omega
  · let A := img s t
    let c : ZMod D := s*t+t-z
    let B := A.image fun x => x+c
    have be : B.card = A.card := card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have hn : (A ∩ B).Nonempty := by
      apply card_pos.mp
      have e := card_union_add_card_inter A B
      have u := (card_le_univ (A ∪ B)).trans_eq (ZMod.card D)
      change D < 2*A.card at more
      omega
    obtain ⟨x,hx⟩ := hn
    obtain ⟨hy,hz⟩ := mem_inter.mp hx
    obtain ⟨⟨i,j⟩, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨y,yA,h⟩ := mem_image.mp hz
    obtain ⟨⟨a,b⟩, hq, rfl⟩ := mem_image.mp yA
    simp only [box,mem_product,mem_range] at hp hq
    refine ⟨(a+t-i,b+t-j),?_,?_⟩
    · change _ ∈ box (2*t)
      simp [box];omega
    · simp only [pr,Nat.cast_sub (show i≤a+t by omega),Nat.cast_sub (show j≤b+t by omega),
        Nat.cast_add]
      simp only [pr,c] at h
      linear_combination h

/- The two free coordinates will be the gap between odd steps and the first position. Translate into padded triangles. -/
def tri (m : ℕ) := (box m).filter (fun p => p.1+p.2+1 < m)
lemma mem_tri {m : ℕ} {p : ℕ × ℕ} : p ∈ tri m ↔ p.1+p.2+1 < m := by
  simp [tri,box];omega

lemma sum_tri (m : ℕ) (f : ℕ × ℕ → ℕ) :
    ∑ p ∈ tri m, f p = ∑ i ∈ range m, ∑ j ∈ range (m-(i+1)), f (i,j) := by
  unfold tri box
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter]
  congr 1
  ext j
  simp
  omega

lemma card_tri (m : ℕ) : (tri m).card = m.choose 2 := by
  have h := sum_tri m (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at h
  rw [h]
  clear h
  trans ∑ i ∈ range m, i
  · rw [←sum_range_reflect (fun i => i) m]
    exact sum_congr rfl (fun i _ => by omega)
  · induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.choose_succ_succ];simp [add_comm]

def slice (s z : ZMod D) (m : ℕ) := (tri m).filter fun p => pr s p=z

lemma pr_add (s : ZMod D) (p q : ℕ × ℕ) : pr s (p+q) = pr s p + pr s q := by
  simp [pr]
  ring

lemma slices {r : ℕ} (hd : D=3^r) (s z : ZMod D) (m : ℕ) :
    (m-4*size s r).choose 2 ≤ D*(slice s z m).card ∧
    D*(slice s z m).card ≤ (m+4*size s r).choose 2 := by
  choose f hf hg using covers hd s
  have bound (x : ZMod D) : (f x).1+(f x).2 ≤ 4*size s r := by
    have h := hf x
    simp [box] at h
    omega
  have hh : D*(slice s z m).card = ((univ : Finset (ZMod D)) ×ˢ slice s z m).card := by
    rw [card_product,card_univ,ZMod.card]
  rw [←card_tri,←card_tri,hh]
  constructor
  · let u := fun p => z - pr s p
    refine card_le_card_of_injOn (fun p => (u p,p+f (u p))) ?_ ?_
    · intro p hp
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_tri.mpr ?_,?_⟩⟩
      · have a := mem_tri.mp hp
        have b := bound (u p)
        simp only [Prod.fst_add,Prod.snd_add]
        omega
      · rw [pr_add,hg];unfold u; ring
    · intro p hp q hq h
      obtain ⟨e1,e2⟩ := Prod.mk.inj h
      rw [e1] at e2
      exact add_right_cancel e2
  · refine card_le_card_of_injOn (fun q => q.2+f q.1) ?_ ?_
    · rintro ⟨x,p⟩ hp
      have a := mem_tri.mp (mem_filter.mp (mem_product.mp hp).2).1
      have b := bound x
      apply mem_tri.mpr
      simp only [Prod.fst_add,Prod.snd_add] at *
      omega
    · rintro ⟨x,p⟩ hp ⟨y,q⟩ hq h
      change p+f x=q+f y at h
      have a : pr s p=z := (mem_filter.mp (mem_product.mp hp).2).2
      have b : pr s q=z := (mem_filter.mp (mem_product.mp hq).2).2
      have e := congrArg (pr s) h
      rw [pr_add,pr_add,hg,hg,a,b] at e
      obtain rfl := add_left_cancel e
      obtain rfl := add_right_cancel h
      rfl

/- Bound the mean and second moment of the padding, allowing up to nine occurrences of a slope. -/
noncomputable def len (q : ℕ) :=
  ⌈4 * (2 + Real.log (q : ℝ)) * Real.rpow (q : ℝ) ((3:ℝ)/4)⌉₊

lemma budget {H r : ℕ} (hd : D=3^r) (hp : 0 < H) (h : D ≤ 2*H) :
    H*(D+r*9*D^2) ≤ (len (H*D))^2 := by
  let q := H*D
  have hp' := NeZero.pos D
  have hl : (r:ℝ) ≤ Real.log (q:ℝ) := by
    have e : (3:ℝ)^r ≤ q := by
      exact_mod_cast (show 3^r ≤ q by rw [←hd];exact Nat.le_mul_of_pos_left _ hp)
    refine le_trans ?_ (Real.log_le_log (by positivity) e)
    rw [Real.log_pow]
    nlinarith [Real.log_three_gt_d9, Nat.cast_nonneg (α:=ℝ) r]
  have hq : (0:ℝ) ≤ q := by positivity
  let v := (q:ℝ)^((3:ℝ)/4)
  have hv : 0 ≤ v := Real.rpow_nonneg hq _
  have h2 : (H:ℝ)*D^2 ≤ 2*v^2 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow 2, ←pow_mul v]
    have e : v^4 = (q:ℝ)^3 := by
      unfold v
      rw [←Real.rpow_mul_natCast hq]
      norm_num
    rw [show 2*2=4 by rfl,e]
    exact_mod_cast (show (H*D^2)^2 ≤ 2^2*q^3 by
      unfold q
      nlinarith only [Nat.mul_le_mul_left (H^2 * D^3) (show D ≤ 4*H by omega)])
  have h3 : 4*(2+(r:ℝ))*v ≤ len q := by
    refine le_trans ?_ (Nat.le_ceil _)
    exact mul_le_mul_of_nonneg_right (by linarith) hv
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  have ht : (1:ℝ) ≤ D := by exact_mod_cast hp'
  calc
    _ ≤ (1+(r:ℝ)*9)*(H*D^2) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (show 0 ≤ (D:ℝ)^2-D by nlinarith)]
    _ ≤ (1+(r:ℝ)*9)*(2*v^2) := by gcongr
    _ ≤ (4*(2+(r:ℝ))*v)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (1+(r:ℝ)*9)*2 ≤ (4*(2+(r:ℝ)))^2 by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
        (sq_nonneg v)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 2

lemma mean {H r : ℕ} (hd : D=3^r) (hp : 0 < H) (h : D ≤ 2*H)
    (s : ℕ → ZMod D) (few : ∀ u, ((range H).filter fun i => s i=u).card ≤ 9) :
    let L := min (H*D) (len (H*D))
    (∑ i ∈ range H, size (s i) r) ≤ 3*L ∧
    H*(∑ i ∈ range H, size (s i) r ^ 2) ≤ (3*L)^2 := by
  intro L
  have ub : H*(∑ i ∈ range H, size (s i) r ^ 2) ≤ (3*L)^2 := by
    unfold L
    rcases min_choice (H*D) (len (H*D)) with e|e <;> rw [e]
    · calc
        _ ≤ H*(∑ _ ∈ range H, D^2) := by
          apply Nat.mul_le_mul_left
          exact sum_le_sum fun i _ => Nat.pow_le_pow_left ((size_prop (s i) r).2.1.trans_eq hd.symm) 2
        _ ≤ _ := by simp [smul_eq_mul];nlinarith [Nat.zero_le (H^2*D^2)]
    · have f := sum_fiberwise_of_maps_to (s:=range H) (t:=univ) (g:=s)
        (fun _ _ => mem_univ _) (fun i => size (s i) r ^ 2)
      rw [←f]
      calc
        _ ≤ H*(∑ u : ZMod D, 9*(size u r)^2) := by
          apply Nat.mul_le_mul_left
          refine sum_le_sum fun u _ => ?_
          rw [sum_congr (s₂:=(range H).filter fun i => s i=u) (g:=fun _ => size u r ^ 2)
            rfl (by intro i hi;rw [(mem_filter.mp hi).2]),sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (few _)
        _ ≤ _ := by
          rw [←mul_sum]
          nlinarith only [Nat.mul_le_mul_left H (sum_size hd (le_refl r)),budget hd hp h]
  refine ⟨?_,ub⟩
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Nat.zero_le _)
  have cs := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => 1) (fun i => size (s i) r)
  simp at cs
  exact cs.trans ub

/- Reassemble the short triangles, keeping the leading coefficient exactly. -/
lemma twice (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

lemma stack_aux {H L m : ℕ} (hp : 0 < H) (t A : ℕ → ℕ)
    (ht : ∀ i, 0 < t i)
    (hm : (∑ i ∈ range H, t i) ≤ 3*L)
    (hv : H*(∑ i ∈ range H, t i ^ 2) ≤ (3*L)^2)
    (est : ∀ i ∈ range H, (m/H-4*t i).choose 2 ≤ D*A i ∧
                       D*A i ≤ (m/H+2+4*t i).choose 2) :
    (m-40*L).choose 2 ≤ H*D*(∑ i ∈ range H, A i) ∧
      H*D*(∑ i ∈ range H, A i) ≤ (m+40*L).choose 2 := by
  have lpos : 0 < L := by
    have he := sum_pos (s:=range H) (f:=t) (fun i _ => ht i) (nonempty_range_iff.mpr hp.ne')
    omega
  have mm := Nat.mod_add_div m H
  have mf := Nat.mod_lt m hp
  constructor
  · by_cases h : m < 40*L
    · rw [Nat.sub_eq_zero_of_le h.le];simp
    have row (i : ℕ) (hi : i ∈ range H) :
        m^2 ≤ (2*H^2*D*A i + 12*m*H*t i) := by
      let u := m/H-4*t i
      have hm1 : m ≤ H*u + 5*H*t i := by
        have ha := Nat.mul_le_mul_left H (show m/H ≤ u+4*t i by unfold u;omega)
        nlinarith only [ha,mm,mf,Nat.mul_le_mul_left H (ht i)]
      have hm2 : H*u ≤ m := by
        have := Nat.mul_le_mul_left H (show u ≤ m/H from Nat.sub_le _ _)
        omega
      have ha := Nat.mul_le_mul_left (2*H^2) (show u.choose 2 ≤ D*A i from (est i hi).1)
      have hb := congrArg (fun n => H^2*n) (twice u)
      nlinarith only [ha,hb,
        Nat.mul_le_mul_left m hm1,Nat.mul_le_mul_left (H*u) hm1,
        Nat.mul_le_mul_right (5*H*t i) hm2,Nat.mul_le_mul_left H hm2,
        Nat.mul_le_mul_left (H*m) (ht i)]
    have hsum := sum_le_sum row
    rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum] at hsum
    have haux : m^2 ≤ 2*(H*D*(∑ i ∈ range H, A i))+36*m*L := by
      apply Nat.le_of_mul_le_mul_left _ hp
      nlinarith only [hsum,Nat.mul_le_mul_left (12*m*H) hm]
    have u := twice (m-40*L)
    have hu := Nat.sub_add_cancel (le_of_not_gt h)
    have he : (m-40*L)^2 + 36*m*L ≤ m^2 := by
      have e := congrArg (fun x : ℕ => x^2) hu
      nlinarith [Nat.mul_le_mul_right L hu.le,Nat.mul_le_mul_right L hu.ge]
    omega
  · have row (i : ℕ) (hi : i ∈ range H) :
        2*H^2*D*A i ≤ m^2 + 12*m*H*t i + 36*H^2*t i^2 := by
      let u := m/H+2+4*t i
      have hle : H*u ≤ m+6*H*t i := by
        unfold u
        nlinarith only [Nat.div_mul_le_self m H, Nat.mul_le_mul_left H (ht i)]
      have hb := Nat.pow_le_pow_left hle 2
      have ha := Nat.mul_le_mul_left (2*H^2) (show D*A i ≤ u.choose 2 from (est i hi).2)
      have hc := congrArg (fun n => H^2*n) (twice u)
      nlinarith only [hb,ha,hc,Nat.zero_le (H^2*u)]
    have hsum := sum_le_sum row
    rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,
        ←mul_sum,←mul_sum] at hsum
    have haux : 2*(H*D*(∑ i ∈ range H, A i)) ≤ (m+18*L)^2 := by
      apply Nat.le_of_mul_le_mul_left _ hp
      nlinarith only [hsum,Nat.mul_le_mul_left (12*m*H) hm,Nat.mul_le_mul_left (36*H) hv]
    have e := twice (m+40*L)
    nlinarith [Nat.mul_le_mul_left m lpos]

def pile (H d m : ℕ) (ok : ℕ → ℕ → Prop) [DecidableRel ok] :=
  (tri m).filter fun p => p.1 % H = d ∧ ok p.1 p.2

lemma pile_size {H d a r : ℕ} (m : ℕ) (hd : D=3^r) (hp : 0 < H) (hd' : d < H)
    (ha : a < H) (s z : ZMod D) (ok : ℕ → ℕ → Prop) [DecidableRel ok]
    (base : ∀ i b, ok (d+H*i) b → b % H = a)
    (rule : ∀ i j, ok (d+H*i) (a+H*j) ↔ s*i+j = z) :
    (m/H-4*size s r).choose 2 ≤ D*(pile H d m ok).card ∧
      D*(pile H d m ok).card ≤ (m/H+2+4*size s r).choose 2 := by
  let enc := fun p : ℕ × ℕ => (d+H*p.1,a+H*p.2)
  let dec := fun p : ℕ × ℕ => (p.1/H,p.2/H)
  have de (p) : dec (enc p) = p := by
    simp [dec,enc,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hd',Nat.div_eq_of_lt ha]
  have ed (p) (h : p ∈ pile H d m ok) : enc (dec p) = p := by
    have e := (mem_filter.mp h).2
    have g : d+H*(p.1/H)=p.1 := by rw [←e.1,Nat.mod_add_div]
    have h0 := e.2
    have q := base (p.1/H) p.2 (by rwa [g])
    exact Prod.ext g (by change a+H*(p.2/H)=p.2; rw [←q,Nat.mod_add_div])
  constructor
  · refine (slices hd s z (m/H)).1.trans (Nat.mul_le_mul_left _ ?_)
    refine card_le_card_of_injOn enc ?_ (fun p _ q _ he => (de p).symm.trans
      ((congrArg dec he).trans (de q)))
    intro p hp'
    obtain ⟨u,v⟩ := mem_filter.mp hp'
    have b := Nat.mul_le_mul_left H (mem_tri.mp u)
    have e := Nat.div_mul_le_self m H
    refine mem_filter.mpr ⟨mem_tri.mpr ?_,?_,(rule _ _).mpr v⟩
    · change d+H*p.1+(a+H*p.2)+1 < m
      rw [Nat.mul_succ] at b
      nlinarith only [hd',ha,b,e]
    · simp [enc,Nat.mod_eq_of_lt hd']
  · refine le_trans (Nat.mul_le_mul_left D ?_) (slices hd s z (m/H+2)).2
    refine card_le_card_of_injOn dec ?_ (fun p hp' q hq he => (ed p hp').symm.trans
      ((congrArg enc he).trans (ed q hq)))
    intro p hp'
    have e := ed p hp'
    have hb := mem_tri.mp (mem_filter.mp hp').1
    have ho := (mem_filter.mp hp').2.2
    rw [←e] at ho hb
    refine mem_filter.mpr ⟨mem_tri.mpr ?_, (rule _ _).mp ho⟩
    · change d+H*(dec p).1+(a+H*(dec p).2)+1 < m at hb
      have h : (dec p).1+(dec p).2 ≤ m/H := (Nat.le_div_iff_mul_le hp).mpr
        (by nlinarith only [hb,Nat.zero_le d,Nat.zero_le a])
      exact Nat.lt_succ_of_le (Nat.add_le_add_right h _)

/- The low digits fix one residue of the first position for each residue of the gap. -/
open LingzeDelay
def Q (h : ℕ) := 2*3^(h-1)
lemma Qpos (h : ℕ) : 0 < Q h := by unfold Q;positivity
lemma cp23 : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
lemma cpx (d : ℕ) : IsCoprime (3+(2:ℤ)^(d+1)) 3 := by
  have hc : IsCoprime ((2:ℤ)^(d+1)) 3 := cp23.pow_left
  obtain ⟨u,v,he⟩ := hc
  exact ⟨u,v-u,by linear_combination he⟩

lemma cancelC {a b x m : ℤ} (cp : IsCoprime x m) (e : x*a ≡ x*b [ZMOD m]) :
    a ≡ b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at *
  rw [←mul_sub] at e
  exact cp.symm.dvd_of_dvd_mul_left e

lemma turnI {h : ℕ} (hh : 0 < h) (a : ℕ) :
    (2:ℤ)^a ≡ 2^(a % Q h) [ZMOD 3^h] := by
  have g := Int.natCast_modEq_iff.mpr (LingzeDelay.reduce (h-1) a)
  rw [Nat.sub_add_cancel hh] at g
  push_cast at g
  exact g

lemma sameTurn {h i j : ℕ} (hh : 0 < h) (hij : (2:ℤ)^i ≡ 2^j [ZMOD 3^h]) :
    i % Q h = j % Q h := by
  have g := (turnI hh i).symm.trans (hij.trans (turnI hh j))
  apply LingzeDelay.unique (h-1) _ _ (Nat.mod_lt _ (Qpos h)) (Nat.mod_lt _ (Qpos h))
  rw [Nat.sub_add_cancel hh]
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact g

lemma fixedTurn {h : ℕ} (hh : 0 < h) {Z c : ℤ} (hz : Z % 3 ≠ 0) (hc : IsCoprime c 3) :
    ∃ a < Q h, ∀ b : ℕ, (2:ℤ)^b * c ≡ Z [ZMOD 3^h] ↔ b % Q h = a := by
  obtain ⟨u,v,he⟩ := (show IsCoprime c (3^h) from hc.pow_right)
  have inv : u*c ≡ 1 [ZMOD 3^h] :=
    Int.modEq_iff_dvd.mpr ⟨v,by linear_combination -he⟩
  have nz : u*Z % 3 ≠ 0 := by
    have h0 := inv.of_dvd (dvd_pow_self _ hh.ne')
    intro hn
    apply hz
    have zz := (h0.mul_right Z).symm
    rw [one_mul,mul_right_comm] at zz
    change Z % 3 = u*Z*c % 3 at zz
    rw [zz,Int.mul_emod,hn,zero_mul,Int.zero_emod]
  obtain ⟨a,ha,hA⟩ := unitturn (u*Z) nz (h-1)
  rw [Nat.sub_add_cancel hh] at hA
  have h0 : (2:ℤ)^a*c ≡ Z [ZMOD 3^h] := by
    apply (hA.mul_right c).trans
    rw [mul_right_comm]
    simpa using inv.mul_right Z
  change a < Q h at ha
  refine ⟨a,ha,fun b => ⟨fun H => ?_,fun H => ?_⟩⟩
  · have hh' := H.trans h0.symm
    rw [mul_comm _ c,mul_comm _ c] at hh'
    exact (sameTurn hh (cancelC hc.pow_right hh')).trans (Nat.mod_eq_of_lt ha)
  · have hb := turnI hh b
    rw [H] at hb
    exact (hb.mul_right c).trans h0

def ok2 (k : ℕ) (Z : ℤ) (d a : ℕ) := (2:ℤ)^a * (3+2^(d+1)) ≡ Z [ZMOD 3^k]
instance dec_ok2 (k : ℕ) (Z : ℤ) : DecidableRel (ok2 k Z) :=
  fun i j => by unfold ok2;infer_instance

lemma initial {h : ℕ} (hh : 0 < h) (d : ℕ) {Z : ℤ} (hz : Z % 3 ≠ 0) :
    ∃ a < Q h, ok2 h Z d a ∧ ∀ i b, ok2 h Z (d+Q h*i) b → b % Q h=a := by
  obtain ⟨a,ha,e⟩ := fixedTurn hh hz (cpx d)
  refine ⟨a,ha,(e a).mpr (Nat.mod_eq_of_lt ha),?_⟩
  intro i b g
  apply (e b).mp
  have v : (2:ℤ)^(d+1) ≡ 2^(d+Q h*i+1) [ZMOD 3^h] := by
    refine (turnI hh _).trans (Int.ModEq.symm ((turnI hh _).trans ?_))
    rw [add_right_comm d (Q h*i),Nat.add_mul_mod_self_left]
  exact ((v.add_left 3).mul_left _).trans g

/- The high digits give a linear congruence by first-order expansion. -/
lemma liftLinear {h r : ℕ} (hh : 0 < h) (hr : r ≤ h) {Z : ℤ} (d a : ℕ)
    (start : ok2 h Z d a) :
    ∃ u v : ℤ, IsCoprime u 3 ∧ ∀ i j : ℕ,
      ok2 (h+r) Z (d+Q h*i) (a+Q h*j) ↔
        u*(2^(d+1)*i+(3+2^(d+1))*j) ≡ v [ZMOD 3^r] := by
  obtain ⟨c,hc⟩ := LingzeDelay.turn (h-1)
  rw [Nat.sub_add_cancel hh] at hc
  change (2:ℤ)^(Q h)=_ at hc
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp start
  let u := (1+3*c)*2^a
  have hu : IsCoprime u 3 := IsCoprime.mul_left ⟨1,-c,by ring⟩ cp23.pow_left
  refine ⟨u,v,hu,fun i j => ?_⟩
  have hm : (3:ℤ)^(h+r) ∣ 3^(h+h) := pow_dvd_pow _ (by omega)
  have e1 := (DoubleCorrection.expansion h (Q h) a j _ hc).of_dvd hm
  have e2 := (DoubleCorrection.expansion h (Q h) (a+(d+1)) (j+i) _ hc).of_dvd hm
  rw [pow_add (2:ℤ) a (d+1)] at e2
  let b := (2:ℤ)^a * (3+2^(d+1))
  let w := u*(2^(d+1)*i+(3+2^(d+1))*j)
  have hZ : Z = b+3^h*v := by unfold b; linarith
  have e : (2:ℤ)^(a+Q h*j) * (3+2^(d+Q h*i+1)) ≡ b+3^h*w [ZMOD 3^(h+r)] := by
    rw [mul_add,←pow_add, show a+Q h*j+(d+Q h*i+1)=a+(d+1)+Q h*(j+i) by ring]
    refine ((e1.mul_right 3).add e2).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨0,?_⟩
    unfold b w u
    push_cast
    ring
  change _ ≡ Z [ZMOD 3^(h+r)] ↔ w ≡ v [ZMOD 3^r]
  rw [hZ,pow_add (3:ℤ)]
  rw [pow_add (3:ℤ)] at e
  constructor
  · intro x
    exact Int.ModEq.mul_left_cancel' (by positivity : (3:ℤ)^h ≠ 0)
      (Int.ModEq.add_left_cancel (Int.ModEq.refl b) (e.symm.trans x))
  · intro x
    exact e.trans (x.mul_left'.add_left b)

def Line (s : ZMod D) (d : ℕ) := s * (3+2^(d+1))=2^(d+1)

lemma getLine {h r : ℕ} (hh : 0 < h) (hr : r ≤ h) (hd : D=3^r)
    {Z : ℤ} (hz : Z % 3 ≠ 0) (d : ℕ) :
    ∃ s z : ZMod D, Line s d ∧ ∃ a < Q h,
      (∀ i b, ok2 (h+r) Z (d+Q h*i) b → b % Q h=a) ∧
      ∀ i j, ok2 (h+r) Z (d+Q h*i) (a+Q h*j) ↔ s*(i:ZMod D)+j=z := by
  obtain ⟨a,ha,H,base⟩ := initial hh d hz
  obtain ⟨u,v,cu,L⟩ := liftLinear hh hr d a H
  have C : IsCoprime (u*(3+2^(d+1))) (D:ℤ) := by
    rw [hd,Nat.cast_pow,Nat.cast_ofNat]
    exact (cu.mul_left (cpx d)).pow_right
  obtain ⟨w,f,e⟩ := C
  have hw := congrArg (fun x : ℤ => (x : ZMod D)) e
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
    ZMod.natCast_self,mul_zero,add_zero,Int.cast_one] at hw
  refine ⟨(w:ZMod D)*u*2^(d+1),(w:ZMod D)*v,?_,a,ha,?_,?_⟩
  · unfold Line
    linear_combination (2 : ZMod D)^(d+1)*hw
  · exact fun i b g => base i b (Int.ModEq.of_dvd (pow_dvd_pow _ (by omega)) g)
  · intro i j
    rw [L,show (3:ℤ)^r=D by rw [hd];push_cast; rfl,← ZMod.intCast_eq_intCast_iff]
    push_cast
    constructor
    · intro eq
      linear_combination (w:ZMod D)*eq - (j:ZMod D)*hw
    · intro eq
      linear_combination (u:ZMod D)*(3+2^(d+1))*eq + ((v:ZMod D) - (u:ZMod D)*2^(d+1)*i)*hw

/- At most nine gaps give any one slope. -/
lemma few_lines {r h : ℕ} (hr : 0 < r) (hh : h ≤ r+1) (hd : D=3^r)
    (s : ℕ → ZMod D) (line : ∀ d, Line (s d) d) (u : ZMod D) :
    ((range (Q h)).filter fun i => s i=u).card ≤ 9 := by
  by_cases h1 : r = 1
  · refine (card_filter_le _ _).trans ?_
    rw [card_range]
    have a := Nat.pow_le_pow_right (by decide : 0 < 3) (show h-1 ≤ 1 by omega)
    unfold Q
    omega
  have ht : Q h ≤ 9*Q (r-1) := by
    unfold Q
    have a := Nat.pow_le_pow_right (by decide : 0 < 3) (show h-1 ≤ r-1-1+2 by omega)
    rw [pow_add] at a
    omega
  have hp := Qpos (r-1)
  rw [←card_range 9]
  refine card_le_card_of_injOn (fun i => i / Q (r-1)) ?_ ?_
  · intro i hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr ((mem_range.mp (mem_filter.mp hi).1).trans_le ht))
  · intro i hi j hj he
    have a := line i
    have b := line j
    unfold Line at a b
    rw [(mem_filter.mp hi).2] at a
    rw [(mem_filter.mp hj).2] at b
    have e : (3:ℤ)*2^(i+1) ≡ 3*2^(j+1) [ZMOD (D:ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      linear_combination -(3+(2:ZMod D)^(j+1))*a + (3+(2:ZMod D)^(i+1))*b
    rw [hd,Nat.cast_pow,Nat.cast_ofNat,show (3:ℤ)^r=3*3^(r-1) by
      rw [←pow_succ',Nat.sub_add_cancel hr]] at e
    have f := Int.ModEq.mul_left_cancel' (by norm_num : (3:ℤ) ≠ 0) e
    rw [pow_succ',pow_succ'] at f
    have eq := sameTurn (show 0 < r-1 by omega) (cancelC cp23.pow_right f)
    have t := Nat.mod_add_div i (Q (r-1))
    change i / Q (r-1) = j / Q (r-1) at he
    rw [eq,he,Nat.mod_add_div] at t
    exact t.symm

def pairs (k m : ℕ) (Z : ℤ) :=
  ((tri m).filter fun p => ok2 k Z p.1 p.2).card

noncomputable def toll (l : ℕ) := 40*min (Q (l+2)) (len (Q (l+2)))

lemma pair_est {r h : ℕ} (hr : 0 < r) (hh : h ≤ r+1) (lh : r ≤ h) (hd : D=3^r)
    (m : ℕ) {Z : ℤ} (hz : Z % 3 ≠ 0) :
    let L := min (Q h*D) (len (Q h*D))
    (m-40*L).choose 2 ≤ Q h*D*pairs (h+r) m Z ∧
    Q h*D*pairs (h+r) m Z ≤ (m+40*L).choose 2 := by
  intro L
  have hh' := hr.trans_le lh
  choose s z g using getLine hh' lh hd hz
  have f := few_lines hr hh hd s (fun d => (g d).1)
  have hd' : D ≤ 2*Q h := by
    have a := Nat.pow_le_pow_right (by decide : 0 < 3) lh
    have e : 3^h=3*3^(h-1) := by rw [←pow_succ',Nat.sub_add_cancel hh']
    unfold Q
    omega
  have ave := mean hd (Qpos h) hd' s f
  let ok := ok2 (h+r) Z
  have eq : pairs (h+r) m Z = ∑ i ∈ range (Q h), (pile (Q h) i m ok).card := by
    let A := (tri m).filter fun p => ok p.1 p.2
    have w := sum_fiberwise_of_maps_to (s:=A) (t:=range (Q h))
      (g:=fun p => p.1 % Q h) (fun _ _ => mem_range.mpr (Nat.mod_lt _ (Qpos h))) (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at w
    change A.card = _
    rw [←w]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ext p
    simp [A,pile,and_comm,and_assoc]
  rw [eq]
  apply stack_aux (Qpos h) (fun i => size (s i) r) _ (fun i => (size_prop (s i) r).1) ave.1 ave.2
  intro i hi
  obtain ⟨a,ha,b,c⟩ := (g i).2
  exact pile_size m hd (Qpos h) (mem_range.mp hi) ha (s i) (z i) ok b c

lemma doubleBound (l m : ℕ) {Z : ℤ} (hz : Z % 3 ≠ 0) :
    (m-toll l).choose 2 ≤ Q (l+2) * pairs (l+2) m Z ∧
    Q (l+2) * pairs (l+2) m Z ≤ (m+toll l).choose 2 := by
  let r := (l+2)/2
  let h := l+2-r
  have eq : l+2=h+r := by unfold h r;omega
  have e : Q (l+2) = Q h * 3^r := by
    unfold Q
    rw [mul_assoc,←pow_add,show l+2-1 = h-1+r by unfold h r;omega]
  have u := pair_est (show 0 < r by unfold r;omega)
    (show h ≤ r+1 by unfold h r;omega) (show r ≤ h by unfold h r;omega)
    (rfl : 3^r=3^r) m hz
  unfold toll
  rw [e,eq]
  exact u

/- Count increasing position words with the prescribed affine correction. -/
open LingzeDelay LingzeTime

def ways (l : ℕ) : ℕ → ℕ → ℕ → ℤ → ℕ
  | 0, _, _, Z => if Z ≡ 0 [ZMOD 3^l] then 1 else 0
  | d+1, u, m, Z => ∑ a ∈ Ico u m, ways (l+1) d (a+1) m (Z-3^d*2^a)

lemma way_eq (l d u m y B : ℕ) (hm : u ≤ m) (hb : B < 3^l) (g : Good (l+d) y)
    (Z : ℤ) (e : Z+3^d*(2^u*B) ≡ 2^m*y [ZMOD 3^(l+d)]) :
    ways l d u m Z = N l B (m-u) y := by
  induction d generalizing l u B Z with
  | zero =>
    rw [Nat.add_zero] at g e
    rw [ways,noN _ _ _ _ hb g]
    suffices (Z ≡ 0 [ZMOD 3^l]) ↔ B ≡ 2^(m-u)*y [MOD 3^l] by exact if_congr this rfl rfl
    rw [←Int.natCast_modEq_iff]
    push_cast
    rw [pow_zero,one_mul] at e
    have r : (2:ℤ)^m*y=2^u*(2^(m-u)*y) := by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hm]
    rw [r] at e
    constructor
    · intro h
      apply cancelC (x:=(2:ℤ)^u) cp23.pow_left.pow_right
      exact Int.ModEq.add_left_cancel h (by simpa only [zero_add] using e)
    · intro h
      have he := e.sub (h.mul_left ((2:ℤ)^u))
      simpa using he
  | succ d ih =>
    have g' : Good (l+1+d) y := by rwa [show l+1+d=l+(d+1) by omega]
    rw [ways,sum_Ico_eq_sum_range,sumN _ _ _ _ _ hb (by omega) g]
    refine sum_congr rfl fun a ha => ?_
    have hu := mem_range.mp ha
    rw [show remn (m-u) a = m-(u+a+1) by unfold remn; omega]
    apply ih (l+1) (u+a+1) (R l B a) (by omega) (rlt _ _ _) g'
    have f := (Int.natCast_modEq_iff.mpr (req l B a))
    push_cast at f
    have f' := (f.mul_left ((2:ℤ)^u)).mul_left' (c:=(3:ℤ)^d)
    rw [←pow_add,show d+(l+1)=l+1+d by omega] at f'
    rw [show l+(d+1)=l+1+d by omega] at e
    refine (Int.ModEq.trans ?_ ((f'.symm.add_left (Z-3^d*2^(u+a))).trans
      (Int.ModEq.trans ?_ e)))
    · rw [Int.modEq_iff_dvd]
      refine ⟨0,?_⟩
      rw [pow_add (2:ℤ) u a,show u+a+1=u+(a+1) by omega,pow_add (2:ℤ) u (a+1)]
      ring
    · rw [Int.modEq_iff_dvd]
      refine ⟨0,?_⟩
      rw [pow_add (2:ℤ) u a,pow_succ (3:ℤ) d]
      ring

lemma ways_pairs (l m : ℕ) (Z : ℤ) : ways l 2 0 m Z = pairs (l+2) m Z := by
  unfold pairs
  rw [card_filter]
  let f := fun p : ℕ × ℕ => if ok2 (l+2) Z p.1 p.2 then 1 else (0:ℕ)
  have e : ∑ p ∈ tri m, f p = ∑ p ∈ tri m, f p.swap := by
    refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
    all_goals simp [mem_tri,add_comm]
  change _ = ∑ p ∈ tri m, f p
  rw [e,sum_tri,ways,Nat.Ico_zero_eq_range]
  refine sum_congr rfl fun a ha => ?_
  rw [ways,sum_Ico_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  rw [ways]
  unfold f ok2
  simp only [Prod.fst_swap,Prod.snd_swap,pow_zero,one_mul,pow_one,
    show l+1+1=l+2 by omega]
  have v : Z-(3:ℤ)*2^a-2^(a+1+j) = Z-2^a*(3+2^(j+1)) := by
    rw [show a+1+j=a+(j+1) by omega,pow_add]
    ring
  rw [v]
  apply if_congr _ rfl rfl
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,zero_sub,dvd_neg]

/- Remove the final odd position. Two out of six locations preserve a unit target. -/
def tailOK (Z : ℤ) (b : ℕ) := (Z-2^b) % 3 = 0
instance (Z : ℤ) (b : ℕ) : Decidable (tailOK Z b) := by unfold tailOK;infer_instance

lemma snoc (l d u m : ℕ) (hu : u ≤ m) (Z : ℤ) :
    ways l (d+1) u (m+1) Z = ways l (d+1) u m Z +
      (if tailOK Z m then ways l d u m ((Z-2^m)/3) else 0) := by
  induction d generalizing l u Z with
  | zero =>
    rw [ways.eq_2,sum_Ico_succ_top hu,ways.eq_2,ways.eq_1,ways.eq_1]
    simp only [pow_zero,one_mul]
    congr 1
    by_cases he : tailOK Z m
    · rw [ite_eq_left he]
      apply if_congr _ rfl rfl
      rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,zero_sub,zero_sub,dvd_neg,dvd_neg,pow_succ' (3:ℤ) l]
      have hz : Z-2^m=3*((Z-2^m)/3) := by unfold tailOK at he;omega
      conv => lhs; rhs; rw [hz]
      exact mul_dvd_mul_iff_left (by decide)
    · rw [ite_eq_right he]
      apply ite_eq_right
      rw [Int.modEq_iff_dvd,zero_sub,dvd_neg,pow_succ' (3:ℤ) l]
      rintro ⟨k,hk⟩
      rw [mul_assoc] at hk
      unfold tailOK at he
      omega
  | succ d ih =>
    rw [ways.eq_2,sum_Ico_succ_top hu,ways.eq_2 l u m _ d.succ,ways.eq_2 (l+1) (m+1) (m+1) _ d]
    rw [Ico_self,sum_empty,add_zero,ways.eq_2 l u m _ d]
    by_cases hz : tailOK Z m
    · rw [ite_eq_left hz,←sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [ih _ _ (mem_Ico.mp ha).2]
      have he : (3:ℤ)^(d+1)*2^a=3*(3^d*2^a) := by ring
      rw [he,ite_eq_left (show tailOK (Z-3*(3^d*2^a)) m by unfold tailOK at *;omega)]
      rw [show (Z-3*(3^d*2^a)-2^m)/3 = (Z-2^m)/3-3^d*2^a by omega]
    · rw [ite_eq_right hz,add_zero]
      refine sum_congr rfl fun a ha => ?_
      rw [ih _ _ (mem_Ico.mp ha).2]
      have he : (3:ℤ)^(d+1)*2^a=3*(3^d*2^a) := by ring
      rw [he,ite_eq_right (show ¬tailOK (Z-3*(3^d*2^a)) m by unfold tailOK at *;omega),add_zero]

lemma power_unit (m : ℕ) : (2:ℤ)^m % 3 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ];omega

lemma no_way (l d m : ℕ) {Z : ℤ} (hz : Z % 3 = 0) :
    ways l (d+1) 0 m Z = 0 := by
  induction m with
  | zero => simp [ways]
  | succ m ih =>
    have hu := power_unit m
    rw [snoc _ _ _ _ (Nat.zero_le _),ih,
      ite_eq_right (show ¬tailOK Z m by unfold tailOK;omega),zero_add]

def pick (Z : ℤ) (i : ℕ) := (Z-2^i) % 9 = 3 ∨ (Z-2^i) % 9 = 6
instance pickD (Z : ℤ) (i : ℕ) : Decidable (pick Z i) := by unfold pick;infer_instance

lemma peel (l d m : ℕ) (Z : ℤ) :
    ways l (d+1+1) 0 m Z = ∑ i ∈ range m, if pick Z i then
      ways l (d+1) 0 i ((Z-2^i)/3) else 0 := by
  induction m with
  | zero => simp [ways]
  | succ m ih =>
    rw [snoc _ _ _ _ (Nat.zero_le _),ih,sum_range_succ]
    congr 1
    by_cases h : tailOK Z m
    · rw [ite_eq_left h]
      by_cases v : pick Z m
      · rw [ite_eq_left v]
      · rw [ite_eq_right v]; exact no_way _ _ _ (by unfold pick at v;unfold tailOK at h;omega)
    · rw [ite_eq_right h,ite_eq_right (show ¬ pick Z m by unfold pick;unfold tailOK at h;omega)]

def wt3 (Z : ℤ) (i : ℕ) := if pick Z i then 3 else 0
def digitsum (z v : ℤ) (n : ℕ) := ∑ j ∈ range n,
  if (z-v*2^j) % 9=3 ∨ (z-v*2^j) % 9=6 then 3 else (0:ℕ)

lemma small6 : ∀ z v : Fin 9, z.val % 3 ≠ 0 → v.val % 3 ≠ 0 →
    digitsum z.val v.val 6 = 6 ∧ ∀ n : Fin 6,
      n.val ≤ digitsum z.val v.val n.val + 3 ∧ digitsum z.val v.val n.val ≤ n.val+3 := by
  decide +kernel

lemma blocks (Z : ℤ) (hz : Z % 3 ≠ 0) (b n : ℕ) :
    n ≤ (∑ i ∈ range n, wt3 Z (b+i)) + 3 ∧ (∑ i ∈ range n, wt3 Z (b+i)) ≤ n+3 := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    let z : Fin 9 := ⟨(Z % 9).toNat,by omega⟩
    let v : Fin 9 := ⟨((2:ℤ)^b % 9).toNat,by omega⟩
    have hz' : (z.val:ℤ) = Z % 9 := by unfold z;dsimp;omega
    have hv' : (v.val:ℤ) = (2:ℤ)^b % 9 := by unfold v;dsimp;omega
    have hu := power_unit b
    have g := small6 z v (by omega) (by omega)
    have e (k) : (∑ i ∈ range k, wt3 Z (b+i)) = digitsum z.val v.val k := by
      unfold digitsum
      refine sum_congr rfl fun i _ => ?_
      unfold wt3
      apply if_congr _ rfl rfl
      unfold pick
      rw [pow_add, hz',hv']
      have h : (Z - 2^b*2^i) % 9 = (Z % 9-((2:ℤ)^b % 9)*2^i) % 9 :=
        (Int.ModEq.sub (show Z ≡ Z % 9 [ZMOD 9] by simp [Int.ModEq])
          ((show (2:ℤ)^b ≡ (2:ℤ)^b % 9 [ZMOD 9] by simp [Int.ModEq]).mul_right _))
      rw [h]
    by_cases lt : n < 6
    · rw [e];exact g.2 ⟨n,lt⟩
    · have h := ih (n-6) (by omega) (b+6)
      have f : ∑ i ∈ range n, wt3 Z (b+i) =
          6 + ∑ i ∈ range (n-6), wt3 Z (b+6+i) := by
        conv => lhs; rw [show n=6+(n-6) by omega]
        rw [sum_range_add,e,g.1]
        simp only [add_assoc]
      omega

/- Summation by parts with a monotone weight preserves the bound of three on interval discrepancy. -/
def incr (f : ℕ → ℕ) (i : ℕ) := f i - if i=0 then 0 else f (i-1)

lemma summing (f w : ℕ → ℕ) (hf : Monotone f) (m N : ℕ) (hn : m ≤ N) :
    ∑ i ∈ range m, w i*f i = ∑ j ∈ range N, incr f j * ∑ i ∈ Ico j m, w i := by
  have inc (k : ℕ) : ∑ j ∈ range (k+1), incr f j = f k := by
    induction k with
    | zero => simp [incr]
    | succ k ih =>
      rw [sum_range_succ,ih]
      simp [incr,Nat.add_sub_of_le (hf (Nat.le_succ k))]
  have ico (j : ℕ) : Ico j m = (range m).filter (fun i => j ≤ i) := by
    ext; simp [and_comm]
  simp only [ico,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=range N)]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_filter]
  have b := mem_range.mp hi
  have e : (range N).filter (fun j => j ≤ i) = range (i+1) := by ext; simp;omega
  rw [e,←sum_mul,inc,mul_comm]

lemma pick_bounds (Z : ℤ) (hz : Z % 3 ≠ 0) (m : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    (∑ i ∈ range (m-3), f i) ≤ (∑ i ∈ range m, wt3 Z i * f i) ∧
    (∑ i ∈ range m, wt3 Z i * f i) ≤ ∑ i ∈ range (m+3), f i := by
  have exactSum (n) (hn : n ≤ m+3) :
      ∑ i ∈ range n, f i = ∑ j ∈ range (m+3), incr f j * (n-j) := by
    simpa using summing f (fun _ => 1) hf n (m+3) hn
  have h (j : ℕ) : m-3-j ≤ ∑ i ∈ Ico j m, wt3 Z i ∧
      (∑ i ∈ Ico j m, wt3 Z i) ≤ m+3-j := by
    by_cases hj : j ≤ m
    · rw [sum_Ico_eq_sum_range]
      have b := blocks Z hz j (m-j)
      omega
    · rw [Ico_eq_empty (by omega),sum_empty];omega
  rw [exactSum _ (by omega),exactSum (m+3) (by omega),summing f _ hf m (m+3) (by omega)]
  exact ⟨sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j).1,
         sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j).2⟩

/- Each further odd position costs only three units of horizontal padding. -/
lemma choose_lo (n e d : ℕ) (hd : 0 < d) :
    ∑ i ∈ range n, (i-e).choose d = (n-e).choose (d+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : n < e
    · rw [Nat.sub_eq_zero_of_le h.le,Nat.sub_eq_zero_of_le (show n+1 ≤ e from h)]
      simp [Nat.choose_eq_zero_of_lt hd]
    rw [show n+1-e=n-e+1 by omega,Nat.choose_succ_succ,add_comm]

lemma choose_hi (n e d : ℕ) :
    ∑ i ∈ range n, (i+e).choose d ≤ (n+e).choose (d+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,show n+1+e=n+e+1 by omega,Nat.choose_succ_succ,add_comm]
    exact Nat.add_le_add_left ih _

lemma many (l n m : ℕ) {Z : ℤ} (hz : Z % 3 ≠ 0) :
    (m-(3*n+toll l)).choose (n+2) ≤ Q (l+(n+2))*ways l (n+2) 0 m Z ∧
    Q (l+(n+2))*ways l (n+2) 0 m Z ≤ (m+(3*n+toll l)).choose (n+2) := by
  induction n generalizing m Z with
  | zero =>
    simp only [mul_zero,zero_add,ways_pairs]
    exact doubleBound _ _ hz
  | succ n ih =>
    let e := 3*n+toll l
    let f := fun i : ℕ => (i-e).choose (n+2)
    let g := fun i : ℕ => (i+e).choose (n+2)
    have hf : Monotone f := fun _ _ h => Nat.choose_le_choose _ (Nat.sub_le_sub_right h _)
    have hg : Monotone g := fun _ _ h => Nat.choose_le_choose _ (Nat.add_le_add_right h _)
    have elo : (m-(3*(n+1)+toll l)).choose (n+1+2) ≤ ∑ i ∈ range m, wt3 Z i * f i := by
      refine le_trans (le_of_eq ?_) (pick_bounds Z hz m f hf).1
      unfold f
      rw [choose_lo _ _ _ (by omega),show m-3-e=m-(3*(n+1)+toll l) by unfold e;omega]
    have eup : (∑ i ∈ range m, wt3 Z i * g i) ≤ (m+(3*(n+1)+toll l)).choose (n+1+2) := by
      refine le_trans (pick_bounds Z hz m g hg).2 ?_
      unfold g
      exact (choose_hi _ _ _).trans_eq (by rw [show m+3+e=m+(3*(n+1)+toll l) by unfold e;omega])
    have qq : Q (l+(n+1+2))=3*Q (l+(n+2)) := by
      unfold Q
      rw [show l+(n+1+2)-1=l+(n+2)-1+1 by omega,pow_succ]
      ring
    rw [qq,peel l (n+1) m,mul_sum]
    constructor
    · refine elo.trans (sum_le_sum fun i _ => ?_)
      unfold wt3
      split
      · next hi =>
        have := ih i (Z:=(Z-2^i)/3) (by unfold pick at hi;omega)
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 3 this.1
      · simp
    · refine le_trans (sum_le_sum fun i _ => ?_) eup
      unfold wt3
      split
      · next hi =>
        have := ih i (Z:=(Z-2^i)/3) (by unfold pick at hi;omega)
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 3 this.2
      · simp

lemma residue_count (q a m : ℕ) (ha : a < q) :
    let c := ∑ j ∈ range m, if j % q = a then 1 else (0:ℕ)
    m - (q-1) ≤ q*c ∧ q*c ≤ m+(q-1) := by
  let f := fun j => if j % q = a then 1 else (0:ℕ)
  have firstX (k : ℕ) (hk : k ≤ q) :
      ∑ j ∈ range k, f j = if a < k then 1 else 0 := by
    trans ∑ j ∈ range k, (if j=a then 1 else 0 : ℕ)
    · exact sum_congr rfl fun j hj => by unfold f; rw [Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hk)]
    · simp
  change m-(q-1) ≤ q*(∑ j ∈ range m, f j) ∧ q*(∑ j ∈ range m, f j) ≤ m+(q-1)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ q
    · rw [firstX _ hm];split <;> simp <;> omega
    · have h := ih (m-q) (by omega)
      have g : ∑ j ∈ range m, f j = 1 + ∑ j ∈ range (m-q), f j := by
        conv => lhs; rw [show m=q+(m-q) by omega]
        rw [sum_range_add,firstX _ le_rfl,ite_eq_left ha]
        simp [f]
      rw [g,mul_add,mul_one]
      omega

lemma one (l m : ℕ) {Z : ℤ} (hz : Z % 3 ≠ 0) :
    (m-(Q (l+1)-1)).choose 1 ≤ Q (l+1)*ways l 1 0 m Z ∧
    Q (l+1)*ways l 1 0 m Z ≤ (m+(Q (l+1)-1)).choose 1 := by
  obtain ⟨a,ha,h⟩ := fixedTurn (show 0 < l+1 by omega) hz
    (show IsCoprime (1:ℤ) 3 from ⟨1,0,by norm_num⟩)
  have e : ways l 1 0 m Z = ∑ j ∈ range m, if j % Q (l+1)=a then 1 else 0 := by
    rw [ways,Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun j _ => ?_
    rw [ways,pow_zero,one_mul]
    apply if_congr _ rfl rfl
    rw [←h,mul_one,Int.modEq_iff_dvd,Int.modEq_iff_dvd,zero_sub,dvd_neg]
  rw [e,Nat.choose_one_right,Nat.choose_one_right]
  exact residue_count _ _ m ha

open LingzeDelay LingzeTime

noncomputable def expense (l d : ℕ) :=
  if d=1 then Q (l+1)-1 else 3*(d-2)+toll l

lemma mainBoxes (h b k m y : ℕ) (hb : b < 2^h) (hk : K h b < k) (g : Good k y) :
    let d := k - K h b
    let e := expense (K h b) d
    (m-e).choose d ≤ Q k * cnt h b m y ∧ Q k * cnt h b m y ≤ (m+e).choose d := by
  let l := K h b
  let B := U h b
  let d := k-l
  have bl : B < 3^l := by simpa [B,l] using (block h b 1).2 (by simpa using hb)
  have hd : 0 < d := Nat.sub_pos_of_lt hk
  have hkd : k=l+d := (Nat.add_sub_of_le hk.le).symm
  let Z : ℤ := 2^m*(y:ℤ) - 3^d*B
  have hz : Z % 3 ≠ 0 := by
    have nz : (y:ℤ) % 3 ≠ 0 := by have := g.2.2;omega
    have hp := power_unit m
    have v : (2:ℤ)^m*y % 3 ≠ 0 := by
      rw [Int.mul_emod]
      have h1 := Int.emod_nonneg ((2:ℤ)^m) (by decide : (3:ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos ((2:ℤ)^m) (by decide : (0:ℤ) < 3)
      rcases (show (2:ℤ)^m % 3 = 1 ∨ (2:ℤ)^m % 3 = 2 by omega) with H|H <;> rw [H] <;> omega
    unfold Z
    rw [show (3:ℤ)^d=3*3^(d-1) by rw [←pow_succ',Nat.sub_add_cancel hd],mul_assoc (3:ℤ)]
    omega
  have card : cnt h b m y = ways l d 0 m Z := by
    rw [reindex h b l _ _ hb rfl,
        way_eq _ _ _ _ y B (by omega) bl (by rwa [←hkd]) _ (by simp [Z])]
    rfl
  change (m-expense l d).choose d ≤ Q k * cnt h b m y ∧
    Q k * cnt h b m y ≤ (m+expense l d).choose d
  rw [card,hkd]
  by_cases a : d=1
  · rw [a]
    exact one l m hz
  · obtain ⟨n,v⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
    rw [v]
    have e : expense l (n+2)=3*n+toll l := by simp [expense]
    rw [e]
    exact many l n m hz

end LingzeBox
open LingzeBox LingzeDelay


theorem Conjectures.Collatz.CensusPrefixBoxes : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); let L : ℕ → ℕ := fun q => ⌈4 * (2 + Real.log (q : ℝ)) * Real.rpow (q : ℝ) ((3 : ℝ) / 4)⌉₊; let E : ℕ → ℕ → ℕ := fun l d => if d = 1 then q (l + 1) - 1 else 3 * (d - 2) + 40 * min (q (l + 2)) (L (q (l + 2))); ∀ h b k m y : ℕ, b < 2 ^ h → K h b < k → U k y → (let e := E (K h b) (k - K h b); let d := k - K h b; Nat.choose (m - e) d ≤ q k * C h b m y ∧ q k * C h b m y ≤ Nat.choose (m + e) d))) := by

  intro T' Tn I' W' K' C' U' q L E' h b k m y hb hk g e d
  change K h b < k at hk
  have H := mainBoxes h b k m y hb hk g
  have hq : q k = Q k := ite_eq_right (by omega : ¬ k=0)
  rw [hq]
  exact H

