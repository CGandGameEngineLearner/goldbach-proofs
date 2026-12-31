import Mathlib
namespace DC1429
abbrev Row := ℕ × ℕ
abbrev Col := ℕ × ℕ × ℕ × ℕ
abbrev num : ℕ := 82990547640
abbrev lim : ℕ := 9218586
abbrev stride : ℕ := 6973568802
def items (c : Col) : List Row :=
  [(c.1,c.2.1), (c.1+stride,c.2.2.1), (c.1+2*stride,c.2.2.2)]
def chk (r : Row) : Bool :=
  let x := r.1
  let p := r.2
  decide (num ≤ 4*x ∧ x < num/2 ∧
    (p = 0 ∨ (p < x/p ∧ p ≤ lim ∧ num < p^3 ∧ x = p*(x/p))))
def facs (r : Row) : List ℕ :=
  (num-r.1) :: (if r.2 = 0 then [r.1] else [r.2, r.1/r.2])
def need (c : Col) : List ℕ := (items c).flatMap facs
def vis (r : Row) : List ℕ :=
  if r.2 = 0 then [] else if r.1/r.2 ≤ lim then [r.2,r.1/r.2] else [r.2]
def ok (r : Row) := chk r = true ∧ ∀ p ∈ facs r, Nat.Prime p

lemma dv {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : 1 < d) (hle : d < p*q) :
    d ∣ p*q ↔ d = p ∨ d = q := by
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨j,hj⟩ := hpd
      rw [hj] at h
      rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos h) with rfl|rfl
      · exact Or.inl (by simpa using hj)
      · omega
    exact Or.inr (((Nat.dvd_prime hq).mp ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left h)).resolve_left (by omega))
  rintro (rfl|rfl)
  · exact dvd_mul_right _ _
  exact dvd_mul_left _ _

lemma sqne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ¬∃ r : ℕ, r^2 = p*q := by
  rintro ⟨r,hr⟩
  have hr' : p ∣ r := hp.dvd_of_dvd_pow (n:=2) (hr ▸ dvd_mul_right _ _)
  have hpp : p^2 ∣ p*q := hr ▸ pow_dvd_pow_of_dvd hr' 2
  rw [sq] at hpp
  have := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hpp)).resolve_left hp.ne_one
  omega

set_option maxHeartbeats 900000 in
lemma rowFacts (r : Row) (ho : ok r) :
    (1 ≤ r.1 ∧ r.1 ≤ num ∧ num ≤ 4*r.1 ∧ r.1 < num/2 ∧ (num-r.1).Prime ∧
      num < r.1.minFac^3 ∧ ¬∃ t : ℕ, t^2 = r.1) ∧
    (r.1.Prime ↔ r.2 = 0) ∧
    ∀ d : ℕ, 1 < d → d ≤ lim → (vis r).count d = if d ∣ r.1 then 1 else 0 := by
  rcases r with ⟨x,p⟩
  obtain ⟨hc,hp⟩ := ho
  simp only [chk,decide_eq_true_eq] at hc
  simp only [facs,List.mem_cons] at hp
  obtain ⟨hx,hy,hc⟩ := hc
  have hn := hp (num-x) (Or.inl rfl)
  have nlo : 4*lim < num := by decide
  have llo : 4363 ≤ lim := by decide
  refine ⟨⟨by omega,by omega,hx,hy,hn,?_⟩,?_⟩
  · rcases hc with rfl|⟨hlt,_,hb,he⟩
    · have pr := hp x (Or.inr (by simp))
      constructor
      · rw [pr.minFac_eq]
        exact lt_of_lt_of_le (by decide : num < 4363^3) (Nat.pow_le_pow_left (by omega) 3)
      rintro ⟨t,ht⟩
      rw [sq] at ht
      by_cases ht' : t = 1
      · rw [ht',one_mul] at ht
        omega
      exact Nat.not_prime_mul ht' ht' (ht ▸ pr)
    · have pn : p ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
      have pp := hp p (Or.inr (by simp [pn]))
      have pq := hp (x/p) (Or.inr (by simp [pn]))
      have fac : x.minFac = p ∨ x.minFac = x/p := by
        apply ((Nat.minFac_prime (show x ≠ 1 by omega)).dvd_mul.mp (he ▸ Nat.minFac_dvd x : x.minFac ∣ p*(x/p))).imp
        · intro h
          exact ((Nat.dvd_prime pp).mp h).resolve_left (Nat.minFac_prime (by omega : x ≠ 1)).ne_one
        · intro h
          exact ((Nat.dvd_prime pq).mp h).resolve_left (Nat.minFac_prime (by omega : x ≠ 1)).ne_one
      exact ⟨hb.trans_le (Nat.pow_le_pow_left (by omega : p ≤ x.minFac) _), he.symm ▸ sqne pp pq hlt⟩
  rcases hc with rfl|⟨hlt,_,_,he⟩
  · have pr := hp x (Or.inr (by simp))
    refine ⟨iff_of_true pr rfl,?_⟩
    intro d hd hD
    have nd : ¬d ∣ x := by rw [Nat.dvd_prime pr]; omega
    simp [vis,nd]
  · have pn : p ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
    have pp := hp p (Or.inr (by simp [pn]))
    have pq := hp (x/p) (Or.inr (by simp [pn]))
    have np : ¬Nat.Prime x := fun h => Nat.not_prime_mul pp.ne_one pq.ne_one (he ▸ h)
    refine ⟨iff_of_false np pn,?_⟩
    intro d hd hD
    have hv : d ∣ x ↔ d = p ∨ d = x/p := by
      exact (Iff.of_eq (congrArg (d ∣ ·) he)).trans (dv pp pq hd (by omega))
    simp only [vis,pn,ite_false,hv]
    split_ifs <;> simp only [List.count_cons,List.count_nil,beq_iff_eq] <;> split_ifs <;> omega
end DC1429
namespace DC1429
def blend : List ℕ → List ℕ → List ℕ
  | [], r => r
  | a::l, r => r.takeWhile (· < a) ++ (a :: blend l (r.dropWhile (· < a)))

def phase : List (List ℕ) → List (List ℕ)
  | a::b::c => blend a b :: phase c
  | l => l

def phases : ℕ → List (List ℕ) → List (List ℕ)
  | 0, x => x
  | n+1, x => phases n (phase x)

def ranking (l : List ℕ) : List ℕ := (phases 16 (l.map fun x => [x])).flatten


theorem blend_perm (l r : List ℕ) : (blend l r).Perm (l ++ r) := by
  induction l generalizing r with
  | nil => simp [blend]
  | cons a l ih =>
    rw [blend]
    refine ((((ih _).cons a).append_left _).trans (List.perm_append_comm.trans ?_))
    simp only [List.cons_append,List.append_assoc]
    refine List.Perm.cons _ (List.Perm.append_left _ (List.perm_append_comm.trans ?_))
    rw [List.takeWhile_append_dropWhile]

lemma phase_perm (l : List (List ℕ)) : (phase l).flatten.Perm l.flatten := by
  match l with
  | [] => exact List.Perm.refl _
  | [_] => exact List.Perm.refl _
  | a::b::c =>
    simp only [phase,List.flatten_cons]
    rw [← List.append_assoc]
    exact (blend_perm _ _).append (phase_perm c)

lemma phases_perm (n : ℕ) (l : List (List ℕ)) : (phases n l).flatten.Perm l.flatten := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (ih (phase l)).trans (phase_perm l)

lemma ranking_perm (l : List ℕ) : (ranking l).Perm l := by
  refine (phases_perm 16 _).trans ?_
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact ih.cons _
end DC1429
namespace DC1429
def base (L : List Col) := (L.map Prod.fst).toFinset
def cloud (L : List Row) := (L.map Prod.fst).toFinset
def column (x : ℕ) := Finset.image (fun i => x + (2 * 3^21 / 3)*i) (Finset.range 3)
def countP (L : List Row) := (L.filter fun r => decide (r.2 = 0)).length

lemma cloud_eq (L : List Col) : (base L).biUnion column = cloud (L.flatMap items) := by
  have he (x : ℕ) : column x = {x,x+stride,x+2*stride} := by
    unfold column
    rw [show Finset.range 3 = {0,1,2} by decide]
    simp only [Finset.image_insert,Finset.image_singleton, Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    rfl
  ext x
  simp only [Finset.mem_biUnion,base,List.mem_toFinset,List.mem_map,cloud,List.mem_flatMap]
  constructor
  · rintro ⟨a,⟨c,hc,rfl⟩,hx⟩
    rw [he,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨_,⟨c,hc,List.mem_cons_self⟩,rfl⟩
    · exact ⟨_,⟨c,hc,List.mem_cons_of_mem _ List.mem_cons_self⟩,rfl⟩
    · exact ⟨_,⟨c,hc,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,rfl⟩
  rintro ⟨r,⟨c,hc,hr⟩,rfl⟩
  refine ⟨_,⟨c,hc,rfl⟩,?_⟩
  rw [he]
  simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp

lemma cardP (L : List Row) (okL : ∀ r ∈ L, ok r) (nod : (L.map Prod.fst).Nodup) :
    ((cloud L).filter Nat.Prime).card = countP L := by
  rw [cloud,List.filter_toFinset,List.toFinset_card_of_nodup (nod.filter _), List.filter_map,List.length_map]
  unfold countP
  congr 1
  apply List.filter_congr
  intro r hr
  simp [(rowFacts _ (okL _ hr)).2.1]

lemma cardD (L : List Row) (okL : ∀ r ∈ L, ok r) (nod : (L.map Prod.fst).Nodup)
    (d : ℕ) (hd : 1 < d) (hD : d ≤ lim) :
    ((cloud L).filter (d ∣ ·)).card = (L.flatMap vis).count d := by
  rw [cloud,List.filter_toFinset,List.toFinset_card_of_nodup (nod.filter _)]
  clear nod
  induction L with
  | nil => simp
  | cons r l ih =>
    have eq := (rowFacts _ (okL r (by simp))).2.2 d hd hD
    have rec' := ih fun a ha => okL a (by simp [ha])
    rw [List.map_cons,List.flatMap_cons,List.count_append,eq,List.filter_cons]
    split <;> simp_all [Nat.add_comm]

lemma cardData (L M : List Row)
    (hN : ((ranking ((L ++ M).map Prod.fst))).IsChain (· < ·))
    (hL : L.length = M.length)
    (hV : ranking (L.flatMap vis) = ranking (M.flatMap vis))
    (hG : countP L = countP M + 12)
    (ho : ∀ r ∈ L ++ M, ok r) :
    Disjoint (cloud L) (cloud M) ∧
    (∀ d ∈ Finset.Icc 1 lim,
      ((cloud L).filter (d ∣ ·)).card = ((cloud M).filter (d ∣ ·)).card) ∧
    ((cloud L).filter Nat.Prime).card = ((cloud M).filter Nat.Prime).card + 12 := by
  have hnd : ((L ++ M).map Prod.fst).Nodup :=
    (ranking_perm _).nodup_iff.mp (List.isChain_iff_pairwise.mp hN).nodup
  rw [List.map_append,List.nodup_append] at hnd
  obtain ⟨hl,hm,hs⟩ := hnd
  have ol (r) (hr : r ∈ L) := ho r (List.mem_append_left _ hr)
  have om (r) (hr : r ∈ M) := ho r (List.mem_append_right _ hr)
  refine ⟨Finset.disjoint_left.mpr ?_,?_,by rw [cardP _ ol hl,cardP _ om hm,hG]⟩
  · intro x hx hy
    exact hs x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  intro d hd
  obtain ⟨hd,hD⟩ := Finset.mem_Icc.mp hd
  rcases hd.eq_or_lt with rfl|hd
  · simp only [one_dvd,Finset.filter_true,cloud,List.toFinset_card_of_nodup hl,List.toFinset_card_of_nodup hm,List.length_map,hL]
  rw [cardD _ ol hl d hd hD,cardD _ om hm d hd hD]
  have eq (l : List ℕ) : (ranking l).count d = l.count d := (ranking_perm _).count_eq d
  rw [← eq, hV,eq]
end DC1429
namespace DC1429
private lemma trSum {n q : ℕ} (h : q < n) (f g : ℕ → ℤ)
    (e : ∀ i < n, f i = g ((i+q) % n)) :
    (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, g i := by
  let : NeZero n := ⟨by omega⟩
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (Equiv.addRight (⟨q,h⟩ : Fin n)) _ _ (fun i => e i.val i.isLt)

private def tri (n h : ℕ) (u v w : ℕ → ℤ) :=
  ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, ∑ z ∈ Finset.range n,
    if (x+y) % n = (h+2*z) % n then u x*v y*w z else 0

private lemma expand (n h : ℕ) (u v : ℕ → ℤ) :
    tri n h u u u - tri n h v v v =
      tri n h (u-v) u u + tri n h v (u-v) u + tri n h v v (u-v) := by
  simp only [tri,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,Pi.sub_apply]
  iterate 3 (apply Finset.sum_congr rfl; intro x hx)
  split <;> ring

private lemma period (n q : ℕ) (hq : q < n) (hn : 3*q = n) (u v : ℕ → ℤ)
    (e : ∀ i < n, (u-v) ((i+q) % n) = (u-v) i) (h : ℕ) :
    tri n h u u u - tri n h v v v =
      tri n ((h+q) % n) u u u - tri n ((h+q) % n) v v v := by
  have swapLast (a b c : ℕ) : a+b+c = a+c+b := by omega
  have plus (a b : ℕ) : (a+q) % n = (b+q) % n ↔ a % n = b % n :=
    ⟨fun he => Nat.ModEq.add_right_cancel' _ he,fun he => Nat.ModEq.add_right _ he⟩
  rw [expand,expand]
  unfold tri
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine trSum hq _ _ fun x hx => ?_
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [e x hx,Nat.mod_add_mod,swapLast x q y,swapLast h q (2*z),
      plus]
  · refine Finset.sum_congr rfl fun x _ => trSum hq _ _ fun y hy => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [e y hy,Nat.add_mod_mod,Nat.mod_add_mod,←add_assoc x y q,
      swapLast h q (2*z),plus]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      trSum hq _ _ fun z hz => ?_
    have rem : ((h+q) % n + 2*((z+q) % n)) % n = (h+2*z) % n := by
      rw [Nat.mod_add_mod,←Nat.add_mod_mod (h+q) (2*((z+q) % n)),Nat.mul_mod_mod,
        Nat.add_mod_mod,show h+q+2*(z+q) = h+2*z+n by omega,Nat.add_mod_right]
    rw [rem,e z hz]

set_option maxHeartbeats 1500000 in
theorem rev : (open scoped Classical in
let N : ℕ := 82990547640
let D : ℕ := 9218586
let a : ℕ := 21
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ x < X
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
let _G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let _same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
let n : ℕ := 3^a
let J := Finset.range n
let u := fun (S : Finset ℕ) (j : ℕ) =>
 let x := N/4+1+2*j
 (if j=0 then (5:ℤ) else 0) + (if x ∈ R then (if x ∈ S then (1:ℤ) else -1) else 0)
let C := fun (S : Finset ℕ) (b h : ℕ) =>
 ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J,
 if (x+(b-1)*y) % n = (h+b*z) % n then u S x*u S y*u S z else 0
let eq := fun (S T : Finset ℕ) (b : ℕ) =>
 ∀ h ∈ J, C S b h - C T b h = C S b ((h+n/3) % n) - C T b ((h+n/3) % n)
let col := fun x : ℕ => Finset.image (fun i => x + (2*n/3)*i) (Finset.range 3)
let A := (Finset.range N).filter fun x => col x ⊆ F
let rows := fun H : Finset ℕ => H.biUnion col
∀ A₁ A₂ : Finset ℕ, A₁ ⊆ A → A₂ ⊆ A →
 let S := rows A₁
 let T := rows A₂
 eq S T 2) := by
  intro N _D a X I R F _G _same n J u C eq col A rows A₁ A₂ h₁ h₂ S T h _
  let q := n/3
  let x := fun j => N/4+1+2*j
  have sub : F ⊆ R := @Finset.filter_subset ℕ (fun x => ¬∃ r : ℕ, r^2=x)
    (fun x => @instDecidableNot (∃ r : ℕ, r^2=x) (Classical.propDecidable _)) R
  have nn : n = 10460353203 := by rfl
  have qq : q = 3486784401 := by unfold q;rw [nn]
  have all (B : Finset ℕ) (hb : B ⊆ A) (y : ℕ) (hy : y ∈ B) : col y ⊆ R :=
    (Finset.mem_filter.mp (hb hy)).2.trans sub
  have mem (B : Finset ℕ) (hb : B ⊆ A) (j : ℕ) (hj : j < n) :
      x j ∈ rows B ↔ x (j % q) ∈ B := by
    constructor
    · intro hm
      obtain ⟨y,hy,hy'⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hy'
      have bound (i : ℕ) (hi : i < 3) : N ≤ 4*(y+2*n/3*i) ∧ y+2*n/3*i < X :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (all B hb y hy
          (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩))).1).2
      have lo := (bound 0 (by decide)).1
      have up := (bound 2 (by decide)).2
      have ei : i < 3 := Finset.mem_range.mp hi
      have : x (j % q) = y := by
        unfold x at *
        rw [nn] at hij lo up
        rw [qq]
        interval_cases i <;> norm_num [N,X] at hij lo up ⊢ <;> omega
      exact this.symm ▸ hy
    · intro hm
      refine Finset.mem_biUnion.mpr ⟨_,hm,Finset.mem_image.mpr ⟨j/q,
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by omega)),?_⟩⟩
      have e : 2*n/3 = 2*q := by omega
      unfold x
      rw [e,mul_assoc,add_assoc,←mul_add,Nat.mod_add_div]
  have re (B : Finset ℕ) (hb : B ⊆ A) (j : ℕ) (h : x j ∈ rows B) : x j ∈ R := by
    obtain ⟨y,hy,hy'⟩ := Finset.mem_biUnion.mp h
    exact all B hb y hy hy'
  have val (j : ℕ) (hj : j < n) :
      (u S-u T) j = (if x (j % q) ∈ A₁ then (2:ℤ) else 0) -
        (if x (j % q) ∈ A₂ then 2 else 0) := by
    have e₁ : x j ∈ S ↔ x (j % q) ∈ A₁ := mem _ h₁ _ hj
    have e₂ : x j ∈ T ↔ x (j % q) ∈ A₂ := mem _ h₂ _ hj
    rw [Pi.sub_apply]
    by_cases hr : x j ∈ R
    · simp only [u,←show x j = N/4+1+2*j from rfl,hr,ite_true,e₁,e₂]
      split_ifs <;> omega
    · have s : x (j % q) ∉ A₁ := fun h => hr (re _ h₁ _ (e₁.mpr h))
      have t : x (j % q) ∉ A₂ := fun h => hr (re _ h₂ _ (e₂.mpr h))
      simp only [u,←show x j = N/4+1+2*j from rfl,hr,s,t,ite_false,sub_self]
  have per (j : ℕ) (hj : j < n) : (u S-u T) ((j+q) % n) = (u S-u T) j := by
    have dv : q ∣ n := ⟨3,by omega⟩
    rw [val _ (Nat.mod_lt _ (by omega)),val _ hj,Nat.mod_mod_of_dvd _ dv,Nat.add_mod_right]
  simpa only [C,tri,show 2-1 = (1:ℕ) by decide,one_mul] using
    period n q (by omega) (by omega) (u S) (u T) per h
end DC1429
namespace DC1429

def increases : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::t => decide (a < b) && increases (b::t)

lemma chain {l : List ℕ} (h : increases l = true) : l.IsChain (· < ·) := by
  match l with
  | [] => exact List.isChain_nil
  | [a] => exact List.isChain_singleton _
  | a::b::t =>
    simp only [increases,Bool.and_eq_true,decide_eq_true_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, chain h.2⟩

lemma base_sub (L : List Col) : base L ⊆ cloud (L.flatMap items) := by
  rw [←cloud_eq]
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨0,by decide,by simp⟩⟩

set_option maxHeartbeats 1000000 in
theorem solve (L M : List Col)
    (hp : ∀ p ∈ (L ++ M).flatMap need, Nat.Prime p)
    (hc : ((L ++ M).flatMap items).all chk = true)
    (hn : increases (ranking (((L ++ M).flatMap items).map Prod.fst)) = true)
    (hl : (L.flatMap items).length = (M.flatMap items).length)
    (hv : ranking ((L.flatMap items).flatMap vis) = ranking ((M.flatMap items).flatMap vis))
    (hg : countP (L.flatMap items) = countP (M.flatMap items) + 12) :
(open scoped Classical in
let N : ℕ := 82990547640
let D : ℕ := 9218586
let a : ℕ := 21
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ x < X
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
let n : ℕ := 3^a
let J := Finset.range n
let u := fun (S : Finset ℕ) (j : ℕ) =>
 let x := N/4+1+2*j
 (if j=0 then (5:ℤ) else 0) + (if x ∈ R then (if x ∈ S then (1:ℤ) else -1) else 0)
let C := fun (S : Finset ℕ) (b h : ℕ) =>
 ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J,
 if (x+(b-1)*y) % n = (h+b*z) % n then u S x*u S y*u S z else 0
let eq := fun (S T : Finset ℕ) (b : ℕ) =>
 ∀ h ∈ J, C S b h - C T b h = C S b ((h+n/3) % n) - C T b ((h+n/3) % n)
let col := fun x : ℕ => Finset.image (fun i => x + (2*n/3)*i) (Finset.range 3)
let A := (Finset.range N).filter fun x => col x ⊆ F
let rows := fun H : Finset ℕ => H.biUnion col
∃ A₁ A₂ : Finset ℕ, A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
 let S := rows A₁
 let T := rows A₂
 same S T ∧ eq S T 2 ∧ G S = G T + 12) := by
  intro N D a X I R F G same n J u C eq col A rows
  have okall (r : Row) (hr : r ∈ (L ++ M).flatMap items) : ok r := by
    refine ⟨List.all_eq_true.mp hc r hr, fun p hpr => hp p ?_⟩
    obtain ⟨c,hc',he⟩ := List.mem_flatMap.mp hr
    exact List.mem_flatMap.mpr ⟨c,hc',List.mem_flatMap.mpr ⟨r,he,hpr⟩⟩
  rw [List.flatMap_append] at hn okall
  obtain ⟨hd,hs,hg'⟩ := cardData _ _ (chain hn) hl hv hg okall
  have sub (U : List Col) (ho : ∀ r ∈ U.flatMap items, ok r) : base U ⊆ A := by
    have c (x : ℕ) (hx : x ∈ cloud (U.flatMap items)) : x < N ∧ x ∈ F := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := (rowFacts r (ho _ hr)).1
      have le : num/2 < num := by decide
      exact ⟨h4.trans le,(@Finset.mem_filter ℕ (fun x => ¬∃ r : ℕ, r^2=x) (fun _ => @instDecidableNot _ (Classical.propDecidable _)) R r.1).mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩,h3,h4⟩,h5,h6⟩,h7⟩⟩
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (c x (base_sub U hx)).1,fun y hy => (c y ?_).2⟩
    rw [←cloud_eq]
    exact Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have subL := sub L fun r hr => okall r (List.mem_append_left _ hr)
  have subM := sub M fun r hr => okall r (List.mem_append_right _ hr)
  refine ⟨base L,base M,subL,subM,hd.mono (base_sub L) (base_sub M),?_,rev _ _ subL subM,?_⟩
  · rw [←cloud_eq,←cloud_eq] at hs
    exact hs
  · rw [←cloud_eq,←cloud_eq] at hg'
    exact hg'
end DC1429
namespace DC1429
def Valid (L : List Col) := ∀ p ∈ L.flatMap need, Nat.Prime p
def RowPr (r : Row) := ∀ p ∈ facs r, Nat.Prime p

lemma p1 {x : ℕ} (h1 : Nat.Prime (num-x)) (h2 : x.Prime) : RowPr (x,0) := by
  intro p hp
  simp only [facs,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> assumption

lemma p2 {x p : ℕ} (h1 : Nat.Prime (num-x)) (h2 : p.Prime) (h3 : Nat.Prime (x/p)) :
    RowPr (x,p) := by
  intro q hq
  simp only [facs,h2.ne_zero,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl <;> assumption

lemma joinP {A B : List Col} (ha : Valid A) (hb : Valid B) : Valid (A ++ B) := by
  intro p hp
  rw [List.flatMap_append,List.mem_append] at hp
  exact hp.elim (ha _) (hb _)
lemma emptyP : Valid [] := by simp [Valid]
lemma nextP {x a b c : ℕ} {L : List Col} (ha : RowPr (x,a)) (hb : RowPr (x+stride,b))
    (hc : RowPr (x+2*stride,c)) (hl : Valid L) : Valid ((x,a,b,c)::L) := by
  intro p hp
  rw [List.flatMap_cons,List.mem_append] at hp
  rcases hp with hp|hp
  · obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
    simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact ha _ hp
    · exact hb _ hp
    exact hc _ hp
  exact hl _ hp
end DC1429
