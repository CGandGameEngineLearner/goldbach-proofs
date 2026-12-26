import Mathlib

/-!
# Recovery from short positive tags

We reuse the segment identities from our IntegerBlockGap proof.
Restricting a tested sum to one label costs one degree. The complement
uses subtraction, so we may always keep the smaller nonempty class.
The exact one-step rotation then identifies the integral cyclic walks.
-/

namespace IntTag

open Finset

def total (s : Finset ℕ) : ℕ :=
  ∑ t ∈ s, 2 ^ t * 3 ^ (s.filter (fun j => t < j)).card

lemma translate (u : Finset ℕ) (i : ℕ) :
    total (u.image (i + ·)) = 2^i * total u := by
  have inj : Function.Injective (i + ·) := fun _ _ h => Nat.add_left_cancel h
  unfold total
  rw [sum_image inj.injOn, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have e : (u.image (i + ·)).filter (fun j => i+t < j) =
      (u.filter (fun j => t < j)).image (i + ·) := by
    ext x
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,lt⟩
      exact ⟨y,⟨hy,by omega⟩,rfl⟩
    · rintro ⟨y,⟨hy,lt⟩,rfl⟩
      exact ⟨⟨_,hy,rfl⟩,by omega⟩
  rw [e,card_image_of_injective _ inj,pow_add,mul_assoc]

lemma join (u v : Finset ℕ) (sep : ∀ i ∈ u, ∀ j ∈ v, i < j) :
    total (u ∪ v) = 3^v.card * total u + total v := by
  have dis : Disjoint u v := disjoint_left.mpr fun i hi hj => (sep i hi i hj).false
  unfold total
  rw [sum_union dis, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ev : v.filter (fun j => t < j) = v := filter_true_of_mem (sep t ht)
    rw [filter_union,ev,card_union_of_disjoint (dis.mono_left (filter_subset _ _)),pow_add]
    ring
  · refine sum_congr rfl fun t ht => ?_
    have eu : u.filter (fun j => t < j) = ∅ :=
      filter_eq_empty_iff.mpr fun i hi => (sep i hi t ht).not_gt
    rw [filter_union,eu,empty_union]

def seg (n : ℕ) (s : Finset ℕ) (i j : ℕ) :=
  (Ico i j).filter (fun t => t % n ∈ s)

def pattern (n : ℕ) (s : Finset ℕ) (i : ℕ) :=
  (range n).filter fun j => (i+j) % n ∈ s

variable {n : ℕ} {s : Finset ℕ}

lemma split (n : ℕ) (s : Finset ℕ) {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) :
    (seg n s i k).card = (seg n s i j).card + (seg n s j k).card ∧
    total (seg n s i k) = 3^(seg n s j k).card * total (seg n s i j) + total (seg n s j k) := by
  have e : seg n s i k = seg n s i j ∪ seg n s j k := by
    ext x
    simp only [seg,mem_filter,mem_Ico,mem_union]
    by_cases a : x % n ∈ s <;> simp [a]
    omega
  have sep : ∀ x ∈ seg n s i j, ∀ y ∈ seg n s j k, x < y := by
    intro x hx y hy
    exact lt_of_lt_of_le (mem_Ico.mp (mem_filter.mp hx).1).2
      (mem_Ico.mp (mem_filter.mp hy).1).1
  rw [e]
  exact ⟨card_union_of_disjoint (disjoint_left.mpr fun x hx hy => (sep x hx x hy).false),
    join _ _ sep⟩

lemma segment (n : ℕ) (s : Finset ℕ) (i : ℕ) :
    seg n s i (i+n) = (pattern n s i).image (i + ·) := by
  ext x
  simp only [seg,pattern,mem_filter,mem_Ico,mem_range,mem_image]
  constructor
  · rintro ⟨⟨h,g⟩,m⟩
    exact ⟨x-i,⟨by omega,by rwa [Nat.add_sub_of_le h]⟩,Nat.add_sub_of_le h⟩
  · rintro ⟨j,⟨hj,m⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,m⟩

lemma period (n : ℕ) (s : Finset ℕ) (i j : ℕ) :
    seg n s (i+n) (j+n) = (seg n s i j).image (n + ·) := by
  ext x
  simp only [seg,mem_filter,mem_Ico,mem_image]
  constructor
  · rintro ⟨⟨h,g⟩,m⟩
    have a : n + (x-n) = x := by omega
    exact ⟨x-n,⟨⟨by omega,by omega⟩,by rw [← a,Nat.add_mod_left] at m; exact m⟩,a⟩
  · rintro ⟨y,⟨⟨u,v⟩,w⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,by simpa using w⟩

lemma count (hs : s ⊆ range n) (i : ℕ) :
    (seg n s i (i+n)).card = s.card := by
  induction i with
  | zero =>
    have h : pattern n s 0 = s := by
      ext t
      simp only [pattern,mem_filter,mem_range,zero_add]
      exact ⟨fun ⟨a,b⟩ => by rwa [Nat.mod_eq_of_lt a] at b,fun m =>
        ⟨mem_range.mp (hs m),by rwa [Nat.mod_eq_of_lt (mem_range.mp (hs m))]⟩⟩
    rw [segment,h,card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
  | succ i ih =>
    have h := (split n s (Nat.le_succ i) (Nat.le_add_right (i+1) n)).1
    have g := (split n s (Nat.le_add_right i n) (Nat.add_le_add_right (Nat.le_succ i) n)).1
    rw [period,card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),ih] at g
    simp only [Nat.succ_eq_add_one] at h g ⊢
    omega


def value (n : ℕ) (s : Finset ℕ) (i : ℕ) := total (pattern n s i)

lemma step (cop : Nat.Coprime (2^n - 3^s.card) 2) (hs : s ⊆ range n) (hd : 3^s.card < 2^n)
    {i j : ℕ} (hij : i ≤ j) :
    3^(seg n s i j).card * value n s i ≡ 2^(j-i) * value n s j [MOD 2^n - 3^s.card] := by
  apply Nat.ModEq.cancel_left_of_coprime (cop.pow_right i)
  have E := (split n s (Nat.le_add_right i n) (Nat.add_le_add_right hij n)).2.symm.trans
    (split n s hij (Nat.le_add_right j n)).2
  rw [count hs j, period, card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),
    translate,segment n s i,translate,segment n s j,translate] at E
  unfold value
  rw [← mul_assoc _ (2^(j-i)),← pow_add,Nat.add_sub_of_le hij,mul_left_comm]
  have me : 2^n ≡ 3^s.card [MOD 2^n - 3^s.card] := by
    exact ((Nat.modEq_iff_dvd' hd.le).mpr (dvd_refl _)).symm
  exact Nat.ModEq.add_right_cancel (me.mul_right (total (seg n s i j))) (by rw [E,add_comm])


lemma value_period (i : ℕ) : value n s (i+n) = value n s i := by
  have eq : pattern n s (i+n) = pattern n s i := by
    ext t
    simp [pattern,add_right_comm i n t]
  exact congrArg total eq


def D (n : ℕ) (s : Finset ℕ) := 2^n - 3^s.card

def primitive (n : ℕ) (s : Finset ℕ) := ∀ h : ℕ, 0 < h → h < n →
  ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s)

def Good (n : ℕ) (s : Finset ℕ) :=
  0 < n ∧ s ⊆ range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧ primitive n s

def tests (n : ℕ) (s : Finset ℕ) (k b : ℕ) :=
  ∀ J : Finset ℕ, J ⊆ range n → J.card ≤ k →
    D n s ∣ b * ∑ i ∈ range n, if ∀ t ∈ J, (i+t) % n ∈ s then value n s i else 0

lemma rotate (g : Good n s) (i b : ℕ) :
    D n s ∣ b * value n s 0 ↔ D n s ∣ b * value n s i := by
  obtain ⟨hn,hs,hc,hd,_⟩ := g
  let d := D n s
  have cp : Nat.Coprime d (3^s.card) := (Nat.coprime_sub_self_left hd.le).mpr
    (((by decide : Nat.Coprime 2 3).pow_left n).pow_right s.card)
  have c3 := cp.of_dvd_right (dvd_pow_self 3 hc.ne')
  have c2 : Nat.Coprime d 2 := by
    have h := Nat.coprime_add_self_right.mpr cp
    rw [add_comm,show d + 3^s.card = 2^n from Nat.sub_add_cancel hd.le] at h
    exact h.of_dvd_right (dvd_pow_self _ hn.ne')
  have h := ((step c2 hs hd (Nat.zero_le i)).mul_left b).dvd_iff (dvd_refl d)
  rw [mul_left_comm b, mul_left_comm b (2^_)] at h
  exact ⟨fun hv => (c2.pow_right _).dvd_of_dvd_mul_left
      (h.mp (dvd_mul_of_dvd_right hv _)),
    fun hv => (c3.pow_right _).dvd_of_dvd_mul_left
      (h.mpr (dvd_mul_of_dvd_right hv _))⟩

lemma separates (pr : primitive n s) {i j : ℕ}
    (ij : i < j) (jn : j < n) :
    ∃ t ∈ range n, ¬ ((i+t) % n ∈ s ↔ (j+t) % n ∈ s) := by
  obtain ⟨u,un,diff⟩ := pr (j-i) (by omega) (by omega)
  refine ⟨(n+u-i) % n,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  rw [Nat.add_mod_mod,Nat.add_mod_mod,
    show i+(n+u-i)=n+u by omega, Nat.add_mod_left,Nat.mod_eq_of_lt un,
    show j+(n+u-i)=n+(u+(j-i)) by omega,Nat.add_mod_left]
  exact diff

def mass (n : ℕ) (s : Finset ℕ) (b : ℕ) (A J : Finset ℕ) :=
  b * ∑ i ∈ A, if ∀ t ∈ J, (i+t) % n ∈ s then value n s i else 0

lemma isolate (pr : primitive n s) (b : ℕ) (k : ℕ) (A : Finset ℕ)
    (sub : A ⊆ range n) (ne : A.Nonempty) (small : A.card < 2^(k+1))
    (mom : ∀ J ⊆ range n, J.card ≤ k → D n s ∣ mass n s b A J) :
    ∃ i, D n s ∣ b * value n s i := by
  induction k generalizing A with
  | zero =>
    have ae : A.card = 1 := by
      have pos := card_pos.mpr ne
      norm_num at small
      omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp ae
    exact ⟨i,by simpa [mass] using mom ∅ (empty_subset _) (by simp)⟩
  | succ k ih =>
    by_cases one : A.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      exact ⟨i,by simpa [mass] using mom ∅ (empty_subset _) (by simp)⟩
    have pos := card_pos.mpr ne
    obtain ⟨i,hi,j,hj,neq⟩ := one_lt_card.mp (show 1 < A.card by omega)
    obtain ⟨t,ht,diff⟩ : ∃ t ∈ range n, ¬ ((i+t) % n ∈ s ↔ (j+t) % n ∈ s) := by
      rcases lt_or_gt_of_ne neq with h|h
      · exact separates pr h (mem_range.mp (sub hj))
      obtain ⟨t,ht,hb⟩ := separates pr h (mem_range.mp (sub hi))
      exact ⟨t,ht,fun h => hb h.symm⟩
    let L := A.filter fun i => (i+t) % n ∈ s
    let R := A.filter fun i => (i+t) % n ∉ s
    have nonempty : L.Nonempty ∧ R.Nonempty := by
      by_cases a : (i+t) % n ∈ s
      · exact ⟨⟨i,mem_filter.mpr ⟨hi,a⟩⟩,⟨j,mem_filter.mpr ⟨hj,fun h => diff (iff_of_true a h)⟩⟩⟩
      have c : (j+t) % n ∈ s := by by_contra h; exact diff (iff_of_false a h)
      exact ⟨⟨j,mem_filter.mpr ⟨hj,c⟩⟩,⟨i,mem_filter.mpr ⟨hi,a⟩⟩⟩
    have left (J : Finset ℕ) (sj : J ⊆ range n) (cj : J.card ≤ k) :
        D n s ∣ mass n s b L J := by
      have ci := card_insert_le t J
      have eq : mass n s b L J = mass n s b A (insert t J) := by
        unfold mass L
        rw [sum_filter]
        refine congrArg (b * ·) (sum_congr rfl fun i _ => ?_)
        by_cases h : (i+t) % n ∈ s <;> simp [h]
      rw [eq]
      exact mom _ (insert_subset ht sj) (by omega)
    have right (J : Finset ℕ) (sj : J ⊆ range n) (cj : J.card ≤ k) :
        D n s ∣ mass n s b R J := by
      have eq : mass n s b L J + mass n s b R J = mass n s b A J := by
        unfold mass L R
        rw [← mul_add,sum_filter_add_sum_filter_not]
      exact (Nat.dvd_add_iff_right (left J sj cj)).mpr (by rw [eq]; exact mom J sj (by omega))
    have split : L.card + R.card = A.card := card_filter_add_card_filter_not _
    rw [pow_succ 2 (k+1)] at small
    by_cases low : L.card < 2^(k+1)
    · exact ih L ((filter_subset _ _).trans sub) nonempty.1 low left
    exact ih R ((filter_subset _ _).trans sub) nonempty.2 (by omega) right

theorem recovery (b : ℕ) (g : Good n s) :
    tests n s (Nat.log 2 n) b ↔ D n s ∣ b * value n s 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := isolate g.2.2.2.2 b (Nat.log 2 n) (range n) (Subset.refl _)
      (nonempty_range_iff.mpr g.1.ne') (by rw [card_range]; exact Nat.lt_pow_succ_log_self (by decide) n) h
    exact (rotate g i b).mpr hi
  intro h J _ _
  rw [mul_sum]
  refine dvd_sum fun i _ => ?_
  split
  · exact (rotate g i b).mp h
  simp


lemma one_step (n : ℕ) (s : Finset ℕ) (i : ℕ) :
    seg n s i (i+1) = if i % n ∈ s then {i} else ∅ := by
  have eq : Ico i (i+1) = {i} := by ext x; simp
  simp [seg,eq,filter_singleton]

@[simp] lemma total_empty : total ∅ = 0 := by simp [total]

@[simp] lemma total_single (i : ℕ) : total {i} = 2^i := by simp [total]

lemma positive (hs : s ⊆ range n) (hc : 0 < s.card) (i : ℕ) :
    0 < value n s i := by
  have c := count hs i
  rw [segment,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)] at c
  unfold value total
  exact sum_pos (fun _ _ => by positivity) (card_pos.mp (c.symm ▸ hc))

lemma exact_step (hs : s ⊆ range n) (hd : 3^s.card < 2^n) (i : ℕ) :
    2 * value n s (i+1) =
      if i % n ∈ s then 3*value n s i + D n s else value n s i := by
  have E := (split n s (Nat.le_add_right i n) (Nat.add_le_add_right (Nat.le_succ i) n)).2.symm.trans
    (split n s (Nat.le_succ i) (Nat.le_add_right (i+1) n)).2
  rw [count hs (i+1), period, card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),
    translate,segment n s i,translate,segment n s (i+1),translate,one_step] at E
  unfold value D
  split
  next h =>
    rw [ite_eq_left h,total_single,card_singleton,pow_one,pow_succ 2 i] at E
    have e : 3 * total (pattern n s i) + 2^n =
        3^s.card + 2*total (pattern n s (i+1)) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^i by positivity)
      convert E using 1 <;> ring
    omega
  next h =>
    rw [ite_eq_right h,total_empty,card_empty,pow_zero,one_mul,mul_zero,mul_zero,
      zero_add,add_zero,pow_succ 2 i,mul_assoc] at E
    exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) E).symm

def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2

def path (n : ℕ) (s : Finset ℕ) (x : ℕ → ℕ) :=
  ∀ i, 2*x (i+1) = if i % n ∈ s then 3*x i + 1 else x i

lemma move {x : ℕ → ℕ} (p : path n s x) (i : ℕ) :
    T (x i) = x (i+1) ∧ (x i % 2 ≠ 0 ↔ i % n ∈ s) := by
  have e := p i
  unfold T
  split_ifs at e ⊢ <;> simp_all only [iff_true, iff_false] <;>
    omega

lemma follows {x : ℕ → ℕ} (p : path n s x) (i k : ℕ) :
    T^[k] (x i) = x (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,(move p _).1,add_assoc]

lemma make_path (g : Good n s) (dv : D n s ∣ value n s 0) :
    ∃ x : ℕ → ℕ, path n s x ∧ (∀ i, 0 < x i) ∧ ∀ i, x (i+n) = x i := by
  let x (i : ℕ) := value n s i / D n s
  have den : 0 < D n s := Nat.sub_pos_of_lt g.2.2.2.1
  have eq (i : ℕ) : D n s * x i = value n s i := by
    apply Nat.mul_div_cancel'
    simpa using (rotate g i 1).mp (by simpa using dv)
  refine ⟨x,?_,?_,fun i => by unfold x; rw [value_period]⟩
  · intro i
    apply Nat.eq_of_mul_eq_mul_left den
    rw [mul_left_comm,eq,exact_step g.2.1 g.2.2.2.1]
    split
    · rw [mul_add,mul_left_comm,eq,mul_one]
    exact (eq _).symm
  intro i
  have pos := positive g.2.1 g.2.2.1 i
  rw [← eq] at pos
  exact Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at pos; omega)

lemma injective {x : ℕ → ℕ} (p : path n s x) (pr : primitive n s) :
    Set.InjOn x (↑(range n) : Set ℕ) := by
  have no (i j : ℕ) (ij : i < j) (jn : j < n) (e : x i = x j) : False := by
    obtain ⟨t,_,diff⟩ := separates pr ij jn
    have h := congrArg (T^[t]) e
    rw [follows p,follows p] at h
    apply diff
    rw [← (move p _).2,← (move p _).2,h]
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact (no i j h (mem_range.mp hj) e).elim
  · exact h
  exact (no j i h (mem_range.mp hi) e.symm).elim


lemma accumulated {x : ℕ → ℕ} (p : path n s x) {i j : ℕ} (ij : i ≤ j) :
    2^j * x j = 3^(seg n s i j).card * (2^i * x i) + total (seg n s i j) := by
  induction j, ij using Nat.le_induction with
  | base => simp [seg]
  | succ j hj ih =>
    obtain ⟨ec,et⟩ := split n s hj (Nat.le_succ j)
    rw [ec,et,one_step,pow_succ 2 j,mul_assoc,p j]
    split
    · rw [total_single,card_singleton,pow_add,pow_one]
      rw [mul_add,mul_left_comm (2^j),ih]
      ring
    · simpa using ih

lemma lap {x : ℕ → ℕ} (p : path n s x) (hs : s ⊆ range n)
    (per : ∀ i, x (i+n) = x i) (i : ℕ) :
    2^n * x i = 3^s.card * x i + value n s i := by
  have h := accumulated p (Nat.le_add_right i n)
  rw [per,count hs,segment,translate,pow_add,mul_assoc,mul_left_comm (3^s.card),← mul_add] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) h

lemma point_to_word {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (cyc : T^[k] a = a) :
    ∃ n s, Good n s ∧ value n s 0 = D n s * a := by
  have ex : ∃ n, 0 < n ∧ T^[n] a = a := ⟨k,hk,cyc⟩
  let n := Nat.find ex
  have hn : 0 < n := (Nat.find_spec ex).1
  have hn' : T^[n] a = a := (Nat.find_spec ex).2
  let x (i : ℕ) := T^[i] a
  have per (i) : x (i+n) = x i := by unfold x; rw [Function.iterate_add_apply,hn']
  have red (i) : x (i % n) = x i := by
    have rep (j q : ℕ) : x (j+n*q) = x j := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ,← add_assoc,per,ih]
    exact (rep (i % n) (i/n)).symm.trans (congrArg x (Nat.mod_add_div i n))
  let s := (range n).filter fun i => x i % 2 ≠ 0
  have sub : s ⊆ range n := filter_subset _ _
  have p : path n s x := by
    intro i
    have bit : i % n ∈ s ↔ x i % 2 ≠ 0 := by simp [s,Nat.mod_lt i hn,red]
    have nx : x (i+1) = T (x i) := Function.iterate_succ_apply' T i a
    rw [nx,if_congr bit rfl rfl]
    unfold T
    split_ifs <;> omega
  have eq := lap p sub per
  have eq0 : 2^n*a = 3^s.card*a + value n s 0 := eq 0
  have pos : 0 < s.card := by
    by_contra! bad
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
    have h0 : pattern n s 0 = ∅ := by simp [pattern,empty]
    unfold value at eq0
    rw [h0,total_empty,add_zero,empty,card_empty,pow_zero,one_mul] at eq0
    have lt : a < 2^n * a := by
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne') ha
    exact lt.ne eq0.symm
  have hd : 3^s.card < 2^n := by
    have h := positive sub pos 0
    exact lt_of_mul_lt_mul_right (by rw [eq0]; omega : 3^s.card*a < 2^n*a) (Nat.zero_le a)
  have merit : value n s 0 = D n s * a := by
    unfold D
    rw [Nat.sub_mul,eq0]
    omega
  refine ⟨n,s,⟨hn,sub,pos,hd,?_⟩,merit⟩
  intro h hh hnlt
  by_contra! same
  have pat : pattern n s h = pattern n s 0 := by
    ext i
    simp only [pattern,mem_filter,mem_range,zero_add]
    exact and_congr_right fun hi => by
      rw [Nat.mod_eq_of_lt hi,add_comm]
      exact (same i hi).symm
  have hh' := eq h
  have val : value n s h = value n s 0 := congrArg total pat
  have hx : x h = a := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hd)
    rw [Nat.sub_mul,Nat.sub_mul,hh',eq0,val]
    omega
  exact hnlt.not_ge (Nat.find_min' ex ⟨hh,hx⟩)


lemma long :
    (∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M) ↔
    (∃ N : ℕ, ∀ n s, N ≤ n → Good n s → ¬ tests n s (Nat.log 2 n) 1) := by
  constructor
  · rintro ⟨M,bd⟩
    refine ⟨M+2,fun n s big g test => ?_⟩
    have dv : D n s ∣ value n s 0 := by simpa using (recovery 1 g).mp test
    obtain ⟨x,p,pos,per⟩ := make_path g dv
    have sub : (range n).image x ⊆ range (M+1) := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.lt_succ_of_le (bd _ n (pos i) g.1 ((follows p i n).trans (per i))))
    have h := card_le_card sub
    rw [card_image_iff.mpr (injective p g.2.2.2.2),card_range,card_range] at h
    omega
  rintro ⟨N,bd⟩
  refine ⟨(range N).powerset.sup total,fun x p hx hp per => ?_⟩
  obtain ⟨n,s,g,e⟩ := point_to_word hx hp per
  have hn : n < N := by
    by_contra! big
    exact bd n s big g ((recovery 1 g).mpr (by rw [one_mul,e]; exact dvd_mul_right _ _))
  have sub : pattern n s 0 ⊆ range N := (filter_subset _ _).trans (range_mono hn.le)
  have low : x ≤ value n s 0 := by
    rw [e]
    exact Nat.le_mul_of_pos_left x (Nat.sub_pos_of_lt g.2.2.2.1)
  exact low.trans (le_sup (f := total) (mem_powerset.mpr sub))

end IntTag

theorem Conjectures.Collatz.IntegerTagRecovery : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    let B : ℕ → Finset ℕ → Finset ℕ → ℕ := fun n s J =>
      ∑ i ∈ Finset.range n, if ∀ t ∈ J, (i+t) % n ∈ s then F n s i else 0;
    let Test : ℕ → Finset ℕ → ℕ → ℕ → Prop := fun n s k b =>
      ∀ J : Finset ℕ, J ⊆ Finset.range n → J.card ≤ k → D n s ∣ b * B n s J;
    
    (∀ (n : ℕ) (s : Finset ℕ) (b : ℕ), Good n s →
      (Test n s (Nat.log 2 n) b ↔ D n s ∣ b * F n s 0)) ∧
    ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M) ↔ (∃ N : ℕ, ∀ (n : ℕ) (s : Finset ℕ), N ≤ n → Good n s → ¬ Test n s (Nat.log 2 n) 1)))) := by
  dsimp only
  exact ⟨fun _ _ b g => IntTag.recovery b g,IntTag.long⟩
