import Mathlib

namespace BlockGap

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


def dist (d x : ℕ) := min (x % d) (d - x % d)

lemma sign {d : ℕ} (hd : 0 < d) (c x : ℕ) :
    c*x ≡ c*dist d x [MOD d] ∨ c*x+c*dist d x ≡ 0 [MOD d] := by
  unfold dist
  rcases le_total (x % d) (d-x % d) with h|h
  · rw [min_eq_left h]
    exact Or.inl ((Nat.mod_modEq _ _).symm.mul_left _)
  rw [min_eq_right h,← mul_add]
  right
  refine (((Nat.mod_modEq x d).symm.add_right _).mul_left c).trans ?_
  rw [Nat.add_sub_of_le (Nat.mod_lt _ hd).le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

lemma lift {d c t x y : ℕ} (hd : 0 < d) (eq : c*x ≡ t*y [MOD d])
    (small : c*dist d x + t*dist d y < d) :
    c*dist d x = t*dist d y := by
  have cross (h : c*dist d x + t*dist d y ≡ 0 [MOD d]) :
      c*dist d x = t*dist d y := by
    have := h.eq_of_lt_of_lt small hd
    omega
  rcases sign hd c x with a|a <;> rcases sign hd t y with b|b
  · exact (a.symm.trans (eq.trans b)).eq_of_lt_of_lt (by omega) (by omega)
  · exact cross (((a.symm.trans eq).add_right _).trans b)
  · rw [add_comm] at a
    exact cross (((eq.trans b).symm.add_left _).trans a)
  · have m := a.trans (b.symm.trans (eq.symm.add_right _))
    exact (Nat.ModEq.add_left_cancel' _ m).eq_of_lt_of_lt (by omega) (by omega)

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

lemma zero_iff {d x : ℕ} (hd : 0 < d) : dist d x = 0 ↔ d ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero,dist]
  have := Nat.mod_lt x hd
  omega

theorem criterion (hn : 0 < n) (hs : s ⊆ range n) (hc : 0 < s.card) (hd : 3^s.card < 2^n)
    (r : ℕ) (b : ℕ → ℕ) (br : b r = b 0 + n) (inc : ∀ i < r, b i < b (i+1)) :
    let d := 2^n - 3^s.card
    let e := fun i => dist d (value n s i)
    d ∣ value n s 0 ↔ ∀ i < r, 3^(seg n s (b i) (b (i+1))).card * e (b i) +
      2^(b (i+1)-b i) * e (b (i+1)) < d := by
  intro d e
  have dp : 0 < d := Nat.sub_pos_of_lt hd
  have cp : Nat.Coprime d (3^s.card) := (Nat.coprime_sub_self_left hd.le).mpr
    (((by decide : Nat.Coprime 2 3).pow_left n).pow_right s.card)
  have c3 := cp.of_dvd_right (dvd_pow_self 3 hc.ne')
  have c2 : Nat.Coprime d 2 := by
    have h := Nat.coprime_add_self_right.mpr cp
    rw [add_comm,show d + 3^s.card = 2^n from Nat.sub_add_cancel hd.le] at h
    exact h.of_dvd_right (dvd_pow_self _ hn.ne')
  have prop (i : ℕ) : d ∣ value n s 0 ↔ e i = 0 := by
    unfold e
    rw [zero_iff dp]
    have h := (step c2 hs hd (Nat.zero_le i)).dvd_iff (dvd_refl d)
    exact ⟨fun hv => (c2.pow_right _).dvd_of_dvd_mul_left
        (h.mp (dvd_mul_of_dvd_right hv _)),
      fun hv => (c3.pow_right _).dvd_of_dvd_mul_left
        (h.mpr (dvd_mul_of_dvd_right hv _))⟩
  constructor
  · intro dv i _
    rw [(prop _).mp dv,(prop _).mp dv,mul_zero,mul_zero,zero_add]
    exact dp
  intro small
  have chain (i : ℕ) (hi : i ≤ r) :
      3^(seg n s (b 0) (b i)).card * e (b 0) =
      2^(b i-b 0)* e (b i) ∧ b 0 ≤ b i := by
    induction i with
    | zero => simp [seg]
    | succ i ih =>
      have le := (inc i hi).le
      obtain ⟨old,bi⟩ := ih (by omega)
      have a := lift dp (step c2 hs hd le) (small i hi)
      change 3^(seg n s (b i) (b (i+1))).card * e (b i) =
        2^(b (i+1)-b i) * e (b (i+1)) at a
      refine ⟨?_,bi.trans le⟩
      rw [(split n s bi le).1,pow_add,mul_comm (3^_),mul_assoc,old,mul_left_comm,
        a,← mul_assoc,← pow_add,show b i-b 0+(b (i+1)-b i)=b (i+1)-b 0 by omega]
  have endpt := (chain r le_rfl).1
  unfold e at endpt
  rw [br,value_period,count hs,Nat.add_sub_cancel_left] at endpt
  apply (prop (b 0)).mpr
  by_contra nz
  exact hd.ne (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero nz) endpt)

end BlockGap

theorem Conjectures.Collatz.IntegerBlockGap : (by
  classical
  exact ( let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    ∀ (n : ℕ) (s : Finset ℕ), Good n s →
      let d := D n s;
      let err : ℕ → ℕ := fun i => min (F n s i % d) (d - F n s i % d);
      let K : ℕ → ℕ → ℕ := fun i j => ((Finset.Ico i j).filter (fun h => h % n ∈ s)).card;
      ∀ (r : ℕ) (b : ℕ → ℕ), 0 < r → b r = b 0 + n → (∀ i : ℕ, i < r → b i < b (i+1)) →
      ((d ∣ F n s 0) ↔ (∀ i : ℕ, i < r →
        3 ^ (K (b i) (b (i+1))) * err (b i) +
        2 ^ (b (i+1) - b i) * err (b (i+1)) < d)))) := by
  dsimp only
  intro n s g r b _ br inc
  exact BlockGap.criterion g.1 g.2.1 g.2.2.1 g.2.2.2.1 r b br inc
