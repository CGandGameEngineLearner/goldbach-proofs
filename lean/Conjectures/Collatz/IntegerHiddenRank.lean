import Mathlib

/-!
# Detecting the starting position in a cyclic binary word

The rotation identities reuse our IntegerBlockGap and IntegerTagRecovery
proofs. A general finite-dimensional Hankel argument propagates proportionality
from a short initial window. The orthogonality bound follows by rank-nullity.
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

lemma one_step (n : ℕ) (s : Finset ℕ) (i : ℕ) :
    seg n s i (i+1) = if i % n ∈ s then {i} else ∅ := by
  have eq : Ico i (i+1) = {i} := by ext x; simp
  simp [seg,eq,filter_singleton]

@[simp] lemma total_empty : total ∅ = 0 := by simp [total]

@[simp] lemma total_single (i : ℕ) : total {i} = 2^i := by simp [total]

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


end IntTag


namespace CyclicDetect
open Finset Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- A sequence that factors through a finite-dimensional Hankel pairing
is identically zero if its first dim V entries vanish. -/
lemma hankel (f : ℕ → K) (v : ℕ → V) (L : ℕ → V →ₗ[K] K)
    (pair : ∀ i j, L i (v j) = f (i+j))
    (h : ∀ k < finrank K V, f k = 0) : ∀ k, f k = 0 := by
  by_contra! bad
  classical
  let t := Nat.find bad
  have nz : f t ≠ 0 := Nat.find_spec bad
  have z (i) (hi : i < t) : f i = 0 := by
    by_contra n
    exact (Nat.find_min bad hi) n
  have lin : LinearIndependent K (fun i : Fin (t+1) => v i.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    by_contra ne
    let B := univ.filter fun j => a j ≠ 0
    obtain ⟨m,hm,top⟩ := exists_max_image B Fin.val
      ⟨i,mem_filter.mpr ⟨mem_univ i,ne⟩⟩
    have p := congrArg (L (t-m.val)) ha
    rw [map_sum,map_zero] at p
    simp only [map_smul,smul_eq_mul,pair] at p
    rw [sum_eq_single m] at p
    · rw [Nat.sub_add_cancel (by omega)] at p
      exact mul_ne_zero (mem_filter.mp hm).2 nz p
    · intro j _ jm
      by_cases b : a j = 0
      · rw [b,zero_mul]
      have le := top j (mem_filter.mpr ⟨mem_univ _,b⟩)
      have lt : j.val ≠ m.val := fun e => jm (Fin.ext e)
      rw [z _ (by omega),mul_zero]
    · simp
  have Lm := lin.fintype_card_le_finrank
  rw [Fintype.card_fin] at Lm
  exact nz (h t Lm)
  
variable {n : ℕ}

abbrev row (w : ℕ → K) (t i : Fin n) := w ((i.val + t.val) % n)
abbrev space (n : ℕ) (w : ℕ → K) :=
  Submodule.span K (Set.range (row (n := n) w))
noncomputable abbrev dim (n : ℕ) (w : ℕ → K) := finrank K (space n w)

lemma propagate (hn : 0 < n) (w : ℕ → K) (hw : ∀ t, w (t % n) = w t)
    (i j : ℕ) (h : ∀ t < dim n w, w j * w (i+t) = w i * w (j+t)) :
    ∀ t, w j * w (i+t) = w i * w (j+t) := by
  let m (x : ℕ) : Fin n := ⟨x % n,Nat.mod_lt _ hn⟩
  let v : ℕ → space n w := fun t =>
    ⟨row w (m t),Submodule.subset_span (Set.mem_range_self _)⟩
  let L (a : ℕ) : space n w →ₗ[K] K :=
    { toFun := fun z => w j * z.val (m (i+a)) - w i * z.val (m (j+a))
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  have val (x t : ℕ) : (v t).val (m x) = w (x+t) := by
    change w ((x % n + t % n) % n) = _
    rw [← Nat.add_mod,hw]
  have e : ∀ a b, L a (v b) = w j * w (i+(a+b)) - w i * w (j+(a+b)) := by
    intro a b
    change w j * (v b).val _ - w i * (v b).val _ = _
    rw [val,val,add_assoc,add_assoc]
  have u := hankel (fun t => w j * w (i+t) - w i * w (j+t)) v L e
    (fun t ht => sub_eq_zero.mpr (h t ht))
  exact fun t => sub_eq_zero.mp (u t)

lemma rank_orthogonal (w : ℕ → K) (G : Set (Fin n → K))
    (orth : ∀ f ∈ G, ∀ t : Fin n, (∑ i : Fin n, row w t i * f i) = 0) :
    dim n w + finrank K (Submodule.span K G) ≤ n := by
  let A := Matrix.of (row (n := n) w)
  have le : Submodule.span K G ≤ LinearMap.ker A.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    intro f hf
    apply LinearMap.mem_ker.mpr
    ext t
    exact orth f hf t
  have eq : dim n w = A.rank := by
    rw [← Matrix.rank_transpose A,Matrix.rank_eq_finrank_span_cols]
    rfl
  rw [eq]
  refine (Nat.add_le_add_left (Submodule.finrank_mono le) _).trans ?_
  change finrank K (LinearMap.range A.mulVecLin) + finrank K (LinearMap.ker A.mulVecLin) ≤ n
  rw [LinearMap.finrank_range_add_finrank_ker]
  simp
end CyclicDetect


namespace CyclicDetect
open Finset Module
variable {n p : ℕ} {s : Finset ℕ} [Fact p.Prime]

lemma slide (f : ℕ → ZMod p) (period : ∀ i, f (i+n) = f i) (t : ℕ) :
    ∑ i ∈ range n, f (i+t) = ∑ i ∈ range n, f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := sum_range_succ (fun k => f (k+t)) n
    rw [sum_range_succ',add_comm n,period,zero_add,ih] at e
    simp only [show ∀ a : ℕ, a + t.succ = a + 1 + t from fun a => by omega]
    exact add_right_cancel e

abbrev tag (p : ℕ) (s : Finset ℕ) (t i : Fin n) : ZMod p :=
  if (i.val+t.val) % n ∈ s then 1 else 0

lemma orthog (hn : 0 < n) (w : ℕ → ℕ) (per : ∀ i, w (i % n) = w i)
    (hu : p ∣ ∑ i ∈ range n, w i)
    (ht : ∀ t < n, p ∣ (∑ i ∈ range n, if (i+t) % n ∈ s then w i else 0)) :
    dim n (fun i => (w i : ZMod p)) + finrank (ZMod p)
      (Submodule.span (ZMod p) (insert (fun _ : Fin n => (1 : ZMod p))
        (Set.range (tag (n := n) p s)))) ≤ n := by
  have pw (i : ℕ) : w (i+n) = w i := by
    rw [← per (i+n),Nat.add_mod_right,per]
  refine rank_orthogonal _ _ ?_
  rintro f (rfl | ⟨a,rfl⟩) t
  · have h := (ZMod.natCast_eq_zero_iff _ _).mpr hu
    rw [Nat.cast_sum,← slide (fun i => (w i : ZMod p)) (by intro i; rw [pw]) t.val,
      ← Fin.sum_univ_eq_sum_range] at h
    simpa only [row,per,mul_one] using h
  · let b := (a.val+n-t.val) % n
    let f (i : ℕ) := if (i+b) % n ∈ s then (w i : ZMod p) else 0
    have hf (i) : f (i+n) = f i := by
      unfold f
      rw [add_right_comm i n b,Nat.add_mod_right,pw]
    have h : ∑ i ∈ range n, f i = 0 := by
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr (ht b (Nat.mod_lt _ hn))
      simpa [f,Nat.cast_ite] using e
    rw [← slide f hf t.val,← Fin.sum_univ_eq_sum_range] at h
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    have e : (i.val+t.val+b) % n = (i.val+a.val) % n := by
      unfold b
      rw [Nat.add_mod_mod,show i.val+t.val+(a.val+n-t.val) = i.val+a.val+n by omega,
        Nat.add_mod_right]
    simp only [f,e,row,tag,per,mul_ite,mul_one,mul_zero]

lemma primitive
    (prim : ∀ h : ℕ, 0 < h → h < n → ∃ i < n, ¬ (i ∈ s ↔ (i+h) % n ∈ s))
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (all : ∀ t, (i+t) % n ∈ s ↔ (j+t) % n ∈ s) : i = j := by
  have no {x y : ℕ} (xy : x < y) (hy : y < n)
      (e : ∀ t, (x+t) % n ∈ s ↔ (y+t) % n ∈ s) : False := by
    obtain ⟨a,ha,bad⟩ := prim (y-x) (by omega) (by omega)
    have h := e (a+n-x)
    rw [show x + (a+n-x) = a+n by omega, show y+(a+n-x)=a+(y-x)+n by omega,
      Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt ha] at h
    exact bad h
  exact le_antisymm (le_of_not_gt (fun g => no g hi (fun t => (all t).symm)))
    (le_of_not_gt (fun g => no g hj all))


lemma runs (hn : 0 < n) (w : ℕ → ZMod p)
    (per : ∀ i, w (i % n) = w i) (nz : ∀ i, w i ≠ 0) (two : (2 : ZMod p) ≠ 0)
    (step : ∀ i : ℕ, 2*w (i+1) = (if i % n ∈ s then 3 else 1) * w i)
    (prim : ∀ h : ℕ, 0 < h → h < n → ∃ i < n, ¬ (i ∈ s ↔ (i+h) % n ∈ s)) :
    1 ≤ dim n w ∧ n ≤ 2^(dim n w-1) ∧
    ∀ i j : ℕ, i < n → j < n →
      (∀ a < dim n w-1, (i+a) % n ∈ s ↔ (j+a) % n ∈ s) → i = j := by
  have sep (i j : ℕ) (hi : i < n) (hj : j < n)
      (h : ∀ a < dim n w-1, (i+a) % n ∈ s ↔ (j+a) % n ∈ s) : i = j := by
    have prop (i j k : ℕ) : 2 * (w j * w (i+(k+1))) =
        (if (i+k) % n ∈ s then 3 else 1) * (w j * w (i+k)) := by
      rw [← add_assoc,mul_left_comm,step,mul_left_comm]
    have h0 (k : ℕ) (hk : k < dim n w) : w j * w (i+k) = w i * w (j+k) := by
      induction k with
      | zero => simp [mul_comm]
      | succ k ih =>
        apply mul_left_cancel₀ two
        rw [prop,prop j i,ih (by omega)]
        simp only [h k (by omega)]
    have all := propagate hn w per i j h0
    apply primitive prim hi hj
    intro t
    have m := prop i j t
    rw [all (t+1),prop j i,all t] at m
    have coeff := mul_right_cancel₀ (mul_ne_zero (nz i) (nz (j+t))) m
    have ne : (3:ZMod p) ≠ 1 := by
      intro e
      apply two
      linear_combination e
    by_cases x : (i+t) % n ∈ s <;> by_cases y : (j+t) % n ∈ s <;>
      simp [x,y,ne,Ne.symm ne] at coeff ⊢
  refine ⟨?_,?_,sep⟩
  · let a : Fin n := ⟨0,hn⟩
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨row w a,Submodule.subset_span (Set.mem_range_self _)⟩,?_⟩
    intro e
    exact nz _ (congrFun (congrArg Subtype.val e) a)
  · let F : Fin n → Fin (dim n w-1) → Bool := fun i a => decide ((i.val+a.val) % n ∈ s)
    have inj : Function.Injective F := by
      intro i j e
      refine Fin.ext (sep i.val j.val i.isLt j.isLt ?_)
      intro a ha
      simpa [F] using congrFun e ⟨a,ha⟩
    simpa using Fintype.card_le_of_injective F inj


open IntTag

lemma reduced (hn : 0 < n) (hs : s ⊆ range n) (hc : 0 < s.card) (hd : 3^s.card < 2^n)
    (h : p ∣ D n s / Nat.gcd (D n s) (value n s 0)) :
    let g := Nat.gcd (D n s) (value n s 0)
    let w (i) := (↑(value n s i / g) : ZMod p)
    (∀ i, w i ≠ 0) ∧ (2 : ZMod p) ≠ 0 ∧
    ∀ i, 2*w (i+1) = (if i % n ∈ s then 3 else 1) * w i := by
  intro g w
  let d := D n s
  have dp : 0 < d := Nat.sub_pos_of_lt hd
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ dp
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have pd : p ∣ d := dvd_trans h (Nat.div_dvd_of_dvd gd)
  have cp : Nat.Coprime d (3^s.card) := (Nat.coprime_sub_self_left hd.le).mpr
    (((by decide : Nat.Coprime 2 3).pow_left n).pow_right s.card)
  have c3 := cp.of_dvd_right (dvd_pow_self 3 hc.ne')
  have c2 : Nat.Coprime d 2 := by
    have hh := Nat.coprime_add_self_right.mpr cp
    rw [add_comm,show d + 3^s.card = 2^n from Nat.sub_add_cancel hd.le] at hh
    exact hh.of_dvd_right (dvd_pow_self _ hn.ne')
  have prime : p.Prime := Fact.out
  have inv {x} (cx : Nat.Coprime d x) : (x : ZMod p) ≠ 0 := by
    intro e
    exact prime.ne_one ((cx.of_dvd_left pd).eq_one_of_dvd
      ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have two : (2:ZMod p) ≠ 0 := by simpa using inv c2
  have three : (3:ZMod p) ≠ 0 := by simpa using inv c3
  have v (i) : g ∣ value n s i := by
    have t := (IntTag.step c2 hs hd (Nat.zero_le i)).dvd_iff gd
    exact ((c2.of_dvd_left gd).pow_right _).dvd_of_dvd_mul_left
      (t.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _))
  have norm (i : ℕ) : 2*w (i+1) = (if i % n ∈ s then 3 else 1) * w i := by
    have c : 3^(seg n s i (i+1)).card * (value n s i / g) ≡
        2^((i+1)-i) * (value n s (i+1) / g) [MOD p] := by
      apply Nat.ModEq.of_dvd h
      apply Nat.ModEq.mul_left_cancel' gp.ne'
      rw [mul_left_comm g,mul_left_comm g (2^_),Nat.mul_div_cancel' (v i),
        Nat.mul_div_cancel' (v _),Nat.mul_div_cancel' gd]
      exact IntTag.step c2 hs hd (Nat.le_succ i)
    have cast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr c
    unfold w
    rw [one_step] at cast
    split_ifs at cast ⊢ <;> simpa using cast.symm
  refine ⟨?_,two,norm⟩
  intro i
  induction i with
  | zero =>
    intro e
    have c := Nat.coprime_div_gcd_div_gcd (m := d) (n := value n s 0) gp
    exact prime.ne_one ((c.of_dvd_left h).eq_one_of_dvd
      ((ZMod.natCast_eq_zero_iff _ _).mp e))
  | succ i ih =>
    intro e
    have m := norm i
    rw [e,mul_zero] at m
    exact mul_ne_zero (by split <;> first | exact three | exact one_ne_zero) ih m.symm

end CyclicDetect



theorem Conjectures.Collatz.IntegerHiddenRank : (by
  classical
  exact ( let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    ∀ (n : ℕ) (s : Finset ℕ), Good n s →
      let g := Nat.gcd (D n s) (F n s 0);
      let w : ℕ → ℕ := fun i => F n s i / g;
      ∀ p : ℕ, ∀ hp : Nat.Prime p, p ∣ D n s / g →
      p ∣ (∑ i ∈ Finset.range n, w i) →
      (∀ t : ℕ, t < n → p ∣ (∑ i ∈ Finset.range n, if (i+t) % n ∈ s then w i else 0)) →
      letI : Fact (Nat.Prime p) := ⟨hp⟩;
      let row : Fin n → Fin n → ZMod p := fun t i => (w ((i.val + t.val) % n) : ZMod p);
      let tag : Fin n → Fin n → ZMod p := fun t i => if (i.val + t.val) % n ∈ s then 1 else 0;
      let r := Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range row));
      let d := Module.finrank (ZMod p) (Submodule.span (ZMod p) (insert (fun _ : Fin n => (1 : ZMod p)) (Set.range tag)));
      r + d ≤ n ∧ 1 ≤ r ∧ n ≤ 2 ^ (r-1) ∧
      ∀ i j : ℕ, i < n → j < n →
        (∀ a : ℕ, a < r-1 → ((i+a) % n ∈ s ↔ (j+a) % n ∈ s)) → i = j)) := by
  dsimp only
  intro n s g p hp h hu ht
  let _ : Fact p.Prime := ⟨hp⟩
  let w (i) := IntTag.value n s i / Nat.gcd (IntTag.D n s) (IntTag.value n s 0)
  have per (i : ℕ) : w (i % n) = w i := by
    have a : IntTag.pattern n s (i % n) = IntTag.pattern n s i := by
      ext t
      simp [IntTag.pattern,Nat.mod_add_mod]
    simp only [w,IntTag.value,a]
  obtain ⟨nz,two,recurs⟩ := CyclicDetect.reduced g.1 g.2.1 g.2.2.1 g.2.2.2.1 (p := p) h
  exact ⟨CyclicDetect.orthog (s := s) g.1 w per hu ht,
    CyclicDetect.runs (s := s) g.1 (fun i => (w i : ZMod p))
      (by intro i; rw [per]) nz two recurs g.2.2.2.2⟩
