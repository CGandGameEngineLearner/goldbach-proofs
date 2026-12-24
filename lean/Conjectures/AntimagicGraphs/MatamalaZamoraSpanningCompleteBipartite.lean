import Mathlib

/- Weighted complete bipartite graphs (Matamala and Zamora).
   https://repositorio.uchile.cl/handle/2250/152934
   We use a short chain of adjacent transpositions in the first three columns,
   followed by extension from a spanning bipartite subgraph. -/

namespace WeightedBipartite
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- A set with separation four forbids at most one in each block of three. -/
def Safe (D : Set ℤ) (x : ℤ) := x ∉ D

def Spaced (D : Set ℤ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x < y → x + 4 ≤ y

variable {D : Set ℤ} {x y : ℤ}

theorem pair (h : Spaced D) (d : x + 3 ≤ y) :
    ∃ k : ℕ, k ≤ 2 ∧ Safe D (x + k) ∧ Safe D (y - k) ∧ x + k < y - k := by
  by_cases a : x ∉ D ∧ y ∉ D
  · refine ⟨0,by decide,?_⟩
    simp only [Safe,Nat.cast_zero,add_zero,sub_zero]
    exact ⟨a.1,a.2,by omega⟩
  by_cases b : x + 1 ∉ D ∧ y - 1 ∉ D
  · refine ⟨1,by decide,?_⟩
    simp only [Safe,Nat.cast_one]
    exact ⟨b.1,b.2,by omega⟩
  push Not at a b
  refine ⟨2,by decide,?_⟩
  norm_num only [Nat.cast_ofNat]
  have z : (x ∈ D ∨ y ∈ D) ∧ (x+1 ∈ D ∨ y-1 ∈ D) := by
    constructor
    · exact or_iff_not_imp_left.mpr a
    · exact or_iff_not_imp_left.mpr b
  unfold Safe
  rcases z with ⟨hx|hy, hx'|hy'⟩
  · have := h _ hx _ hx' (by omega)
    omega
  · have := h _ hx _ hy' (by omega)
    refine ⟨fun k => ?_,fun k => ?_,by omega⟩
    · have := h _ hx _ k (by omega)
      omega
    · have := h _ k _ hy' (by omega)
      omega
  · have := h _ hx' _ hy (by omega)
    refine ⟨fun k => ?_,fun k => ?_,by omega⟩
    · have := h _ hx' _ k (by omega)
      omega
    · have := h _ k _ hy (by omega)
      omega
  · have := h _ hy' _ hy (by omega)
    omega

def shifted (R : ℕ → ℤ) (k : ℕ → ℕ) (i : ℕ) := R i - (k i : ℤ) + k (i+1)

theorem initial (h : Spaced D) (R : ℕ → ℤ) (m : ℕ) :
    ∃ k : ℕ → ℕ, k 0 = 0 ∧ (∀ i, k i ≤ 1) ∧ ∀ i < m, Safe D (shifted R k i) := by
  induction m with
  | zero => exact ⟨fun _ => 0,rfl,fun _ => Nat.zero_le _,by simp⟩
  | succ m ih =>
    obtain ⟨k,k0,b,s⟩ := ih
    let x := R m - k m
    obtain ⟨a,ha,hx⟩ : ∃ a : ℕ, a ≤ 1 ∧ Safe D (x + a) := by
      by_cases t : x ∈ D
      · refine ⟨1,le_rfl,?_⟩
        simp only [Safe,Nat.cast_one]
        intro nx
        have := h _ t _ nx (by omega)
        omega
      · exact ⟨0,by decide,by simpa [Safe] using t⟩
    let q (i : ℕ) := if i = m+1 then a else k i
    refine ⟨q,by simp [q,k0],fun i => ?_,?_⟩
    · dsimp [q]
      split <;> first | exact ha | exact b i
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · simpa [shifted,q,x] using hx
    · simpa [shifted,q,lt.ne,show i ≠ m+1 by omega,show i+1 ≠ m+1 by omega] using s i lt

structure Legal (r : ℕ) (k : ℕ → ℕ) : Prop where
  low : k 0 = 0
  high : k r = 0
  small : ∀ i < r, k i ≤ 2 ∧ (i+1 < r → k i ≤ 1)

theorem offsets (h : Spaced D) {r : ℕ} (hr : 2 ≤ r) (R : ℕ → ℤ)
    (gap : ∀ i, i+1 < r → R i + 3 ≤ R (i+1)) :
    ∃ k : ℕ → ℕ, Legal r k ∧ (∀ i < r, Safe D (shifted R k i)) ∧
      StrictMono (fun i : Fin r => shifted R k i.val) := by
  obtain ⟨m,em⟩ : ∃ m : ℕ, r = m+2 := ⟨r-2,by omega⟩
  subst r
  obtain ⟨u,u0,ub,us⟩ := initial h R m
  obtain ⟨v,hv,h1,h2,h3⟩ := pair (x := R m - u m) (y := R (m+1)) h (by
    have := gap m (by omega)
    omega)
  let k (i : ℕ) := if i ≤ m then u i else if i = m+1 then v else 0
  have ka (i : ℕ) (hi : i ≤ m) : k i = u i := if_pos hi
  have kb : k (m+1) = v := by simp [k]
  have kc : k (m+2) = 0 := by simp [k]
  refine ⟨k,⟨by simp [k,u0],kc,?_⟩,?_,?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · rw [kb]
      omega
    rw [ka i (by omega)]
    have := ub i
    omega
  · intro i hi
    unfold shifted
    by_cases g : i < m
    · rw [ka i (by omega),ka (i+1) (by omega)]
      exact us i g
    rcases (show i = m ∨ i = m+1 by omega) with e|e
    · rw [e,ka m le_rfl,kb]
      exact h1
    rw [e,kb,kc,Nat.cast_zero,add_zero]
    exact h2
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change shifted R k i.val < shifted R k (i.val+1)
    unfold shifted
    by_cases g : i.val < m
    · have b := gap i.val (by omega)
      rw [ka (i.val+1) (by omega)]
      have := ub (i.val+1)
      omega
    have e : i.val = m := by omega
    rw [e,ka _ le_rfl,kb,kc,Nat.cast_zero,add_zero]
    exact h3

def move (k : ℕ → ℕ) (i j : ℕ) : Prop :=
  (0 < k i ∧ j = i % 2) ∨ (k i = 2 ∧ j = 2)

theorem single {r : ℕ} {k : ℕ → ℕ} (L : Legal r k) (i j : ℕ) (b : i+1 < r) :
    ¬ (move k i j ∧ move k (i+1) j) := by
  have := (L.small i (by omega)).2 b
  unfold move
  omega

def permVal (k : ℕ → ℕ) (i j : ℕ) :=
  if move k i j then i-1 else if move k (i+1) j then i+1 else i

variable {r s : ℕ} {k : ℕ → ℕ}

def perm (L : Legal r k) (j : ℕ) : Equiv.Perm (Fin r) :=
  let f (i : Fin r) : Fin r := ⟨permVal k i.val j,by
    have := L.high
    have := L.low
    dsimp [permVal]
    split_ifs with a b
    · omega
    · by_contra! e
      have t : i.val + 1 = r := by omega
      unfold move at b
      rw [t,L.high] at b
      omega
    · omega⟩
  Function.Involutive.toPerm f (by
    intro i
    apply Fin.ext
    change permVal k (permVal k i.val j) j = i.val
    by_cases a : move k i.val j
    · have pi : 0 < i.val := by
        by_contra! e
        unfold move at a
        rw [show i.val = 0 by omega,L.low] at a
        omega
      have e : i.val - 1 + 1 = i.val := by omega
      have n : ¬ move k (i.val-1) j := by
        intro y
        exact single L _ _ (by rw [e]; exact i.isLt) ⟨y,e.symm ▸ a⟩
      simp only [permVal,if_pos a,if_neg n,e]
    by_cases b : move k (i.val+1) j
    · simp only [permVal,if_neg a,if_pos b,Nat.add_sub_cancel]
    · simp only [permVal,if_neg a,if_neg b])

def bump (k : ℕ → ℕ) (i j : ℕ) : ℤ := if move k i j then 1 else 0

theorem bumps (hs : 3 ≤ s) (i : ℕ) (hi : k i ≤ 2) :
    ∑ j : Fin s, bump k i j.val = (k i : ℤ) := by
  let a : Fin s := ⟨i % 2,by omega⟩
  let b : Fin s := ⟨2,by omega⟩
  have ia (x : Fin s) : ∑ j : Fin s, (if x = j then (1:ℤ) else 0) = 1 :=
    Fintype.sum_ite_eq x (fun _ => (1:ℤ))
  have ma (j : Fin s) : a = j ↔ j.val = i % 2 := by simp [a,Fin.ext_iff,eq_comm]
  have mb (j : Fin s) : b = j ↔ j.val = 2 := by simp [b,Fin.ext_iff,eq_comm]
  rcases (show k i = 0 ∨ k i = 1 ∨ k i = 2 by omega) with e|e|e
  · simp [bump,move,e]
  · rw [e,Nat.cast_one,← ia a]
    exact sum_congr rfl fun j _ => by simp [ma j,bump,move,e]
  · have q : ∀ j : Fin s, bump k i j.val =
        (if a = j then (1:ℤ) else 0) + (if b = j then 1 else 0) := by
      intro j
      simp only [ma,mb]
      unfold bump move
      split_ifs <;> omega
    simp_rw [q]
    rw [sum_add_distrib,ia,ia,e]
    norm_num

theorem permFormula (L : Legal r k) (i : Fin r) (j : Fin s) :
    ((perm L j.val i).val : ℤ) = i.val - bump k i.val j.val + bump k (i.val+1) j.val := by
  change (permVal k i.val j.val : ℤ) = _
  have h : ¬(move k i.val j.val ∧ move k (i.val+1) j.val) := by
    by_cases b : i.val+1 < r
    · exact single L _ _ b
    rw [show i.val+1 = r by omega]
    simp [move,L.high]
  have z : i.val = 0 → ¬ move k i.val j.val := by
    intro e
    simp [move,e,L.low]
  by_cases a : move k i.val j.val
  · have nz : i.val ≠ 0 := fun t => z t a
    have n : ¬move k (i.val+1) j.val := fun t => h ⟨a,t⟩
    simp [permVal,bump,a,n]
    omega
  by_cases b : move k (i.val+1) j.val <;> simp [permVal,bump,a,b]

def label (L : Legal r k) (i : Fin r) (j : Fin s) :=
  r*j.val + (perm L j.val i).val + 1

theorem inside (L : Legal r k) (i : Fin r) (j : Fin s) :
    1 ≤ label L i j ∧ label L i j ≤ r*s := by
  have h := Nat.mul_le_mul_left r (show j.val+1 ≤ s from j.isLt)
  rw [Nat.mul_add,Nat.mul_one] at h
  have := (perm L j.val i).isLt
  unfold label
  omega

theorem unique (L : Legal r k) {i a : Fin r} {j b : Fin s}
    (e : label L i j = label L a b) : i = a ∧ j = b := by
  have sub (u : Fin r) (v w : Fin s) (h : v < w) (p : Fin r) : label L u v < label L p w := by
    have ht := Nat.mul_le_mul_left r (show v.val+1 ≤ w.val from h)
    rw [Nat.mul_add,Nat.mul_one] at ht
    have := (perm L v.val u).isLt
    unfold label
    omega
  have jn : j = b := by
    rcases lt_trichotomy j b with h|h|h
    · exact ((sub i j b h a).ne e).elim
    · exact h
    · exact ((sub a b j h i).ne e.symm).elim
  subst b
  refine ⟨(perm L j.val).injective (Fin.ext ?_),rfl⟩
  unfold label at e
  omega

def R (s : ℕ) (a : Fin r → ℤ) (i : ℕ) :=
  (if h : i < r then a ⟨i,h⟩ else 0) +
    (∑ j : Fin s, ((r : ℤ) * j.val + 1)) + (s : ℤ)*i

def C (r : ℕ) (b : Fin s → ℤ) (j : Fin s) :=
  b j + (∑ i : Fin r, ((i.val : ℤ) + 1)) + (r : ℤ)^2*j.val

theorem gapR {a : Fin r → ℤ} (ha : Monotone a) (hs : 3 ≤ s)
    (i : ℕ) (h : i+1 < r) : R s a i + 3 ≤ R s a (i+1) := by
  have hi : i < r := by omega
  have t := ha (show (⟨i,hi⟩ : Fin r) ≤ ⟨i+1,h⟩ from Nat.le_succ _)
  simp only [R,dif_pos hi,dif_pos h,Nat.cast_add,Nat.cast_one]
  linarith

theorem gapC {b : Fin s → ℤ} (hb : Monotone b) (hr : 2 ≤ r)
    {j l : Fin s} (e : j < l) : C r b j + 4 ≤ C r b l := by
  have h := hb e.le
  have u : (4:ℤ) ≤ (r:ℤ)^2 := by nlinarith
  have d : (1:ℤ) ≤ (l.val:ℤ)-j.val := by omega
  have m := mul_le_mul u d (by decide : (0:ℤ) ≤ 1) (by positivity)
  unfold C
  linarith

theorem row (L : Legal r k) (hs : 3 ≤ s) (a : Fin r → ℤ) (i : Fin r) :
    a i + (∑ j : Fin s, (label L i j : ℤ)) = shifted (R s a) k i.val := by
  have bound (x : ℕ) (h : x ≤ r) : k x ≤ 2 := by
    rcases h.eq_or_lt with e|e
    · rw [e,L.high]; decide
    exact (L.small x e).1
  have f (j : Fin s) : (label L i j : ℤ) =
      ((r:ℤ)*j.val + 1) + i.val - bump k i.val j.val + bump k (i.val+1) j.val := by
    unfold label
    push_cast
    rw [permFormula]
    ring
  simp_rw [f]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,bumps hs _ (bound _ i.isLt.le),
      bumps hs _ (bound _ i.isLt), sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [shifted,R,dif_pos i.isLt]
  ring

theorem col (L : Legal r k) (b : Fin s → ℤ) (j : Fin s) :
    b j + (∑ i : Fin r, (label L i j : ℤ)) = C r b j := by
  have f (i : Fin r) : (label L i j : ℤ) =
      (((perm L j.val i).val:ℤ)+1) + (r:ℤ)*j.val := by
    unfold label
    push_cast
    ring
  simp_rw [f]
  rw [sum_add_distrib, Equiv.sum_comp (perm L j.val) (fun i => (i.val:ℤ) + 1),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold C
  ring

theorem matrix (hr : 2 ≤ r) (hs : 3 ≤ s) (a : Fin r → ℤ) (b : Fin s → ℤ) :
    ∃ F : Fin r → Fin s → ℕ, (∀ i j, 1 ≤ F i j ∧ F i j ≤ r*s) ∧
      (∀ i j x y, F i j = F x y → i = x ∧ j = y) ∧
      Function.Injective (fun i => a i + ∑ j, (F i j : ℤ)) ∧
      Function.Injective (fun j => b j + ∑ i, (F i j : ℤ)) ∧
      ∀ i j, a i + (∑ l, (F i l : ℤ)) ≠ b j + (∑ t, (F t j : ℤ)) := by
  let u := Tuple.sort a
  let v := Tuple.sort b
  let A := a ∘ u
  let B := b ∘ v
  have ha : Monotone A := Tuple.monotone_sort a
  have hb : Monotone B := Tuple.monotone_sort b
  have inc : StrictMono (C r B) := by
    intro i j k
    have := gapC hb hr k
    omega
  have sep : Spaced (Set.range (C r B)) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact gapC hb hr (inc.lt_iff_lt.mp h)
  obtain ⟨k,L,ok,up⟩ := offsets sep hr _ (gapR ha hs)
  let F (i : Fin r) (j : Fin s) := label L (u.symm i) (v.symm j)
  have rt (i : Fin r) : a i + (∑ j, (F i j : ℤ)) = shifted (R s A) k (u.symm i).val := by
    unfold F
    rw [Equiv.sum_comp v.symm (fun j => (label L (u.symm i) j : ℤ))]
    simpa [A] using row L hs A (u.symm i)
  have ct (j : Fin s) : b j + (∑ i, (F i j : ℤ)) = C r B (v.symm j) := by
    unfold F
    rw [Equiv.sum_comp u.symm (fun i => (label L i (v.symm j) : ℤ))]
    simpa [B] using col L B (v.symm j)
  refine ⟨F,fun i j => inside L _ _,?_,?_,?_,?_⟩
  · intro i j x y e
    obtain ⟨h,g⟩ := unique L e
    exact ⟨u.symm.injective h,v.symm.injective g⟩
  · intro i j e
    dsimp only at e
    rw [rt,rt] at e
    exact u.symm.injective (up.injective e)
  · intro i j e
    dsimp only at e
    rw [ct,ct] at e
    exact v.symm.injective (inc.injective e)
  · intro i j
    rw [rt,ct]
    intro e
    exact ok _ (u.symm i).isLt ⟨_,e.symm⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Weighted (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ w : V → ℤ, ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v => w v + ∑ e ∈ G.incidenceFinset v, (f e : ℤ))

theorem pasted {α : Type} [DecidableEq α] {A E : Finset α} (hs : A ⊆ E)
    (f : α → ℕ) (hf : Set.InjOn f (A : Set α)) (hlo : ∀ x ∈ A, 1 ≤ f x ∧ f x ≤ A.card)
    (hg : Set.InjOn f (↑(E \ A) : Set α)) (hhi : ∀ x ∈ E \ A, A.card < f x ∧ f x ≤ E.card) :
    Set.BijOn f (E : Set α) (↑(Icc 1 E.card) : Set ℕ) := by
  have m : Set.MapsTo f (E : Set α) (↑(Icc 1 E.card) : Set ℕ) := by
    intro x hx
    apply mem_Icc.mpr
    by_cases h : x ∈ A
    · exact ⟨(hlo x h).1,(hlo x h).2.trans (card_le_card hs)⟩
    have := hhi x (mem_sdiff.mpr ⟨hx,h⟩)
    omega
  have i : Set.InjOn f (E : Set α) := by
    intro x hx y hy e
    by_cases a : x ∈ A
    · by_cases b : y ∈ A
      · exact hf a b e
      have := hhi y (mem_sdiff.mpr ⟨hy,b⟩)
      have := hlo x a
      omega
    have u := mem_sdiff.mpr ⟨show x ∈ E from hx,a⟩
    by_cases b : y ∈ A
    · have := hhi x u
      have := hlo y b
      omega
    exact hg u (mem_sdiff.mpr ⟨hy,b⟩) e
  exact ⟨m,i,Finset.surjOn_of_injOn_of_card_le _ m i (by simp [Nat.card_Icc])⟩

theorem via (hr : 2 ≤ r) (hs : 3 ≤ s) (x : Fin r → V) (y : Fin s → V)
    (ix : Function.Injective x) (iy : Function.Injective y) (dis : ∀ i j, x i ≠ y j)
    (cov : ∀ v, (∃ i, x i = v) ∨ (∃ j, y j = v)) (adj : ∀ i j, G.Adj (x i) (y j)) :
    Weighted G := by
  intro w
  let e (p : Fin r × Fin s) := s(x p.1,y p.2)
  have inj : Function.Injective e := by
    intro p q h
    rcases Sym2.eq_iff.mp h with h|h
    · exact Prod.ext (ix h.1) (iy h.2)
    exact (dis _ _ h.1).elim
  let E := G.edgeFinset
  let A := univ.image e
  let H := E \ A
  have card : A.card = r*s := by
    simpa [A,card_image_of_injective _ inj] using
      (show (univ : Finset (Fin r × Fin s)).card = r*s by simp)
  have sub : A ⊆ E := by
    intro z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
    exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (adj i j))
  let g (z : Sym2 V) := if h : z ∈ H then A.card + (H.equivFin ⟨z,h⟩).val + 1 else 0
  let w' (v : V) := w v + ∑ z ∈ H, if v ∈ z then (g z : ℤ) else 0
  obtain ⟨F,ran,uniq,rows,cols,apart⟩ := matrix hr hs (w' ∘ x) (w' ∘ y)
  let f := Function.extend e (fun p => F p.1 p.2) g
  have val (p : Fin r × Fin s) : f (e p) = F p.1 p.2 := inj.extend_apply _ _ _
  have extra (z : Sym2 V) (hz : z ∈ H) : f z = g z := by
    apply Function.extend_apply'
    rintro ⟨p,rfl⟩
    exact (mem_sdiff.mp hz).2 (mem_image_of_mem e (mem_univ p))
  refine ⟨f,?_,?_⟩
  · rw [← coe_edgeFinset,← coe_Icc]
    apply pasted sub f
    · intro u hu t ht eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      rw [val,val] at eq
      have k := uniq _ _ _ _ eq
      exact congrArg e (Prod.ext k.1 k.2)
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      rw [val,card]
      exact ran _ _
    · intro u hu v hv eq
      rw [extra u hu,extra v hv] at eq
      change u ∈ H at hu
      change v ∈ H at hv
      dsimp [g] at eq
      rw [dif_pos hu,dif_pos hv] at eq
      have h : (H.equivFin ⟨u,hu⟩).val = (H.equivFin ⟨v,hv⟩).val := by omega
      exact congrArg Subtype.val (H.equivFin.injective (Fin.ext h))
    · intro z hz
      rw [extra z hz]
      dsimp only [g]
      rw [dif_pos hz]
      have h : (H.equivFin ⟨z,hz⟩).val < H.card := Fin.isLt _
      have l : H.card + A.card = E.card := card_sdiff_add_card_eq_card sub
      omega
  · let amt (v : V) := w v + ∑ z ∈ G.incidenceFinset v, (f z : ℤ)
    have formula (v : V) : amt v = w' v +
        ∑ p : Fin r × Fin s, if v ∈ e p then (F p.1 p.2 : ℤ) else 0 := by
      dsimp only [amt,w']
      rw [G.incidenceFinset_eq_filter,sum_filter,← sum_sdiff sub,← add_assoc]
      congr 1
      · apply congrArg (w v + ·)
        refine sum_congr rfl fun z hz => ?_
        rw [extra z hz]
      · unfold A
        rw [sum_image inj.injOn]
        exact sum_congr rfl fun p _ => by rw [val]
    have left (i) : amt (x i) = (w' ∘ x) i + ∑ j, (F i j : ℤ) := by
      rw [formula,Fintype.sum_prod_type]
      simp [e,Sym2.mem_iff,dis,ix.eq_iff]
    have right (j) : amt (y j) = (w' ∘ y) j + ∑ i, (F i j : ℤ) := by
      have d (j i) := (dis i j).symm
      rw [formula,Fintype.sum_prod_type]
      simp [e,Sym2.mem_iff,d,iy.eq_iff]
    intro u v h
    change amt u = amt v at h
    rcases cov u with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cov v with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [left,left] at h
      exact congrArg x (rows h)
    · rw [left,right] at h
      exact (apart i j h).elim
    · rw [right,left] at h
      exact (apart j i h.symm).elim
    · rw [right,right] at h
      exact congrArg y (cols h)

theorem general (X Y : Finset V) (d : Disjoint X Y) (c : X ∪ Y = univ)
    (l : 2 ≤ X.card) (u : 3 ≤ Y.card) (h : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    Weighted G := by
  let x (i : Fin X.card) := (X.equivFin.symm i).val
  let y (j : Fin Y.card) := (Y.equivFin.symm j).val
  have a (i) : x i ∈ X := (X.equivFin.symm i).property
  have b (j) : y j ∈ Y := (Y.equivFin.symm j).property
  refine via l u x y (fun i j e => X.equivFin.symm.injective (Subtype.ext e))
    (fun i j e => Y.equivFin.symm.injective (Subtype.ext e)) ?_ ?_ (fun i j => h _ (a i) _ (b j))
  · intro i j e
    exact disjoint_left.mp d (a i) (e.symm ▸ b j)
  · intro v
    have hv : v ∈ X ∪ Y := c.symm ▸ mem_univ v
    rcases mem_union.mp hv with hx|hy
    · left
      exact ⟨X.equivFin ⟨v,hx⟩,by simp [x]⟩
    · right
      exact ⟨Y.equivFin ⟨v,hy⟩,by simp [y]⟩

end
end WeightedBipartite

open WeightedBipartite SimpleGraph

theorem Conjectures.AntimagicGraphs.MatamalaZamoraSpanningCompleteBipartite : (
by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsWeightedZeroAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∀ w : V → ℤ,
        ∃ f : (Sym2 V → ℕ),
          Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
          Function.Injective (fun v : V => w v + ∑ e ∈ G.incidenceFinset v, (f e : ℤ))
  let HasSpanningCompleteBipartite : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ X Y : Finset V,
        Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
        2 ≤ X.card ∧ 2 ≤ Y.card ∧ 3 ≤ max X.card Y.card ∧
        ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y
  exact
    (∀ (r s : ℕ) [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj],
      2 ≤ r → r ≤ s → 3 ≤ s →
      IsWeightedZeroAntimagic (completeBipartiteGraph (Fin r) (Fin s))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasSpanningCompleteBipartite G → IsWeightedZeroAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasSpanningCompleteBipartite G → IsAntimagic G)
) := by
  intro AM W H
  have allGraphs : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], H G → W G := by
    rintro V ft de G da ⟨X,Y,d,c,l,u,m,h⟩
    rcases le_max_iff.mp m with mx|my
    · exact general Y X d.symm (by rw [Finset.union_comm,c]) u mx
        fun y hy x hx => (h x hx y hy).symm
    · exact general X Y d c l my h
  refine ⟨?_,allGraphs,?_⟩
  · intro r s da hr _ hs
    apply via hr hs Sum.inl Sum.inr (fun _ _ => Sum.inl.inj) (fun _ _ => Sum.inr.inj)
    · simp
    · rintro (a|b)
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr ⟨b,rfl⟩
    · intro i j
      simp
  · intro V ft de G da h
    obtain ⟨f,b,hi⟩ := allGraphs V G h (fun _ => 0)
    refine ⟨f,b,?_⟩
    intro x y e
    apply hi
    dsimp only at e ⊢
    simpa using congrArg (Nat.cast : ℕ → ℤ) e
