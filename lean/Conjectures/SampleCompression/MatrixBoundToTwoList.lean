import Mathlib
import Conjectures.SampleCompression.GeneralWeakVoteMerging

/- HM3, based on the task brief by 百合园. We bound accessible rows by induction
   and use the verified general weak-vote merging theorem. For amplification
   we use three binary products. Whenever the first marginal fails at a column,
   condition on success at that column and project to the second marginal. -/

namespace HSMatrix

open scoped Classical

def Valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
  ∃ z ∈ R, E z = ∅

def Read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
  i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)

def Win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
    (∀ i, U i ⊆ K ∧ Read X R E (U i) (r i)) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
             if strict then e < 1/2 else e ≤ 1/2

def Bound (c : ℕ) := ∀ b : ℕ, ∀ (X : Type) [Fintype X] (R : Finset ℕ) (E : ℕ → Finset X),
    Valid X R E → R.card ≤ 2^b →
    ∃ K : Finset X, K.card ≤ c*b ∧ Win X R E K false

def Good (p : ℝ) (c : ℕ) := ∀ b : ℕ, ∀ (X : Type) [Fintype X] (R : Finset ℕ) (E : ℕ → Finset X),
    Valid X R E → R.card ≤ 2^b →
    ∃ K : Finset X, K.card ≤ c*b ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ Read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, p ≤ ∑ i, if x ∈ E (r i) then 0 else w i

theorem first {X : Type} (R : Finset ℕ) (E : ℕ → Finset X) (h : Valid X R E) (U : Finset X) :
    ∃ i, Read X R E U i := by
  classical
  obtain ⟨z,hz,he⟩ := h
  let F := R.filter (fun j => Disjoint U (E j))
  have hn : F.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, by rw [he]; simp⟩⟩
  obtain ⟨hi,hgood⟩ := Finset.mem_filter.mp (F.min'_mem hn)
  exact ⟨F.min' hn, hi, hgood, fun j hj hlt hd =>
    (not_le_of_gt hlt) (F.min'_le _ (Finset.mem_filter.mpr ⟨hj,hd⟩))⟩

end HSMatrix

namespace HSMatrix

def Thin : Prop := (by
  classical
  exact ∀ (Y : Type) [DecidableEq Y] (R : Finset ℕ) (E : ℕ → Finset Y)
    (q z : ℕ), z ∈ R → E z = ∅ → (∀ i ∈ R, (E i).card ≤ 2) →
    ∃ T ⊆ R, z ∈ T ∧ T.card ≤ 2*(q+1)*(q+1)+2 ∧
      ∀ (U : Finset Y), U.card ≤ q → ∀ i : ℕ,
        (i ∈ R ∧ Disjoint (E i) U ∧ ∀ j ∈ R, j < i → ¬ Disjoint (E j) U) ↔
        (i ∈ T ∧ Disjoint (E i) U ∧ ∀ j ∈ T, j < i → ¬ Disjoint (E j) U))

def Merge : Prop := (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let votes {X : Type} (L : Finset (X × Bool) → X → Bool)
      (S : Finset (X × Bool)) (m : ℕ) : Prop :=
    ∃ K ⊆ S, K.card ≤ m ∧ ∃ v : Finset (X × Bool) → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ v U) ∧ (∑ U ∈ K.powerset, v U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset,
        if decide (L U p.1 = p.2) = true then v U else 0
  exact ∃ B : ℕ, 1 ≤ B ∧ ∀ (X : Type) [Finite X] (I : Type) [Fintype I] [Nonempty I] (k : ℕ),
    1 ≤ k → Fintype.card I ≤ 2^(2*k) →
    ∀ (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool),
      ∃ L : Finset (X × Bool) → X → Bool, proper H L ∧
        ∀ S C : Finset (X × Bool), real H S → C ⊆ S → C.card ≤ k →
          ∀ (F : Finset (I × Finset (X × Bool))) (w : I × Finset (X × Bool) → ℝ),
            (∀ x ∈ F, x.2 ⊆ C ∧ D x.1 x.2 ∈ H ∧ fits (D x.1 x.2) x.2) →
            (∀ x ∈ F, 0 ≤ w x) → (∑ x ∈ F, w x) = 1 →
            (∀ p ∈ S, (∑ x ∈ F, if D x.1 x.2 p.1 = p.2 then 0 else w x) ≤ 1/8) →
            votes L S (B*k))

end HSMatrix

namespace HSMatrix
open scoped Classical

/- Pairing two copies of an ordered matrix, a row is first on a message
   exactly when its two components are first on their projections. -/
theorem pair_step (c : ℕ) (p : ℝ) (hp : 0 < p) (H : Good (p^2) c) :
    Good p (2*c) := by
  classical
  intro b X _ R E valid small
  obtain ⟨z,hz,he⟩ := valid
  let s := R.max' ⟨z,hz⟩ + 1
  have lt {i : ℕ} (h : i ∈ R) : i < s := Nat.lt_succ_of_le (R.le_max' i h)
  let e (a : ℕ × ℕ) := a.2 + s*a.1
  let A (n : ℕ) := n / s
  let B (n : ℕ) := n % s
  have fst (i j : ℕ) (hj : j ∈ R) : A (e (i,j)) = i := by
    have hs : 0 < s := (Nat.zero_le j).trans_lt (lt hj)
    simp only [A,e,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt (lt hj),zero_add]
  have snd (i j : ℕ) (hj : j ∈ R) : B (e (i,j)) = j := by
    simp only [B,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt hj)]
  let T := (R ×ˢ R).image e
  have mk (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) : e (i,j) ∈ T :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩
  let G (n : ℕ) := Finset.univ.filter (fun a : X × X => a.1 ∈ E (A n) ∨ a.2 ∈ E (B n))
  have g (x y : X) (n : ℕ) : (x,y) ∈ G n ↔ x ∈ E (A n) ∨ y ∈ E (B n) := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
  have vt : Valid (X × X) T G := by
    refine ⟨e (z,z), mk z z hz hz, Finset.eq_empty_of_forall_notMem ?_⟩
    rintro ⟨x,y⟩
    simp only [g,fst z z hz,snd z z hz,he,Finset.notMem_empty,or_self,not_false_eq_true]
  have st : T.card ≤ 2^(b+b) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_add]
    exact Nat.mul_le_mul small small
  have dis (V : Finset (X × X)) (n : ℕ) :
      Disjoint V (G n) ↔ Disjoint (V.image Prod.fst) (E (A n)) ∧
                         Disjoint (V.image Prod.snd) (E (B n)) := by
    simp only [Finset.disjoint_left]
    constructor
    · intro h
      constructor
      · intro x hx hx'
        obtain ⟨⟨a,b'⟩,hab,rfl⟩ := Finset.mem_image.mp hx
        exact h hab ((g a b' n).mpr (Or.inl hx'))
      · intro y hy hy'
        obtain ⟨⟨a,b'⟩,hab,rfl⟩ := Finset.mem_image.mp hy
        exact h hab ((g a b' n).mpr (Or.inr hy'))
    · rintro ⟨h₁,h₂⟩ ⟨x,y⟩ hxy hG
      exact ((g x y n).mp hG).elim (h₁ (Finset.mem_image_of_mem Prod.fst hxy))
        (h₂ (Finset.mem_image_of_mem Prod.snd hxy))
  have proj (V : Finset (X × X)) (n : ℕ) (hn : Read _ T G V n) :
      Read X R E (V.image Prod.fst) (A n) ∧ Read X R E (V.image Prod.snd) (B n) := by
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hn.1
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have di := (dis _ _).mp hn.2.1
    rw [fst i j hj,snd i j hj] at di ⊢
    constructor
    · refine ⟨hi,di.1,?_⟩
      intro k hk hki hd
      have rel : e (k,j) < e (i,j) := Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left hki ((Nat.zero_le j).trans_lt (lt hj))) _
      apply hn.2.2 _ (mk k j hk hj) rel
      rw [dis, fst k j hj, snd k j hj]
      exact ⟨hd,di.2⟩
    · refine ⟨hj,di.2,?_⟩
      intro k hk hkj hd
      have rel : e (i,k) < e (i,j) := Nat.add_lt_add_right hkj _
      apply hn.2.2 _ (mk i k hi hk) rel
      rw [dis, fst i k hk, snd i k hk]
      exact ⟨di.1,hd⟩
  obtain ⟨K,hK,I,inst,w,U,r,hR,hw,sw,good⟩ := H (b+b) _ T G vt st
  have bd : K.card ≤ 2*c*b := by rw [mul_assoc 2]; rw [Nat.mul_add] at hK; omega
  by_cases ok : ∀ x : X, p ≤ ∑ i, if x ∈ E (A (r i)) then 0 else w i
  · refine ⟨K.image Prod.fst,Finset.card_image_le.trans bd,I,inst,w,
        fun i => (U i).image Prod.fst, fun i => A (r i), ?_,hw,sw,ok⟩
    exact fun i => ⟨Finset.image_mono Prod.fst (hR i).1,(proj _ _ (hR i).2).1⟩
  push Not at ok
  obtain ⟨x,hx⟩ := ok
  let v (i : I) := if x ∈ E (A (r i)) then 0 else w i
  let m := ∑ i, v i
  have aux (y : X) : p^2 ≤ ∑ i, if y ∈ E (B (r i)) then 0 else v i := by
    refine (good (x,y)).trans ?_
    refine le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))
    by_cases h : y ∈ E (B (r i)) <;> simp [g,h,v]
  have pos (i : I) : 0 ≤ v i := by unfold v; split <;> simp [hw]
  have hm : 0 < m := by
    refine (pow_pos hp 2).trans_le ((aux x).trans ?_)
    exact Finset.sum_le_sum fun i _ => by split <;> simp [pos]
  refine ⟨K.image Prod.snd,Finset.card_image_le.trans bd,I,inst,fun i => v i / m,
    fun i => (U i).image Prod.snd, fun i => B (r i), ?_,
    fun i => div_nonneg (pos i) hm.le,?_,?_⟩
  · exact fun i => ⟨Finset.image_mono Prod.snd (hR i).1,(proj _ _ (hR i).2).2⟩
  · rw [← Finset.sum_div]
    exact div_self hm.ne'
  · intro y
    have Hm : m < p := hx
    calc
      p ≤ (∑ i, if y ∈ E (B (r i)) then 0 else v i) / m := by
        rw [le_div_iff₀ hm]
        exact (mul_le_mul_of_nonneg_left Hm.le hp.le).trans ((sq p).symm.le.trans (aux y))
      _ = _ := by simp only [Finset.sum_div,ite_div,zero_div]

theorem amplify {c : ℕ} (h : Bound c) : Good (7/8) (2*(2*(2*c))) := by
  classical
  apply pair_step _ _ (by norm_num)
  apply pair_step _ _ (by norm_num)
  apply pair_step _ _ (by norm_num)
  intro b X _ R E valid small
  obtain ⟨K,hK,I,inst,w,U,r,hR,hw,sw,on⟩ := h b X R E valid small
  refine ⟨K,hK,I,inst,w,U,r,hR,hw,sw,?_⟩
  intro x
  have ex : (∑ i, if x ∈ E (r i) then w i else 0) +
      (∑ i, if x ∈ E (r i) then 0 else w i) = 1 := by
    rw [← Finset.sum_add_distrib, ← sw]
    exact Finset.sum_congr rfl (fun i _ => by split <;> simp)
  have hx : (∑ i, if x ∈ E (r i) then w i else 0) ≤ 1/2 := on x
  norm_num
  linarith
end HSMatrix

namespace HSMatrix
open scoped Classical

theorem bound_groups {X Y : Type} (g : X → Finset Y) (k : ℕ)
    (size : ∀ x, (g x).card ≤ k) (U : Finset X) :
    (U.biUnion g).card ≤ U.card*k := by
  refine Finset.card_biUnion_le.trans ?_
  have le := Finset.sum_le_sum (s := U) (f := fun x => (g x).card)
    (g := fun _ => k) fun x _ => size x
  simpa using le

theorem sizes (m d k B : ℕ) (hd : 4 ≤ d) (ht : 8*m ≤ d) (hk : k ≤ 2^d)
    (hB : B = m*(8*d)) :
    2*(B*k+1)*(B*k+1)+2 ≤ 2^(8*d) ∧ 2*k+1 ≤ 2^(B+d+2) := by
  have sqr : d*d ≤ 2^d := by
    clear ht hk hB
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; nlinarith
  have ble : B ≤ 2^d := by
    calc
      B = (8*m)*d := by rw [hB]; ring
      _ ≤ d*d := Nat.mul_le_mul_right _ ht
      _ ≤ _ := sqr
  have a : B*k+1 ≤ 2^(d+d+1) := by
    have g := Nat.mul_le_mul ble hk
    have pp : 0 < 2^d * 2^d := by positivity
    rw [pow_succ, pow_add]; omega
  constructor
  · calc
      _ ≤ 2 * 2^(d+d+1) * 2^(d+d+1)+2 :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) a) _
      _ ≤ 2^(1+(d+d+1)+(d+d+1)+1) := by
        rw [pow_succ 2 (1+(d+d+1)+(d+d+1)), pow_add 2 (1+(d+d+1)), pow_add 2 1, pow_one]
        have h : 0 < 2^(d+d+1) := by positivity
        nlinarith
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 2^(d+2) := by
        have h : 0 < 2^d := by positivity
        rw [pow_add]; norm_num; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem sparse_read (thin : Thin) {m : ℕ} (good : Good (7/8) m)
    {X Y : Type} [Fintype X] (g : X → Finset Y) (k d : ℕ)
    (size : ∀ x, (g x).card ≤ k) (hd : 4 ≤ d) (ht : 8*m ≤ d) (hk : k ≤ 2^d)
    (R : Finset ℕ) (E : ℕ → Finset X) (A : ℕ → Finset Y)
    (ha : ∀ i ∈ R, (A i).card ≤ 2) (z : ℕ) (hz : z ∈ R) (he : A z = ∅)
    (link : ∀ x i, x ∈ E i ↔ ¬Disjoint (A i) (g x)) :
    ∃ K : Finset X, K.card ≤ m*(8*d) ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ Read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, (∑ i, if x ∈ E (r i) then w i else 0) ≤ 1/8 := by
  classical
  let B := m*(8*d)
  obtain ⟨T,_,hzT,hT,safe⟩ := thin Y R A (B*k) z hz he ha
  have vt : Valid X T E := by
    refine ⟨z,hzT,Finset.eq_empty_of_forall_notMem ?_⟩
    exact fun x h => (link x z).mp h (by simp [he])
  have card := hT.trans (sizes m d k B hd ht hk rfl).1
  obtain ⟨K,hK,I,inst,w,U,r,hR,hw,sw,great⟩ := good _ X T E vt card
  have dis (V : Finset X) (n : ℕ) : Disjoint V (E n) ↔ Disjoint (A n) (V.biUnion g) := by
    rw [Finset.disjoint_left, Finset.disjoint_biUnion_right]
    exact forall_congr' fun x => forall_congr' fun _ => by rw [link, not_not]
  refine ⟨K,hK,I,inst,w,U,r,?_,hw,sw,?_⟩
  · intro i
    obtain ⟨hu,hr,hg,hm⟩ := hR i
    have hh := (bound_groups g k size (U i)).trans
      (Nat.mul_le_mul_right k ((Finset.card_le_card hu).trans hK))
    obtain ⟨h₁,h₂,h₃⟩ := (safe _ hh (r i)).mpr
      ⟨hr,(dis _ _).mp hg,fun j hj lt h => hm j hj lt ((dis _ _).mpr h)⟩
    exact ⟨hu,h₁,(dis _ _).mpr h₂,fun j hj lt h => h₃ j hj lt ((dis _ _).mp h)⟩
  · intro x
    have ex : (∑ i, if x ∈ E (r i) then w i else 0) +
        (∑ i, if x ∈ E (r i) then 0 else w i) = 1 := by
      rw [← Finset.sum_add_distrib, ← sw]
      exact Finset.sum_congr rfl (fun i _ => by split <;> simp)
    linarith [great x]

end HSMatrix

namespace HSMatrix
open scoped Classical
noncomputable section

abbrev Codes (k : ℕ) := Fin 2 → Fin (2*k+1)
abbrev Sample (X : Type) := Finset (X × Bool)

variable {X Y : Type}

def rank (T : Finset Y) (y : Y) : ℕ :=
  if h : y ∈ T then (T.equivFin ⟨y,h⟩).val+1 else 0

def tagged {k : ℕ} (T : Finset Y) (i : Codes k) :=
  T.filter (fun y => ∃ j, rank T y = (i j).val)

theorem tag (k : ℕ) (T F : Finset Y) (ht : T.card ≤ 2*k) (htf : F ⊆ T)
    (hf : F.card ≤ 2) : ∃ i : Codes k, tagged T i = F := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥F) (β := Fin 2) (by simpa using hf)
  have eq (y : Y) (hy : y ∈ T) : rank T y = (T.equivFin ⟨y,hy⟩).val+1 :=
    dite_eq_left hy
  let code (y : ↥F) : Fin (2*k+1) := ⟨rank T y, by
    rw [eq _ (htf y.2)]
    exact Nat.succ_lt_succ ((T.equivFin ⟨y.val,htf y.2⟩).isLt.trans_le ht)⟩
  let i : Codes k := fun j => if h : ∃ y : ↥F, e y = j then code h.choose else 0
  refine ⟨i,?_⟩
  ext y
  simp only [tagged,Finset.mem_filter]
  constructor
  · rintro ⟨hy,j,hj⟩
    unfold i at hj
    split at hj
    · rename_i h
      change rank T y = rank T h.choose.val at hj
      rw [eq _ hy, eq _ (htf h.choose.2)] at hj
      have ez : (⟨y,hy⟩ : ↥T) = ⟨h.choose.val,htf h.choose.2⟩ :=
        T.equivFin.injective (Fin.ext (Nat.succ.inj hj))
      have eqy : y = h.choose.val := congrArg Subtype.val ez
      exact eqy.symm ▸ h.choose.property
    · rw [eq _ hy] at hj
      exact False.elim (Nat.succ_ne_zero _ hj)
  · intro hy
    let a : ↥F := ⟨y,hy⟩
    have h : ∃ x : ↥F, e x = e a := ⟨a,rfl⟩
    refine ⟨htf hy,e a,?_⟩
    simp only [i,dite_eq_left h,e.injective h.choose_spec,code,a]

def pos (S : Sample X) := S.filter fun p => p.2 = true
def neg (S : Sample X) := S.filter fun p => p.2 = false
def cover (g : X → Finset Y) (S : Sample X) := S.biUnion fun p => g p.1
def active (W : Finset Y) (u : Y → Bool) := W.filter fun y => u y = true
def pred (g : X → Finset Y) (u : Y → Bool) (x : X) := decide (∃ y ∈ g x, u y = true)
def rows (R : Finset ℕ) (u : ℕ → Y → Bool) (F : Finset Y) :=
  R.filter (fun r => ∀ y ∈ F, u r y = true)

theorem thin_cover (g : X → Finset Y) (P : Sample X) (F : Finset Y)
    (sub : F ⊆ cover g P) (small : F.card ≤ 2) :
    ∃ T ⊆ P, T.card ≤ 2 ∧ F ⊆ cover g T := by
  classical
  have get (y : ↥F) : ∃ p ∈ P, y.val ∈ g p.1 := Finset.mem_biUnion.mp (sub y.2)
  choose f hf hg using get
  let T := Finset.univ.image f
  refine ⟨T,Finset.image_subset_iff.mpr (fun y _ => hf y),Finset.card_image_le.trans ?_,?_⟩
  · simpa using small
  · intro y hy
    let a : ↥F := ⟨y,hy⟩
    exact Finset.mem_biUnion.mpr ⟨f a, Finset.mem_image_of_mem _ (Finset.mem_univ a), hg a⟩

def D (g : X → Finset Y) (R : Finset ℕ) (u : ℕ → Y → Bool) {k : ℕ}
    (i : Codes k) (T : Sample X) : X → Bool :=
  let ok := fun r => r ∈ rows R u (tagged (cover g (pos T)) i) ∧
    ∀ p ∈ neg T, pred g (u r) p.1 = false
  if h : ∃ r, ok r then pred g (u (Nat.find h)) else fun _ => false

def mix (P N : Sample X) (U : Finset (↥N)) : Sample X := P ∪ U.image Subtype.val

theorem parts (S P : Sample X) (hp : P ⊆ pos S) (U : Finset (↥(neg S))) :
    pos (mix P (neg S) U) = P ∧ neg (mix P (neg S) U) = U.image Subtype.val := by
  classical
  have pf (p) (h : p ∈ P) := (Finset.mem_filter.mp (hp h)).2
  have nf (p) (h : p ∈ U.image Subtype.val) : p.2 = false := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp x.2).2
  constructor
  · ext p
    simp only [pos,mix,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨h,r⟩ => h.resolve_right fun z => Bool.false_ne_true ((nf p z).symm.trans r),
      fun h => ⟨Or.inl h,pf p h⟩⟩
  · ext p
    simp only [neg,mix,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨h,r⟩ => h.resolve_left fun z => Bool.false_ne_true (r.symm.trans (pf p z)),
      fun h => ⟨Or.inr h,nf p h⟩⟩

theorem replay (g : X → Finset Y) (R : Finset ℕ) (u : ℕ → Y → Bool) {k : ℕ} (i : Codes k)
    (S P : Sample X) (hp : P ⊆ pos S) (U : Finset (↥(neg S))) (F : Finset Y)
    (eq : tagged (cover g P) i = F) (E : ℕ → Finset (↥(neg S)))
    (hit : ∀ x r, x ∈ E r ↔ pred g (u r) x.val.1 = true) (r : ℕ)
    (hr : Read _ (rows R u F) E U r) :
    D g R u i (mix P (neg S) U) = pred g (u r) := by
  classical
  have link (j : ℕ) : Disjoint U (E j) ↔
      ∀ p ∈ U.image Subtype.val, pred g (u j) p.1 = false := by
    simp only [Finset.disjoint_left,hit,Bool.eq_false_iff,Finset.forall_mem_image]
  obtain ⟨pe,ne⟩ := parts S P hp U
  simp only [D,pe,ne,eq]
  split
  · rename_i h
    have he : Nat.find h = r := by
      refine le_antisymm (Nat.find_min' h ⟨hr.1,(link r).mp hr.2.1⟩) ?_
      by_contra! hn
      exact hr.2.2 _ (Nat.find_spec h).1 hn ((link _).mpr (Nat.find_spec h).2)
    rw [he]
  · rename_i h
    exact (h ⟨r,hr.1,(link r).mp hr.2.1⟩).elim

end
end HSMatrix

namespace HSMatrix
open scoped Classical

theorem push {A I : Type} [Fintype I] (v : I → ℝ) (f : I → A)
    (hv : ∀ i, 0 ≤ v i) (sv : (∑ i, v i) = 1) :
    ∃ F : Finset A, ∃ w : A → ℝ,
      (∀ x ∈ F, ∃ i, f i = x) ∧ (∀ x ∈ F, 0 ≤ w x) ∧ (∑ x ∈ F,w x) = 1 ∧
      ∀ (P : A → Prop) [DecidablePred P],
        (∑ x ∈ F, if P x then 0 else w x) = ∑ i, if P (f i) then 0 else v i := by
  classical
  let F := Finset.univ.image f
  let w (x : A) := ∑ i, if f i = x then v i else 0
  have ex (g : A → ℝ) :
      (∑ x ∈ F, g x*w x) = (∑ i, g (f i)*v i) := by
    simp only [w,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : f i ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.sum_ite_eq,ite_eq_left hi]
  refine ⟨F,w,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,rfl⟩
  · exact fun x _ => Finset.sum_nonneg fun i _ => by split <;> simp [hv]
  · simpa [sv] using ex (fun _ => 1)
  · intro P inst
    simpa only [ite_mul,zero_mul,one_mul] using ex (fun x => if P x then 0 else 1)

def Pool {X J : Type} (D : J → Sample X → X → Bool) (G : Set (X → Bool))
    (S : Sample X) (n : ℕ) : Prop :=
  ∃ C ⊆ S, C.card ≤ n ∧
    ∃ F : Finset (J × Sample X), ∃ w : J × Sample X → ℝ,
    (∀ x ∈ F, x.2 ⊆ C ∧ D x.1 x.2 ∈ G ∧ ∀ p ∈ x.2, D x.1 x.2 p.1 = p.2) ∧
    (∀ x ∈ F, 0 ≤ w x) ∧ (∑ x ∈ F,w x) = 1 ∧
    ∀ p ∈ S, (∑ x ∈ F, if D x.1 x.2 p.1 = p.2 then 0 else w x) ≤ 1/8

theorem pack {X J : Type} (D : J → Sample X → X → Bool) (G : Set (X → Bool))
    (S C : Sample X) (n : ℕ) (sub : C ⊆ S) (card : C.card ≤ n)
    (I : Type) [Fintype I] (v : I → ℝ) (j : J) (U : I → Sample X)
    (hv : ∀ i, 0 ≤ v i) (sv : (∑ i, v i) = 1)
    (fit : ∀ i, U i ⊆ C ∧ D j (U i) ∈ G ∧ ∀ p ∈ U i, D j (U i) p.1 = p.2)
    (err : ∀ p ∈ S, (∑ i, if D j (U i) p.1 = p.2 then 0 else v i) ≤ 1/8) :
    Pool D G S n := by
  classical
  obtain ⟨F,w,hs,hw,sw,proj⟩ := push v (fun i => (j,U i)) hv sv
  refine ⟨C,sub,card,F,w,?_,hw,sw,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := hs x hx
    exact fit i
  · intro p hp
    rw [proj (fun x => D x.1 x.2 p.1 = p.2)]
    exact err p hp

end HSMatrix

namespace HSMatrix
open scoped Classical

variable {X Y : Type}

theorem cover_mono (g : X → Finset Y) {S T : Sample X} (h : T ⊆ S) :
    cover g T ⊆ cover g S := by
  intro y hy
  obtain ⟨p,hp,hy⟩ := Finset.mem_biUnion.mp hy
  exact Finset.mem_biUnion.mpr ⟨p,h hp,hy⟩

theorem active_mono (u : Y → Bool) {S T : Finset Y} (h : T ⊆ S) :
    active T u ⊆ active S u := by
  intro y hy
  obtain ⟨hy,hu⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h hy,hu⟩

set_option maxHeartbeats 750000 in
theorem seed (thin : Thin) {m : ℕ} (good : Good (7/8) m)
    (g : X → Finset Y) (k d : ℕ)
    (size : ∀ x, (g x).card ≤ k) (hd : 4 ≤ d) (ht : 8*m ≤ d) (hk : k ≤ 2^d)
    (R : Finset ℕ) (u : ℕ → Y → Bool) (G : Set (X → Bool))
    (mem : ∀ r ∈ R, pred g (u r) ∈ G)
    (S : Sample X) (small : ∀ r ∈ R, (active (cover g S) (u r)).card ≤ 2)
    (z : ℕ) (hz : z ∈ R) (agree : ∀ p ∈ S, pred g (u z) p.1 = p.2) :
    Pool (D g R u (k:=k)) G S (m*(8*d)+d+2) := by
  classical
  let F := active (cover g (pos S)) (u z)
  have hf : F.card ≤ 2 :=
    (Finset.card_le_card (active_mono _ (cover_mono g (Finset.filter_subset _ S)))).trans (small z hz)
  obtain ⟨P,hP,cP,fP⟩ := thin_cover g (pos S) F (Finset.filter_subset _ _) hf
  have cap : (cover g P).card ≤ 2*k :=
    (bound_groups (fun p : X × Bool => g p.1) k (fun p => size p.1) P).trans
      (Nat.mul_le_mul_right _ cP)
  obtain ⟨j,decode⟩ := tag k (cover g P) F cap fP hf
  let R' := rows R u F
  have hz' : z ∈ R' := Finset.mem_filter.mpr ⟨hz,fun _ hy => (Finset.mem_filter.mp hy).2⟩
  have positive (r : ℕ) (hr : r ∈ R') (p : X × Bool) (hp : p ∈ pos S) :
      pred g (u r) p.1 = p.2 := by
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hp
    have hhit := (agree p hs).trans hb
    unfold pred at hhit
    obtain ⟨y,hy,hu⟩ := of_decide_eq_true hhit
    have hyF : y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hy⟩,hu⟩
    rw [hb]
    exact decide_eq_true ⟨y,hy,(Finset.mem_filter.mp hr).2 y hyF⟩
  let N := neg S
  let E (r : ℕ) := Finset.univ.filter (fun x : ↥N => pred g (u r) x.val.1 = true)
  let A (r : ℕ) := active (cover g N) (u r)
  have ha (r : ℕ) (hr : r ∈ R') : (A r).card ≤ 2 :=
    (Finset.card_le_card (active_mono _ (cover_mono g (Finset.filter_subset _ S)))).trans
      (small r (Finset.mem_filter.mp hr).1)
  have he : A z = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨h,hu⟩ := Finset.mem_filter.mp hy
    obtain ⟨p,hp,hy⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hp
    have hy' : pred g (u z) p.1 = true := decide_eq_true ⟨y,hy,hu⟩
    exact Bool.false_ne_true (hb.symm.trans ((agree p hs).symm.trans hy'))
  have hit (x : ↥N) (r : ℕ) : x ∈ E r ↔ pred g (u r) x.val.1 = true := by
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
  have link (x : ↥N) (r : ℕ) : x ∈ E r ↔ ¬ Disjoint (A r) (g x.val.1) := by
    rw [hit, pred, decide_eq_true_eq, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨y,hy,hyu⟩
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x.val,x.2,hy⟩,hyu⟩,hy⟩
    · rintro ⟨y,hy,hyg⟩
      exact ⟨y,hyg,(Finset.mem_filter.mp hy).2⟩
  obtain ⟨K,hK,I,inst,w,U,r,hR,hw,sw,err⟩ :=
    sparse_read thin good (fun x : ↥N => g x.val.1) k d (fun x => size x.val.1)
      hd ht hk R' E A ha z hz' he link
  have rep (i : I) : D g R u j (mix P N (U i)) = pred g (u (r i)) :=
    replay g R u j S P hP (U i) F decode E hit (r i) (hR i).2
  have sub : mix P N K ⊆ S := by
    refine Finset.union_subset (hP.trans (Finset.filter_subset _ S)) ?_
    exact Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp x.2).1
  have card : (mix P N K).card ≤ m*(8*d)+d+2 := by
    refine (Finset.card_union_le P (K.image Subtype.val)).trans ?_
    have le : (K.image Subtype.val).card ≤ K.card := Finset.card_image_le
    omega
  refine pack (D g R u) G S (mix P N K) _ sub card I w j (fun i => mix P N (U i)) hw sw ?_ ?_
  · intro i
    rw [rep]
    have hr := (hR i).2.1
    refine ⟨Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono _ (hR i).1),
      mem _ (Finset.mem_filter.mp hr).1,?_⟩
    intro p hp
    rcases Finset.mem_union.mp hp with a|b
    · exact positive _ hr p (hP a)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp b
      rw [(Finset.mem_filter.mp x.property).2, Bool.eq_false_iff]
      exact fun h => Finset.disjoint_left.mp (hR i).2.2.1 hx ((hit x _).mpr h)
  · intro p hp
    by_cases h : p.2 = true
    · have hyes (i : I) : D g R u j (mix P N (U i)) p.1 = p.2 := by
        rw [rep]
        exact positive _ (hR i).2.1 _ (Finset.mem_filter.mpr ⟨hp,h⟩)
      simp only [hyes,ite_true,Finset.sum_const_zero]
      norm_num
    · have hno : p.2 = false := Bool.eq_false_iff.mpr h
      let x : ↥N := ⟨p,Finset.mem_filter.mpr ⟨hp,hno⟩⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (err x)
      intro i _
      simp only [rep,hit,hno,x]
      cases pred g (u (r i)) p.1 <;> simp

end HSMatrix

namespace HSMatrix
set_option maxHeartbeats 1500000 in
theorem close (thin : Thin) (merge : Merge) : (by
  classical
  let valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
    ∃ z ∈ R, E z = ∅
  let read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
    i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)
  let win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
               if strict then e < 1/2 else e ≤ 1/2
  let bound : Prop := ∃ c : ℕ, ∀ b : ℕ, ∀ (X : Type) [Fintype X] (R : Finset ℕ) (E : ℕ → Finset X),
    valid X R E → R.card ≤ 2^b →
    ∃ K : Finset X, K.card ≤ c*b ∧ win X R E K false
  exact bound → (by
  classical
  let one (Y : Type) (H : Set (Y → Bool)) (B : Finset Y) : Prop :=
    (∃! t : Y → Bool, t ∈ H ∧ ∀ y ∈ B, t y = false) ∧
    (∀ u ∈ H, ∀ y ∈ B, ∀ z ∈ B, u y = true → u z = true → y = z)
  let owns (Y : Type) (B : Finset Y) (y : Y) (u : Y → Bool) : Prop :=
    u y = true ∧ ∀ z ∈ B, z ≠ y → u z = false
  let dataOK (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) : Prop :=
    (∀ B ∈ Bs, B.card = (4^k-1)/3 ∧ one Y H B ∧
      ∃ F ⊆ B, k ≤ F.card ∧ ∀ y ∈ F, ∃ u ∈ H, owns Y B y u) ∧
    (∀ u ∈ H, ∃ B ∈ Bs, ∀ y ∈ B, u y = false) ∧
    (∃ slot : Y → Fin (4^k), ∀ B ∈ Bs, Set.InjOn slot ↑B) ∧
    (∃ (mark : Set Y) (backup : Finset (Y → Bool)) (V : Y → Finset (Y → Bool)),
      backup.card ≤ 2 ∧ (∀ u ∈ backup, u ∈ H) ∧
      (∀ x, (V x).card ≤ k^3 ∧ ∀ u ∈ V x, u ∈ H) ∧
      ∀ B ∈ Bs, ∃ x ∈ B, x ∈ mark ∧ (∀ y ∈ B, y ∈ mark → y = x) ∧
        (∃ u ∈ backup, owns Y B x u) ∧
        ∃ D ⊆ B, k^3 ≤ D.card ∧ ∀ y ∈ D, ∃ u ∈ V x, owns Y B y u)
  let groups (Y : Type) (Bs : Finset (Finset Y)) (k : ℕ) :=
    {A : Finset Y // A.Nonempty ∧ A.card ≤ k ∧ ∃ B ∈ Bs, A ⊆ B}
  let lift (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) :
      Set (groups Y Bs k → Bool) :=
    {g | ∃ u ∈ H, ∀ A, g A = true ↔ ∃ y ∈ A.val, u y = true}
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∃ a b d₀ : ℕ, ∀ d ≥ d₀,
    let k : ℕ := 2^(d/50)
    ∀ (Y : Type) (_ : Fintype Y) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)),
      dataOK Y H Bs k →
      let X := groups Y Bs k
      let G := lift Y H Bs k
      vc X G d →
      ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S : Finset (X × Bool), real X G S → (∃ B ∈ Bs, ∃ C ∈ Bs, ∀ p ∈ S, p.1.val ⊆ B ∨ p.1.val ⊆ C) →
        ∃ K ⊆ S, K.card ≤ a*d ∧ ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0)) := by
  classical
  intro valid read win bound assumeBound one owns dataOK groups lift vc real fits star consistent
  change ∃ c, Bound c at assumeBound
  obtain ⟨c,bc⟩ := assumeBound
  let m := 2*(2*(2*c))
  have good : Good (7/8) m := amplify bc
  obtain ⟨A,_,merge⟩ := merge
  refine ⟨A*(8*m+3),0,8*m+4,?_⟩
  intro d hd k Y fy H Bs data X G _
  let g : X → Finset Y := fun x => x.val
  let t := m*(8*d)+d+2
  have hd4 : 4 ≤ d := by omega
  have ht : 8*m ≤ d := by omega
  have hk : k ≤ 2^d := Nat.pow_le_pow_right (by decide) (Nat.div_le_self d 50)
  have hsize : Fintype.card (Codes k) ≤ 2^(2*t) := by
    have hle : 2*k+1 ≤ 2^t := (sizes m d k (m*(8*d)) hd4 ht hk rfl).2
    simp only [Codes,Fintype.card_fun,Fintype.card_fin]
    rw [Nat.mul_comm 2 t,pow_mul]
    exact Nat.pow_le_pow_left hle _
  have size (x : X) : (g x).card ≤ k := x.property.2.1
  let e := Fintype.equivFin (Y → Bool)
  let u := fun i : ℕ => if h : i < Fintype.card (Y → Bool) then e.symm ⟨i,h⟩ else fun _ => false
  let R := (Finset.range (Fintype.card (Y → Bool))).filter fun i => u i ∈ H
  have hh (r : ℕ) (hr : r ∈ R) : u r ∈ H := (Finset.mem_filter.mp hr).2
  have mem (r : ℕ) (hr : r ∈ R) : pred g (u r) ∈ G :=
    ⟨u r,hh _ hr,fun x => by simp only [pred,decide_eq_true_eq,g]⟩
  obtain ⟨L,proper,votes⟩ := merge X (Codes k) t (by unfold t; omega) hsize G (D g R u)
  refine ⟨L,?_,?_⟩
  · intro S hr
    obtain ⟨f,hf,hs⟩ := hr
    obtain ⟨hL,ok⟩ := proper S ⟨f,hf,fun p hp => hs p.1 p.2 hp⟩
    exact ⟨hL,fun x b hp => ok (x,b) hp⟩
  intro S hr covered
  obtain ⟨B,hB,C,hC,sub⟩ := covered
  obtain ⟨f,hf,hs⟩ := hr
  have realS : ∃ h ∈ G, ∀ p ∈ S, h p.1 = p.2 := ⟨f,hf,fun p hp => hs p.1 p.2 hp⟩
  obtain ⟨a,ha,hfa⟩ := hf
  let z := (e a).val
  have uz : u z = a := by
    unfold z u
    rw [dite_eq_left (e a).isLt]
    exact e.symm_apply_apply a
  have hz : z ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (e a).isLt, by rw [uz]; exact ha⟩
  have agree (p : X × Bool) (hp : p ∈ S) : pred g (u z) p.1 = p.2 := by
    rw [uz,← hs p.1 p.2 hp]
    exact Bool.eq_iff_iff.mpr ((decide_eq_true_eq (p := ∃ y ∈ g p.1, a y = true)).to_iff.trans
      (hfa p.1).symm)
  have small (r : ℕ) (hr : r ∈ R) : (active (cover g S) (u r)).card ≤ 2 := by
    have cap (W : Finset Y) (hw : W ∈ Bs) : (active W (u r)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro y hy y' hy'
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
      obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hy'
      exact (data.1 W hw).2.1.2 _ (hh r hr) y h₁ y' h₃ h₂ h₄
    have sub' : active (cover g S) (u r) ⊆ active B (u r) ∪ active C (u r) := by
      intro y hy
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
      obtain ⟨p,hp,hyp⟩ := Finset.mem_biUnion.mp h₁
      exact Finset.mem_union.mpr ((sub p hp).imp
        (fun h => Finset.mem_filter.mpr ⟨h hyp,h₂⟩) (fun h => Finset.mem_filter.mpr ⟨h hyp,h₂⟩))
    exact (Finset.card_le_card sub').trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (cap B hB) (cap C hC)))
  obtain ⟨W,wsub,wcard,F,v,hF,hv,sv,err⟩ :=
    seed thin good g k d size hd4 ht hk R u G mem S small z hz agree
  obtain ⟨K,hK,hcard,w,hw,sw,yes⟩ := votes S W realS wsub wcard F v hF hv sv err
  refine ⟨K,hK,hcard.trans ?_,w,⟨hw,sw⟩,?_⟩
  · rw [mul_assoc A]
    apply Nat.mul_le_mul_left
    have he : (8*m+3)*d = m*(8*d) + 3*d := by ring
    unfold t
    omega
  · intro W' hs' _ hn
    obtain ⟨p,hp⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hn)
    exact ⟨p,hp,by simpa only [decide_eq_true_eq] using yes p (hs' hp)⟩


end HSMatrix

namespace HSMatrix
open scoped Classical

/-- Take a witness for the last row. It covers all earlier rows, and within
    the subfamily through one of its points that point can be removed. -/
theorem row_count {Y : Type} [DecidableEq Y] (q k : ℕ) (S : Finset ℕ)
    (E : ℕ → Finset Y) (size : ∀ i ∈ S, (E i).card ≤ k)
    (witness : ∀ i ∈ S, ∃ U : Finset Y, U.card ≤ q ∧ Disjoint (E i) U ∧
      ∀ j ∈ S, j < i → ¬ Disjoint (E j) U) :
    S.card ≤ (q+1)^k := by
  induction k generalizing E S with
  | zero =>
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    have cmp (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : i ≤ j := by
      obtain ⟨U,_,_,last⟩ := witness i hi
      have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (size j hj))
      exact le_of_not_gt fun h => last j hj h (by simp [e])
    exact fun i hi j hj => le_antisymm (cmp i hi j hj) (cmp j hj i hi)
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    let a := S.max' h
    obtain ⟨U,hu,_,last⟩ := witness a (S.max'_mem h)
    let F (y : Y) := S.filter (fun j => y ∈ E j)
    have cover : S ⊆ insert a (U.biUnion F) := by
      intro j hj
      by_cases he : j = a
      · simp [he]
      obtain ⟨y,hy,hU⟩ := Finset.not_disjoint_iff.mp
        (last j hj (lt_of_le_of_ne (S.le_max' j hj) he))
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨y,hU,Finset.mem_filter.mpr ⟨hj,hy⟩⟩)
    have cnt (y : Y) : (F y).card ≤ (q+1)^k := by
      refine ih (F y) (fun i => (E i).erase y) ?_ ?_
      · intro i hi
        obtain ⟨his,hye⟩ := Finset.mem_filter.mp hi
        have hsize := size i his
        rw [Finset.card_erase_of_mem hye]
        omega
      · intro i hi
        obtain ⟨his,hye⟩ := Finset.mem_filter.mp hi
        obtain ⟨V,hv,hdis,hprev⟩ := witness i his
        refine ⟨V,hv,Disjoint.mono_left (Finset.erase_subset _ _) hdis,?_⟩
        intro j hj hlt
        obtain ⟨v,hev,hvv⟩ := Finset.not_disjoint_iff.mp
          (hprev j (Finset.mem_filter.mp hj).1 hlt)
        have ne : v ≠ y := by
          rintro rfl
          exact Finset.disjoint_left.mp hdis hye hvv
        exact Finset.not_disjoint_iff.mpr ⟨v, Finset.mem_erase.mpr ⟨ne,hev⟩,hvv⟩
    have c : (U.biUnion F).card ≤ q*(q+1)^k := by
      apply Finset.card_biUnion_le.trans
      refine (Finset.sum_le_sum (fun y (_ : y ∈ U) => cnt y)).trans ?_
      simpa using Nat.mul_le_mul_right ((q+1)^k) hu
    have p : 0 < (q+1)^k := by positivity
    have cc := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
    rw [pow_succ',add_mul,one_mul]
    omega

theorem own_first_row : Thin := by
  intro Y _ R E q z hz he size
  let S := R.filter fun i => ∃ U : Finset Y, U.card ≤ q ∧ Read Y R E U i
  have sub : S ⊆ R := Finset.filter_subset _ _
  have bound : S.card ≤ (q+1)^2 := by
    refine row_count q 2 S E (fun i hi => size i (sub hi)) ?_
    intro i hi
    obtain ⟨U,hu,_,hg,hp⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨U,hu,hg.symm,fun j hj hlt hd => hp j (sub hj) hlt hd.symm⟩
  have sub' : insert z S ⊆ R := Finset.insert_subset hz sub
  refine ⟨insert z S,sub',Finset.mem_insert_self _ _,?_,?_⟩
  · have h := Finset.card_insert_le z S
    nlinarith
  intro U hu i
  constructor
  · rintro ⟨hi,hg,hp⟩
    have hr : Read Y R E U i := ⟨hi,hg.symm,fun j hj l d => hp j hj l d.symm⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,U,hu,hr⟩),
      hg,fun j hj => hp j (sub' hj)⟩
  · rintro ⟨hi,hg,hp⟩
    obtain ⟨j,hj⟩ := first R E ⟨z,hz,he⟩ U
    have hj' : j ∈ insert z S := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hj.1,U,hu,hj⟩)
    have le : i ≤ j := le_of_not_gt fun l => hp j hj' l hj.2.1.symm
    exact ⟨sub' hi,hg,fun k hk l d => hj.2.2 k hk (lt_of_lt_of_le l le) d.symm⟩

end HSMatrix

theorem Conjectures.SampleCompression.MatrixBoundToTwoList : (by
  classical
  let valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
    ∃ z ∈ R, E z = ∅
  let read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
    i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)
  let win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
               if strict then e < 1/2 else e ≤ 1/2
  let bound : Prop := ∃ c : ℕ, ∀ b : ℕ, ∀ (X : Type) [Fintype X] (R : Finset ℕ) (E : ℕ → Finset X),
    valid X R E → R.card ≤ 2^b →
    ∃ K : Finset X, K.card ≤ c*b ∧ win X R E K false
  exact bound → (by
  classical
  let one (Y : Type) (H : Set (Y → Bool)) (B : Finset Y) : Prop :=
    (∃! t : Y → Bool, t ∈ H ∧ ∀ y ∈ B, t y = false) ∧
    (∀ u ∈ H, ∀ y ∈ B, ∀ z ∈ B, u y = true → u z = true → y = z)
  let owns (Y : Type) (B : Finset Y) (y : Y) (u : Y → Bool) : Prop :=
    u y = true ∧ ∀ z ∈ B, z ≠ y → u z = false
  let dataOK (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) : Prop :=
    (∀ B ∈ Bs, B.card = (4^k-1)/3 ∧ one Y H B ∧
      ∃ F ⊆ B, k ≤ F.card ∧ ∀ y ∈ F, ∃ u ∈ H, owns Y B y u) ∧
    (∀ u ∈ H, ∃ B ∈ Bs, ∀ y ∈ B, u y = false) ∧
    (∃ slot : Y → Fin (4^k), ∀ B ∈ Bs, Set.InjOn slot ↑B) ∧
    (∃ (mark : Set Y) (backup : Finset (Y → Bool)) (V : Y → Finset (Y → Bool)),
      backup.card ≤ 2 ∧ (∀ u ∈ backup, u ∈ H) ∧
      (∀ x, (V x).card ≤ k^3 ∧ ∀ u ∈ V x, u ∈ H) ∧
      ∀ B ∈ Bs, ∃ x ∈ B, x ∈ mark ∧ (∀ y ∈ B, y ∈ mark → y = x) ∧
        (∃ u ∈ backup, owns Y B x u) ∧
        ∃ D ⊆ B, k^3 ≤ D.card ∧ ∀ y ∈ D, ∃ u ∈ V x, owns Y B y u)
  let groups (Y : Type) (Bs : Finset (Finset Y)) (k : ℕ) :=
    {A : Finset Y // A.Nonempty ∧ A.card ≤ k ∧ ∃ B ∈ Bs, A ⊆ B}
  let lift (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) :
      Set (groups Y Bs k → Bool) :=
    {g | ∃ u ∈ H, ∀ A, g A = true ↔ ∃ y ∈ A.val, u y = true}
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∃ a b d₀ : ℕ, ∀ d ≥ d₀,
    let k : ℕ := 2^(d/50)
    ∀ (Y : Type) (_ : Fintype Y) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)),
      dataOK Y H Bs k →
      let X := groups Y Bs k
      let G := lift Y H Bs k
      vc X G d →
      ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S : Finset (X × Bool), real X G S → (∃ B ∈ Bs, ∃ C ∈ Bs, ∀ p ∈ S, p.1.val ⊆ B ∨ p.1.val ⊆ C) →
        ∃ K ⊆ S, K.card ≤ a*d ∧ ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0)) := by
  exact HSMatrix.close HSMatrix.own_first_row
    Conjectures.SampleCompression.GeneralWeakVoteMerging
