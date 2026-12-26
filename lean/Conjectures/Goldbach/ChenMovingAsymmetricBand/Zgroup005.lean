import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup004

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingularSum
section
open Finset
open scoped Classical
namespace ChenMoving.Box

theorem by_positive {α : Type*} {U : Finset α} (f : α → ℕ) (F : ℕ → ℕ)
    (Z : ℕ) (hz : ∀ x ∈ U, 0 < f x ∧ f x ≤ Z)
    (hh : ∀ t : ℕ, (U.filter (fun x => f x=t+1)).card ≤ F (t+1)) :
    U.card ≤ ∑ i ∈ range Z, F (i+1) := by
  have hs : Set.MapsTo (fun x => f x - 1) (↑U) (↑(range Z)) := by
    intro x hx
    have h := hz x hx
    exact mem_range.mpr (by change f x - 1 < Z;omega)
  rw [card_eq_sum_card_fiberwise hs]
  apply sum_le_sum
  intro i _
  apply le_trans _ (hh i)
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have := (hz x hx).1
  exact mem_filter.mpr ⟨hx,by omega⟩

namespace Mat

def common (p : Mat × Mat) := (delta p).a.natAbs.gcd (delta p).d.natAbs
def step (p : Mat × Mat) := index (delta p).a (delta p).d
def diagPair (p : Mat × Mat) := ((delta p).a,(delta p).d)

theorem diag_card {U : Finset (Mat × Mat)} {g i s : ℕ}
    (hy : ∀ p ∈ U, (delta p).d≠0 ∧ |(delta p).d|≤(s:ℤ))
    (hx : ∀ p ∈ U, (delta p).a≠0)
    (hg : ∀ p ∈ U, common p=g) (hi : ∀ p ∈ U, step p=i) :
    (U.image diagPair).card ≤ 4*(s/g) := by
  let V := (Ioc 0 s).filter fun n => g∣n
  have hV : V.card = s/g := Nat.Ioc_filter_dvd_card_eq_div s g
  have hr : 4*(s/g)=4*V.card := by rw [hV]
  rw [hr]
  apply card_le_mul_card_image_of_maps_to (f:=fun x : ℤ × ℤ => x.2.natAbs)
  · intro x hx'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
    obtain ⟨h₁,h₂⟩ := hy p hp
    rw [cube_abs] at h₂
    change (delta p).d.natAbs ∈ V
    unfold V; rw [←hg p hp]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Int.natAbs_pos.mpr h₁,Int.ofNat_le.mp h₂⟩,Nat.gcd_dvd_right ..⟩
  · intro b _
    let I : Finset ℤ := {((g*i:ℕ):ℤ),-↑(g*i:ℕ)}
    let J : Finset ℤ := {(b:ℤ),-↑b}
    have hI : I.card≤2 := by simpa [I] using card_insert_le ((g*i:ℕ):ℤ) {-↑(g*i:ℕ)}
    have hJ : J.card≤2 := by simpa [J] using card_insert_le (b:ℤ) {-↑b}
    apply le_trans _ (show (I ×ˢ J).card≤4 by rw [card_product];exact Nat.mul_le_mul hI hJ)
    apply card_le_card
    intro x hx'
    obtain ⟨hx',hh⟩ := mem_filter.mp hx'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
    have hx' : (delta p).a.natAbs=g*i := by
      rw [←hg p hp,←hi p hp]
      exact (index_factor (hx p hp) _).1.symm
    apply mem_product.mpr
    exact ⟨by simpa only [I,diagPair,mem_insert,mem_singleton] using Int.natAbs_eq_iff.mp hx',
      by simpa only [J,mem_insert,mem_singleton] using Int.natAbs_eq_iff.mp hh⟩

def singularCost (r R s D : ℕ) :=
  (8*(2*D)*(2*D))*((Nat.log 2 r+2)*(3*R))*((Nat.log 2 r+2)*s)

theorem singular_count {U : Finset (Mat × Mat)} {k : ℤ} {R r s D : ℕ}
    (hk : k≠0) (hR : r≤R) (hτ : tauBound (singularArg k r s) D)
    (ha : ∀ p ∈ U, p.1.det=k) (hb : ∀ p ∈ U, p.2.det=k)
    (hz : ∀ p ∈ U, |p.1.a|≤(R:ℤ)) (hd : ∀ p ∈ U,(delta p).det=0)
    (hx : ∀ p ∈ U, (delta p).a≠0 ∧ |(delta p).a|≤(r:ℤ))
    (hy : ∀ p ∈ U, (delta p).d≠0 ∧ |(delta p).d|≤(s:ℤ)) :
    U.card ≤ singularCost r R s D := by
  have hxr (p : Mat × Mat) (hp : p ∈ U) : (delta p).a.natAbs≤r :=
    Int.ofNat_le.mp (by rw [←cube_abs];exact (hx p hp).2)
  have hg (p : Mat × Mat) (hp : p ∈ U) : 0<common p ∧ common p≤r := by
    have h := Int.natAbs_pos.mpr (hx p hp).1
    exact ⟨Nat.gcd_pos_of_pos_left _ h,(Nat.le_of_dvd h (Nat.gcd_dvd_left ..)).trans (hxr p hp)⟩
  have hi (p : Mat × Mat) (hp : p ∈ U) : 0<step p ∧ step p≤r :=
    ⟨(index_factor (hx p hp).1 _).2.1, (index_factor (hx p hp).1 _).2.2.trans (hxr p hp)⟩
  let C := 8*(2*D)*(2*D)
  apply (by_positive common (fun g => C*((Nat.log 2 r+2)*(3*R))*(s/g)) r hg ?_).trans
  · rw [←mul_sum]
    exact Nat.mul_le_mul_left _ (div_total _ _)
  intro l
  let V := U.filter fun p => common p=l+1
  apply (by_positive (U:=V) step (fun i => C*(3*R/i)*(s/(l+1))) r
    (fun p h => hi p (mem_filter.mp h).1) ?_).trans
  · rw [←sum_mul,←mul_sum]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (div_total _ _))
  intro j
  let W := V.filter fun p => step p=j+1
  have hWU (p) (hp : p∈W) : p ∈ U := (mem_filter.mp (mem_filter.mp hp).1).1
  have hw := diag_card (U:=W) (fun p h => hy p (hWU p h)) (fun p h => (hx p (hWU p h)).1)
    (g:=l+1) (i:=j+1) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    (fun _ h => (mem_filter.mp h).2)
  let Y := 2*(3*R/(j+1))*(2*D)*(2*D)
  have he : C*(3*R/(j+1))*(s/(l+1))=Y*(4*(s/(l+1))) := by unfold C Y;ring
  rw [he]
  apply le_trans _ (Nat.mul_le_mul_left _ hw)
  apply card_le_mul_card_image_of_maps_to (f:=diagPair) (fun p h => mem_image_of_mem _ h)
  intro x hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨h₁,h₂⟩ := hx p (hWU p hp)
  obtain ⟨h₃,h₄⟩ := hy p (hWU p hp)
  have hstep : index (delta p).a (delta p).d=j+1 := (mem_filter.mp hp).2
  unfold Y
  conv_lhs => change (W.filter fun q => diagPair q = diagPair p).card
  conv_rhs => rw [←hstep]
  exact singular_diagonal hk h₁ h₃ hR h₂ h₄ hτ
    (fun q h => ha q (hWU q (mem_filter.mp h).1)) (fun q h => hb q (hWU q (mem_filter.mp h).1))
    (fun q h => hz q (hWU q (mem_filter.mp h).1)) (fun q h => hd q (hWU q (mem_filter.mp h).1))
    (fun _ h => Prod.mk.inj (mem_filter.mp h).2)

end Mat
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Axes
section
namespace ChenMoving.Box.Mat

theorem zero_factor {a b : ℤ} (h : |a*b| < |b|) : a = 0 := by
  by_contra he
  rw [abs_mul] at h
  have ha : 1 ≤ |a| := (abs_pos.mpr he : 0 < |a|)
  exact (not_le.mpr h) (le_mul_of_one_le_left (abs_nonneg _) ha)

/-- If both entries of the first column change very little, two distinct
matrices of equal determinant cannot have proportional first rows. -/
theorem row_indep {A B : Mat} (he : A.det = B.det) (hk : A.det ≠ 0) (hne : A ≠ B)
    (hx : |A.det*(B.diff A).a| < |A.a|) (hy : |A.det*(B.diff A).c| < |A.a|) :
    (A.rel B).b ≠ 0 := by
  intro h
  have h₁ := congrArg Mat.a (rel_mul A B)
  simp only [mul,smul,h,zero_mul,add_zero] at h₁
  have ha : (A.rel B).a=0 := zero_factor (h₁.symm ▸ hx)
  have hu := det_rel A B
  simp only [det,ha,h,zero_mul,sub_zero] at hu
  have hd := tr_rel he
  have hdif : (B.diff A).det=0 := (mul_eq_zero.mp hu.symm).resolve_right hk
  rw [tr,ha,zero_add,hdif,neg_zero] at hd
  have h₂ := congrArg Mat.c (rel_mul A B)
  simp only [mul,smul,hd,zero_mul,add_zero] at h₂
  have hc : (A.rel B).c=0 := zero_factor (h₂.symm ▸ hy)
  exact hne (rel_right_inj hk (by apply Mat.ext <;> simp [h,ha,hc,hd,show A.rel A = ⟨0,0,0,0⟩ by
    apply Mat.ext <;> simp [rel,diff,mul]]))

def rev (A : Mat) : Mat := ⟨A.d,A.c,A.b,A.a⟩
def swap (A : Mat) : Mat := ⟨A.a,A.c,A.b,A.d⟩

@[simp] theorem det_rev (A : Mat) : A.rev.det=A.det := by simp only [rev,det];ring
@[simp] theorem det_swap (A : Mat) : A.swap.det=A.det := by simp only [swap,det];ring
@[simp] theorem rev_rev (A : Mat) : A.rev.rev=A := rfl
@[simp] theorem swap_swap (A : Mat) : A.swap.swap=A := rfl

theorem rows_indep {A B : Mat} (he : A.det = B.det) (hk : A.det ≠ 0) (hne : A ≠ B)
    (hx : |A.det*(B.diff A).a| < |A.a|) (hy : |A.det*(B.diff A).c| < |A.a|)
    (hz : |A.det*(B.diff A).d| < |A.d|) (hw : |A.det*(B.diff A).b| < |A.d|) :
    (A.rel B).b ≠ 0 ∧ (A.rel B).c ≠ 0 := by
  refine ⟨row_indep he hk hne hx hy,?_⟩
  have hn : A.rev ≠ B.rev := fun h => hne (congrArg rev h)
  have hh := row_indep (A:=A.rev) (B:=B.rev) (by simpa) (by simpa) hn
    (by rw [det_rev];exact hz) (by rw [det_rev];exact hw)
  simp only [rev,rel,diff,mul,adj] at hh ⊢
  rwa [add_comm]

theorem axes {A B : Mat} (he : A.det = B.det) (hk : A.det ≠ 0) (hne : A ≠ B)
    (h₁ : |A.det*(B.diff A).a| < |A.a|) (h₂ : |A.det*(B.diff A).c| < |A.a|)
    (h₃ : |A.det*(B.diff A).d| < |A.d|) (h₄ : |A.det*(B.diff A).b| < |A.d|)
    (h₅ : |A.det*(B.diff A).b| < |A.a|) (h₆ : |A.det*(B.diff A).c| < |A.d|)
    (hd : (B.diff A).det=0) :
    (B.diff A).a ≠ 0 ∧ (B.diff A).d ≠ 0 := by
  obtain ⟨hb,hc⟩ := rows_indep he hk hne h₁ h₂ h₃ h₄
  have hn : A.swap ≠ B.swap := fun h => hne (congrArg swap h)
  obtain ⟨hb',hc'⟩ := rows_indep (A:=A.swap) (B:=B.swap) (by simpa) (by simpa) hn
    (by rw [det_swap];exact h₁) (by rw [det_swap];exact h₅)
    (by rw [det_swap];exact h₃) (by rw [det_swap];exact h₆)
  simp only [rel,adj,mul,diff,swap] at hb hc hb' hc' ⊢
  simp only [det,diff] at hd
  constructor
  · intro h
    rw [h,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hd
    rcases hd with h'|h'
    · exact hb (by rw [h,h'];ring)
    · exact hb' (by rw [h,h'];ring)
  · intro h
    rw [h,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at hd
    rcases hd with h'|h'
    · exact hc' (by rw [h,h'];ring)
    · exact hc (by rw [h,h'];ring)
end ChenMoving.Box.Mat
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoxEnergy
section
open Finset
open scoped Classical
namespace ChenMoving.Box.Mat

def away (k : ℤ) (r s : ℕ) (A : Mat) :=
  |k| * ↑(max r s) < min |A.a| |A.d|

def offCost (k : ℤ) (L Z D R r s : ℕ) :=
  nonsingularCost k L Z D r s + singularCost r R s D

theorem small_coord {k t : ℤ} {A : Mat} {r s : ℕ}
    (hs : away k r s A) (ht : |t| ≤ (r:ℤ) ∨ |t| ≤ (s:ℤ)) :
    |k*t| < |A.a| ∧ |k*t| < |A.d| := by
  rw [←lt_min_iff,abs_mul]
  apply lt_of_le_of_lt _ hs
  exact mul_le_mul_of_nonneg_left (by push_cast;omega) (abs_nonneg _)

theorem off_bound {k : ℤ} {U : Finset (Mat × Mat)} {L Z D R r s : ℕ}
    (hk : k≠0) (hr : r≤R)
    (hτ : tauBound (max (costArg L Z k) (singularArg k r s)) D)
    (ha : ∀ p ∈ U, p.1.det=k) (hb : ∀ p ∈ U, p.2.det=k)
    (h₀ : ∀ p ∈ U, p.1≠p.2)
    (hR : ∀ p ∈ U, |p.1.a|≤(R:ℤ))
    (hu : ∀ p ∈ U, away k r s p.1)
    (hd : ∀ p ∈ U, rows r s (delta p))
    (hp : ∀ p ∈ U, |(label p).a|≤(L:ℤ))
    (hz : ∀ p ∈ U, |(delta p).det|≤(Z:ℤ)) :
    U.card ≤ offCost k L Z D R r s := by
  have hx (p) (h : p∈U) : ((label p).b≠0 ∧ (label p).c≠0) ∧
      ((delta p).det=0 → (delta p).a≠0 ∧ (delta p).d≠0) := by
    obtain ⟨a,b,c,d⟩ := hd p h
    have hmain : away p.1.det r s p.1 := (ha p h).symm ▸ hu p h
    have h₁ := small_coord hmain (.inl a)
    have h₂ := small_coord hmain (.inl b)
    have h₃ := small_coord hmain (.inr c)
    have h₄ := small_coord hmain (.inr d)
    have he := (ha p h).trans (hb p h).symm
    have hne : p.1.det≠0 := by rw [ha p h]; exact hk
    exact ⟨rows_indep he hne (h₀ p h) h₁.1 h₃.1 h₄.2 h₂.2,
      axes he hne (h₀ p h) h₁.1 h₃.1 h₄.2 h₂.2 h₂.1 h₃.2⟩
  let P := fun p : Mat × Mat => (delta p).det≠0
  have he := card_filter_add_card_filter_not (s:=U) P
  apply he.symm.le.trans
  apply Nat.add_le_add
  · exact nonsingular_count hk (fun n h => hτ n (le_max_of_le_left h))
      (fun p h => ha p (mem_filter.mp h).1) (fun p h => hb p (mem_filter.mp h).1)
      (fun p h => hp p (mem_filter.mp h).1) (fun p h => (hx p (mem_filter.mp h).1).1)
      (fun p h => hd p (mem_filter.mp h).1)
      (fun p h => ⟨(mem_filter.mp h).2,hz p (mem_filter.mp h).1⟩)
  · have hdet (p) (h : p ∈ U.filter fun p => ¬P p) : (delta p).det=0 :=
      not_not.mp (mem_filter.mp h).2
    exact singular_count hk hr (fun n h => hτ n (le_max_of_le_right h))
      (fun p h => ha p (mem_filter.mp h).1) (fun p h => hb p (mem_filter.mp h).1)
      (fun p h => hR p (mem_filter.mp h).1) hdet
      (fun p h => ⟨((hx p (mem_filter.mp h).1).2 (hdet p h)).1,(hd p (mem_filter.mp h).1).1⟩)
      (fun p h => ⟨((hx p (mem_filter.mp h).1).2 (hdet p h)).2,(hd p (mem_filter.mp h).1).2.2.2⟩)

/-- A pair count with independent bounds on the determinant of the difference
and the first entry of the relative matrix. This permits unequal column widths. -/
theorem box_energy {k : ℤ} {V : Finset Mat} {U : Finset (Mat × Mat)} {L Z D R r s : ℕ}
    (hk : k≠0) (hr : r≤R)
    (hτ : tauBound (max (costArg L Z k) (singularArg k r s)) D)
    (hsub : U ⊆ V ×ˢ V) (ha : ∀ A ∈ V, A.det=k)
    (hR : ∀ A ∈ V, |A.a|≤(R:ℤ))
    (hu : ∀ A ∈ V, away k r s A)
    (hd : ∀ p ∈ U, rows r s (delta p))
    (hp : ∀ p ∈ U, |(label p).a|≤(L:ℤ))
    (hz : ∀ p ∈ U, |(delta p).det|≤(Z:ℤ)) :
    U.card ≤ V.card + offCost k L Z D R r s := by
  let P := fun p : Mat × Mat => p.1=p.2
  have he := card_filter_add_card_filter_not (s:=U) P
  apply he.symm.le.trans
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Prod.fst
    · exact fun _ h => (mem_product.mp (hsub (mem_filter.mp h).1)).1
    · exact fun _ h _ g eq => Prod.ext eq
        (((mem_filter.mp h).2 : _ = _).symm.trans (eq.trans (mem_filter.mp g).2))
  · exact off_bound hk hr hτ
      (fun _ h => ha _ (mem_product.mp (hsub (mem_filter.mp h).1)).1)
      (fun _ h => ha _ (mem_product.mp (hsub (mem_filter.mp h).1)).2)
      (fun _ h => (mem_filter.mp h).2)
      (fun _ h => hR _ (mem_product.mp (hsub (mem_filter.mp h).1)).1)
      (fun _ h => hu _ (mem_product.mp (hsub (mem_filter.mp h).1)).1)
      (fun _ h => hd _ (mem_filter.mp h).1) (fun _ h => hp _ (mem_filter.mp h).1)
      (fun _ h => hz _ (mem_filter.mp h).1)
end ChenMoving.Box.Mat
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Collision
section
open Finset
open scoped Classical
namespace ChenMoving.Box

variable {α β γ : Type*}

noncomputable def pairs (U : Finset α) (f : α → β) :=
  (U ×ˢ U).filter (fun p => f p.1=f p.2)

theorem mem_pairs {U : Finset α} {f : α → β} {p : α × α} :
    p∈pairs U f ↔ p.1∈U ∧ p.2∈U ∧ f p.1=f p.2 := by
  simp only [pairs,mem_filter,mem_product,and_assoc]

theorem count_pairs (U : Finset α) (f : α → β) [DecidableEq β] (B : Finset β)
    (h : ∀ x∈U,f x∈B) :
    (pairs U f).card = ∑ y∈B, ((U.filter (f · = y)).card)^2 := by
  rw [card_eq_sum_card_fiberwise (f:=fun p => f p.1) (t:=B) (s:=pairs U f)
    (fun _ hp => h _ (mem_pairs.mp hp).1)]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sq,←card_product]
  congr 1
  ext p
  simp only [mem_filter,mem_product,mem_pairs]
  grind

theorem pair_refine (U : Finset α) (f : α → β) (g : α → γ) [DecidableEq γ]
    (C : Finset γ) (h : ∀ x∈U,g x∈C) :
    (pairs U f).card ≤ C.card * (pairs U (fun x => (f x,g x))).card := by
  let B := U.image f
  have hb (x) (hx : x∈U) : f x∈B := mem_image_of_mem _ hx
  rw [count_pairs U f B hb,count_pairs _ _ (B ×ˢ C) (fun x hx => mem_product.mpr ⟨hb x hx,h x hx⟩),
    sum_product,mul_sum]
  apply sum_le_sum
  intro y _
  let V := U.filter (f · = y)
  have hv : V.card = ∑ z∈C,(V.filter (g · = z)).card :=
    card_eq_sum_card_fiberwise (fun _ hx => h _ (mem_filter.mp hx).1)
  change V.card ^ 2 ≤ _
  rw [hv]
  apply le_trans (sq_sum_le_card_mul_sum_sq ..)
  rw [Nat.cast_id]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro z _
  simp [V,filter_filter]

theorem pair_split (U : Finset α) (f : α → β) (g : α → γ) [DecidableEq γ]
    (C : Finset γ) (h : ∀ x∈U,g x∈C) :
    (pairs U (fun x => (f x,g x))).card =
      ∑ z∈C, (pairs (U.filter (g · = z)) f).card := by
  rw [card_eq_sum_card_fiberwise (f:=fun p => g p.1) (t:=C)
    (s:=pairs U (fun x => (f x,g x))) (fun _ hp => h _ (mem_pairs.mp hp).1)]
  refine sum_congr rfl (fun z _ => ?_)
  congr 1
  ext p
  simp only [mem_filter,mem_pairs,Prod.mk.injEq]
  grind

theorem pair_cost (U : Finset α) (f : α → β) (g : α → γ) [DecidableEq γ]
    (C : Finset γ) (h : ∀ x∈U,g x∈C) {K : ℕ}
    (hk : ∀ z∈C, (pairs (U.filter (g · = z)) f).card ≤ K) :
    (pairs U f).card ≤ C.card^2*K := by
  apply (pair_refine U f g C h).trans
  rw [pair_split U f g C h,sq,mul_assoc]
  exact Nat.mul_le_mul_left _ ((sum_le_sum hk).trans_eq (by simp))

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Resolve
section
open Finset
open scoped Classical
namespace ChenMoving.Box

structure Ticket where
  n : ℤ
  v : ℤ
  t : ℤ
  w : ℤ
  deriving DecidableEq, Repr

theorem Ticket.ext {x y : Ticket} (h0 : x.n=y.n) (h1 : x.v=y.v) (h2 : x.t=y.t) (h3 : x.w=y.w) : x=y := by
  cases x
  cases y
  simp_all

structure Lift where
  n : ℤ
  v : ℤ
  t : ℤ
  s : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

theorem Lift.ext {x y : Lift} (h0 : x.n=y.n) (h1 : x.v=y.v) (h2 : x.t=y.t) (h3 : x.s=y.s) (h4 : x.c=y.c) (h5 : x.d=y.d) : x=y := by
  cases x
  cases y
  simp_all

def Ticket.a (e : Ticket) := e.n*e.t
namespace Lift

def a (p : Lift) := p.n*p.t
def b (p : Lift) := p.v*p.s
def value (p : Lift) := p.a*p.d-p.b*p.c
def ticket (p : Lift) : Ticket := ⟨p.n,p.v,p.t,p.s*p.c % p.a⟩
def cross (p : Lift × Lift) := p.1.a*p.2.c-p.2.a*p.1.c
def multiple (p : Lift × Lift) := p.1.a*(p.2.s*p.2.c)-p.2.a*(p.1.s*p.1.c)
def both (p : Lift × Lift) := (p.1.ticket,p.2.ticket)
def level (k : ℤ) (p : Lift) := k*p.c / p.a
def quotient (p : Lift × Lift) := multiple p / (p.1.a * p.2.a)

theorem scaled {p : Lift × Lift} (h : p.1.s=p.2.s) :
    multiple p = p.1.s * cross p := by
  unfold multiple cross
  rw [h]
  ring

theorem same_row {p q : Lift} (h : p.ticket=q.ticket) :
    p.n=q.n ∧ p.v=q.v ∧ p.t=q.t ∧ p.a=q.a ∧ p.a ∣ p.s*p.c-q.s*q.c := by
  obtain ⟨hn,hv,ht,hw⟩ := Ticket.mk.inj h
  have ha : p.a=q.a := by rw [a,a,hn,ht]
  rw [←ha] at hw
  exact ⟨hn,hv,ht,ha,Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hw)⟩

theorem recover_multiple {p q : Lift × Lift} (h : both p=both q)
    (he : quotient p=quotient q) : multiple p=multiple q := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨_,_,_,ha,hx⟩ := same_row h₁
  obtain ⟨_,_,_,hb,hy⟩ := same_row h₂
  have hd : p.1.a * p.2.a ∣ multiple p - multiple q := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    refine ⟨y-x,?_⟩
    unfold multiple
    rw [←ha,←hb]
    linear_combination p.1.a * hy - p.2.a * hx
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  unfold quotient at he
  rw [←ha,←hb] at he
  exact (Int.emod_add_mul_ediv (multiple p) (p.1.a*p.2.a)).symm.trans
    ((by rw [he,hm]; exact Int.emod_add_mul_ediv _ _) : _ = multiple q)

theorem recover {k : ℤ} {p q : Lift} (hk : k≠0) (ha : p.a≠0)
    (hp : p.value=k) (hq : q.value=k) (h : p.ticket=q.ticket) (hs : p.s=q.s)
    (he : level k p=level k q) : p=q := by
  obtain ⟨hn,hv,ht,hA,hd⟩ := same_row h
  rw [value,b] at hp hq
  rw [←hs] at hd
  have hm : p.a ∣ k*p.c-k*q.c := by
    obtain ⟨w,hw⟩ := hd
    refine ⟨p.d*(p.c-q.c)-p.v*p.c*w,?_⟩
    linear_combination (q.c-p.c) * hp - p.v*p.c*hw
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hm)
  unfold level at he
  rw [←hA] at he
  have hc : p.c=q.c := mul_left_cancel₀ hk ((Int.emod_add_mul_ediv (k*p.c) p.a).symm.trans
    (by rw [he,hmod];exact Int.emod_add_mul_ediv _ _))
  rw [←hA,←hv,←hs,←hc] at hq
  exact Lift.ext hn hv ht hs hc (mul_left_cancel₀ ha (sub_left_inj.mp (hp.trans hq.symm)))

theorem recover_pair {k : ℤ} {p q : Lift × Lift} (hk : k≠0)
    (ha : p.1.a≠0) (hb : p.2.a≠0) (hp : p.1.value=k) (hq : q.1.value=k)
    (hp' : p.2.value=k) (hq' : q.2.value=k)
    (hs : p.1.s=p.2.s) (hs' : q.1.s=q.2.s) (hs₁ : p.1.s≠0)
    (h : both p=both q) (he : quotient p=quotient q) (h₁ : p.1.s=q.1.s)
    (h₂ : level k p.1=level k q.1) : p=q := by
  have hm := recover_multiple h he
  rw [scaled hs,scaled hs',←h₁] at hm
  have eq := mul_left_cancel₀ hs₁ hm
  obtain ⟨ht,ht'⟩ := Prod.mk.inj h
  have e := recover hk ha hp hq ht h₁ h₂
  obtain ⟨hn,hv,ht,hA,_⟩ := same_row ht'
  unfold cross at eq
  rw [←e,←hA] at eq
  have hc := mul_left_cancel₀ ha (sub_left_inj.mp eq)
  have hu := hs.symm.trans (h₁.trans hs')
  rw [value,b] at hp' hq'
  rw [←hA,←hv,←hu,←hc] at hq'
  exact Prod.ext e (Lift.ext hn hv ht hu hc (mul_left_cancel₀ hb (sub_left_inj.mp (hp'.trans hq'.symm))))
end Lift
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LiftCount
section
open Finset
open scoped Classical
namespace ChenMoving.Box

variable {α β : Type*}

theorem image_cost (U : Finset α) (g : α → β) [DecidableEq β] {A B : ℕ}
    (hc : (U.image g).card ≤ B)
    (h : ∀ V : Finset α, V ⊆ U → (∀ p∈V, ∀ q∈V, g p=g q) → V.card ≤ A) :
    U.card ≤ A*B := by
  apply le_trans _ (Nat.mul_le_mul_left A hc)
  apply card_le_mul_card_image_of_maps_to (f:=g) (fun _ hp => mem_image_of_mem _ hp)
  intro y _
  exact h _ (filter_subset ..) (fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

theorem image_abs (U : Finset α) (f : α → ℤ) {M : ℕ} (h : ∀ p∈U, |f p| ≤ (M:ℤ)) :
    (U.image f).card ≤ 2*M+1 :=
  range_of_abs (by intro _ ha;obtain ⟨p,hp,rfl⟩ := mem_image.mp ha;exact h p hp)

theorem image_div (U : Finset α) (f : α → ℤ) {z : ℤ} {M D : ℕ}
    (hD : Mat.tauBound M D) (hz : z≠0) (hM : z.natAbs≤M) (hd : ∀ p∈U,f p ∣ z) :
    (U.image f).card ≤ 2*D := by
  refine (int_divisor_count hz ?_).trans (Nat.mul_le_mul_left 2 (hD _ hM))
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact hd p hp

namespace Lift

structure Data (k : ℤ) (p : Lift) : Prop where
  n : 0<p.n
  v : 0<p.v
  t : 0<p.t
  s : 0<p.s
  det : p.value=k

theorem Data.pa {k : ℤ} {p : Lift} (h : Data k p) : 0<p.a := mul_pos h.n h.t

theorem Data.pb {k : ℤ} {p : Lift} (h : Data k p) : 0<p.b := mul_pos h.v h.s

theorem nonzero_count {U : Finset (Lift × Lift)} {k : ℤ} {M D J Q : ℕ}
    (hk : k≠0) (hD : Mat.tauBound M D)
    (h : ∀ p∈U, Data k p.1 ∧ Data k p.2 ∧ p.1.s=p.2.s)
    (hc : ∀ p∈U, cross p≠0)
    (hm : ∀ p∈U, (multiple p).natAbs≤M)
    (hq : ∀ p∈U, |quotient p|≤(Q:ℤ)) (hj : ∀ p∈U, |level k p.1|≤(J:ℤ)) :
    U.card ≤ ((2*J+1)*(2*D)*(2*Q+1))*(U.image both).card := by
  apply image_cost U both le_rfl
  intro V hv ht
  apply image_cost V quotient (image_abs _ _ (fun p hp => hq p (hv hp)))
  intro W hw he
  have hw' := hw.trans hv
  have hd : (W.image (fun p => p.1.s)).card ≤ 2*D := by
    rcases W.eq_empty_or_nonempty with ht'|⟨q,hq⟩
    · simp [ht']
    have H := h q (hw' hq)
    have hn : multiple q≠0 := by rw [scaled H.2.2];exact mul_ne_zero H.1.s.ne' (hc q (hw' hq))
    apply image_div W _ hD hn (hm q (hw' hq))
    intro p hp
    rw [←recover_multiple (ht p (hw hp) q (hw hq)) (he p hp q hq),scaled (h p (hw' hp)).2.2]
    exact dvd_mul_right _ _
  apply image_cost W (fun p => p.1.s) hd
  intro A ha hs
  have hu := ha.trans hw'
  have hin : Set.InjOn (fun p : Lift × Lift => level k p.1) (↑A) := by
    intro p hp q hq hl
    obtain ⟨h₁,h₂,h₃⟩ := h p (hu hp)
    obtain ⟨h₄,h₅,h₆⟩ := h q (hu hq)
    exact recover_pair hk h₁.pa.ne' h₂.pa.ne' h₁.det h₄.det h₂.det h₅.det h₃ h₆ h₁.s.ne'
      (ht p (hw (ha hp)) q (hw (ha hq))) (he p (ha hp) q (ha hq)) (hs p hp q hq) hl
  rw [←card_image_of_injOn hin]
  exact image_abs A _ (fun p hp => hj p (hu hp))
end Lift

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LiftZero
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Lift

def size (p : Lift) := p.a*p.b

theorem Data.sz {k : ℤ} {p : Lift} (h : Data k p) : 0<p.size := mul_pos h.pa h.pb

theorem common_size {p q : Lift} {k : ℤ} (hk : k≠0) (hp : Data k p) (hq : Data k q)
    (hc : cross (p,q)=0) (hn : |k*(p.size-q.size)| < p.a*q.a) : p.size=q.size := by
  have h : k*(p.size-q.size) = p.a*q.a*(p.b*q.d-q.b*p.d) := by
    have e := hp.det
    have f := hq.det
    unfold size
    unfold value at e f
    change p.a*q.c-q.a*p.c=0 at hc
    linear_combination q.a*q.b*e - p.a*p.b*f - p.b*q.b*hc
  have hz := Mat.zero_factor (a:=p.b*q.d-q.b*p.d) (b:=p.a*q.a)
    (by rw [mul_comm,←h,abs_of_pos (mul_pos hp.pa hq.pa)]; exact hn)
  rw [hz,mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk)

theorem zero_inj {p q r : Lift} {k : ℤ} (hp : Data k p) (hq : Data k q) (hr : Data k r)
    (h₁ : cross (p,q)=0) (h₂ : cross (p,r)=0)
    (hs : q.s=r.s) (hz : q.size=r.size) (hn : q.n=r.n) (ht : q.t=r.t) : q=r := by
  have ha : q.a=r.a := by rw [a,a,hn,ht]
  unfold size at hz
  rw [←ha] at hz
  have hb := mul_left_cancel₀ hq.pa.ne' hz
  have hv : q.v=r.v := by
    have h := hb
    rw [b,b,←hs] at h
    exact mul_right_cancel₀ hq.s.ne' h
  change p.a*q.c-q.a*p.c=0 at h₁
  change p.a*r.c-r.a*p.c=0 at h₂
  rw [←ha] at h₂
  have hc := mul_left_cancel₀ hp.pa.ne' (sub_left_inj.mp (h₁.trans h₂.symm))
  have hd := hq.det.trans hr.det.symm
  rw [value,value,←ha,←hb,←hc] at hd
  exact Lift.ext hn hv ht hs hc (mul_left_cancel₀ hq.pa.ne' (sub_left_inj.mp hd))

theorem zero_count {U : Finset (Lift × Lift)} {k : ℤ} {M D : ℕ}
    (hk : k≠0) (hD : Mat.tauBound M D)
    (h : ∀ p∈U, Data k p.1 ∧ Data k p.2 ∧ p.1.s=p.2.s)
    (hc : ∀ p∈U, cross p=0)
    (hn : ∀ p∈U, |k*(p.1.size-p.2.size)| < p.1.a*p.2.a)
    (hm : ∀ p∈U, p.1.size.natAbs≤M) :
    U.card ≤ ((2*D)*(2*D))*(U.image Prod.fst).card := by
  apply image_cost U Prod.fst le_rfl
  intro V hv he
  rcases V.eq_empty_or_nonempty with hem|⟨p,hp⟩
  · simp [hem]
  have hh := h p (hv hp)
  have hs (q) (hq : q∈V) : p.1.size=q.2.size := by
    rw [he p hp q hq]
    exact common_size hk (h q (hv hq)).1 (h q (hv hq)).2.1 (hc q (hv hq)) (hn q (hv hq))
  have hdiv := image_div (z:=p.1.size) V (fun q => q.2.n) hD hh.1.sz.ne' (hm p (hv hp))
    (fun q hq => by rw [hs q hq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  apply image_cost V _ hdiv
  intro W hw hw'
  have hin : Set.InjOn (fun q : Lift × Lift => q.2.t) (↑W) := by
    intro q hq r hr htr
    obtain ⟨h₁,h₂,h₃⟩ := h q (hv (hw hq))
    obtain ⟨_,h₅,h₆⟩ := h r (hv (hw hr))
    have he' := he q (hw hq) r (hw hr)
    refine Prod.ext he' (zero_inj h₁ h₂ h₅ (hc q (hv (hw hq))) ?_
      (h₃.symm.trans ((congrArg Lift.s he').trans h₆))
      ((hs q (hw hq)).symm.trans (hs r (hw hr))) (hw' q hq r hr) htr)
    rw [he']
    exact hc r (hv (hw hr))
  rw [←card_image_of_injOn hin]
  apply image_div W _ hD hh.1.sz.ne' (hm p (hv hp))
  intro q hq
  rw [hs q (hw hq)]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
end Lift

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LiftJoin
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Lift
variable {β : Type*}

noncomputable def together (U : Finset Lift) (f : Lift → β) :=
  pairs U (fun p => (f p,p.s))

theorem together_iff {U : Finset Lift} {f : Lift → β} {p : Lift × Lift} :
    p∈together U f ↔ p.1∈U ∧ p.2∈U ∧ f p.1=f p.2 ∧ p.1.s=p.2.s := by
  simp only [together,mem_pairs,Prod.mk.injEq]

def collisionCost (S D J Q P B : ℕ) :=
  S * (((2*D)*(2*D))*P + ((2*J+1)*(2*D)*(2*Q+1))*B)

theorem joint_count (U : Finset Lift) (f : Lift → β) {k : ℤ} {M D J Q P B : ℕ}
    (hk : k≠0) (hD : Mat.tauBound M D) (C : Finset ℤ) (hs : ∀ p∈U,p.s∈C)
    (h : ∀ p∈U, Data k p) (hu : U.card≤P)
    (hn : ∀ p∈together U f, |k*(p.1.size-p.2.size)| < p.1.a*p.2.a)
    (hm : ∀ p∈U, p.size.natAbs≤M)
    (hv : ∀ p∈together U f, (multiple p).natAbs≤M)
    (hq : ∀ p∈together U f, |quotient p|≤(Q:ℤ))
    (hj : ∀ p∈U, |level k p|≤(J:ℤ))
    (hb : ((together U f).image both).card ≤ B) :
    (pairs U f).card ≤ collisionCost C.card D J Q P B := by
  let V := together U f
  let W := V.filter (fun p => cross p=0)
  let Z := V.filter (fun p => ¬cross p=0)
  have hd : ∀ p∈V, Data k p.1 ∧ Data k p.2 ∧ p.1.s=p.2.s := by
    intro p hp
    obtain ⟨h₁,h₂,_,h₃⟩ := together_iff.mp hp
    exact ⟨h _ h₁,h _ h₂,h₃⟩
  have hW : W⊆V := filter_subset ..
  have hZ : Z⊆V := filter_subset ..
  have hf (p) (hp : p∈V) : p.1∈U := (together_iff.mp hp).1
  have hi : W.image Prod.fst ⊆ U := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hf p (hW hp)
  refine (pair_refine U f Lift.s C hs).trans (Nat.mul_le_mul_left _ ?_)
  change V.card ≤ _
  rw [←card_filter_add_card_filter_not (s:=V) (fun p => cross p=0)]
  exact Nat.add_le_add
    ((zero_count (U:=W) hk hD (fun p hp => hd p (hW hp)) (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp => hn p (hW hp)) (fun p hp => hm _ (hf p (hW hp)))).trans
      (Nat.mul_le_mul_left _ ((card_le_card hi).trans hu)))
    ((nonzero_count (U:=Z) hk hD (fun p hp => hd p (hZ hp)) (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp => hv p (hZ hp)) (fun p hp => hq p (hZ hp)) (fun p hp => hj _ (hf p (hZ hp)))).trans
      (Nat.mul_le_mul_left _ ((card_le_card (image_mono both hZ)).trans hb)))
end Lift

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Projection
section
open Finset
open scoped Classical
namespace ChenMoving.Box

theorem ediv_bound {a b L : ℤ} (hb : 0<b) (ha : |a|≤L*b) : |a/b|≤L := by
  exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hb).mpr (by rw [neg_mul];exact (abs_le.mp ha).1),
    Int.ediv_le_of_le_mul hb (abs_le.mp ha).2⟩

namespace Ticket
def cut (e : Ticket) : Ticket := ⟨e.n,e.v,e.t,e.w % e.a⟩
def tier (k : ℤ) (e : Ticket) := k*e.w/e.a

structure Good (k : ℤ) (e : Ticket) : Prop where
  n : 0<e.n
  v : 0<e.v
  t : 0<e.t
  main : e.a ∣ k+e.v*e.w

theorem Good.pa {k : ℤ} {e : Ticket} (h : Good k e) : 0<e.a := mul_pos h.n h.t

theorem Good.tier_le {k : ℤ} {e : Ticket} {L : ℕ} (h : Good k e) (hw : |e.w|≤(L:ℤ)*e.a) :
    |tier k e| ≤ (↑(k.natAbs*L:ℕ):ℤ) := by
  apply ediv_bound h.pa
  rw [abs_mul,Nat.cast_mul,Int.natCast_natAbs,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg k)

theorem tier_inj {k : ℤ} {e f : Ticket} (hk : k≠0) (he : Good k e) (hf : Good k f)
    (hn : e.n=f.n) (hv : e.v=f.v) (ht : e.t=f.t) (h : tier k e=tier k f) : e=f := by
  have ha : e.a=f.a := by rw [a,a,hn,ht]
  have hd : e.a ∣ k*e.w-k*f.w := by
    obtain ⟨x,hx⟩ := he.main
    obtain ⟨y,hy⟩ := hf.main
    rw [←ha,←hv] at hy
    refine ⟨y*e.w-x*f.w,?_⟩
    linear_combination e.w*hy-f.w*hx
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  unfold tier at h
  rw [←ha] at h
  refine Ticket.ext hn hv ht (mul_left_cancel₀ hk ?_)
  rw [←Int.emod_add_mul_ediv (k*e.w) e.a,hm,h,Int.emod_add_mul_ediv]

def sep (e f : Ticket) := e.a*f.w-f.a*e.w
end Ticket

namespace Lift
def view (p : Lift) (j : ℤ) : Ticket := ⟨p.n,p.v,p.t,p.s*p.c-p.a*j⟩
def leftIndex (p : Lift) := (p.s*p.c)/p.a
def project (p : Lift × Lift) :=
  (p.1.view p.1.leftIndex,p.2.view p.1.leftIndex)

@[simp] theorem cut_view (p : Lift) (j : ℤ) : (p.view j).cut = p.ticket := by
  simp only [view,Ticket.cut,Ticket.a,ticket,a,Int.sub_mul_emod_self_left]

theorem project_sep (p : Lift × Lift) :
    (project p).1.sep (project p).2 = multiple p := by
  simp only [project,view,Ticket.sep,Ticket.a,multiple,a]
  ring

theorem Data.view_good {p : Lift} {k : ℤ} (h : Data k p) (j : ℤ) :
    Ticket.Good k (p.view j) := by
  refine ⟨h.n,h.v,h.t,p.d-p.v*j,?_⟩
  change k+p.v*(p.s*p.c-p.a*j)=p.a*(p.d-p.v*j)
  rw [←h.det,value,b]
  ring

theorem view_le {p : Lift} {k : ℤ} (h : Data k p) :
    |(p.view p.leftIndex).w|≤p.a := by
  change |p.s*p.c-p.a*(p.s*p.c/p.a)|≤p.a
  rw [←Int.emod_def,abs_of_nonneg (Int.emod_nonneg _ h.pa.ne')]
  exact (Int.emod_lt_of_pos _ h.pa).le

theorem view_right {p : Lift × Lift} {k : ℤ} {Q : ℕ}
    (ha : Data k p.1) (hb : Data k p.2)
    (h : |multiple p|≤(Q:ℤ)*(p.1.a*p.2.a)) :
    |(project p).2.w| ≤ ((Q+1:ℕ):ℤ)*p.2.a := by
  rw [←project_sep,Ticket.sep] at h
  change |p.1.a*(project p).2.w-p.2.a*(project p).1.w|≤_ at h
  have hx : |p.2.a*(project p).1.w|≤p.2.a*p.1.a := by
    rw [abs_mul,abs_of_pos hb.pa]
    exact mul_le_mul_of_nonneg_left (view_le ha) hb.pa.le
  have hy := (abs_sub_le (p.1.a*(project p).2.w) (p.2.a*(project p).1.w) 0)
  rw [sub_zero,abs_mul,abs_of_pos ha.pa,sub_zero] at hy
  apply le_of_mul_le_mul_left _ ha.pa
  push_cast
  linarith only [h,hx,hy]
end Lift

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.NearTiles
section
open Finset
open scoped Classical
namespace ChenMoving.Box

variable {α β : Type*} [AddCommGroup β] [DecidableEq β]

noncomputable def links (U : Finset α) (f g : α → β) :=
  (U ×ˢ U).filter (fun p => f p.1=g p.2)

theorem count_links (U : Finset α) (f g : α → β) (B : Finset β)
    (h : ∀ x∈U,f x∈B) :
    (links U f g).card = ∑ y∈B, (U.filter (f · = y)).card*(U.filter (g · = y)).card := by
  rw [card_eq_sum_card_fiberwise (f:=fun p => f p.1) (t:=B) (s:=links U f g)
    (fun _ hp => h _ (mem_product.mp (mem_filter.mp hp).1).1)]
  refine sum_congr rfl (fun y _ => ?_)
  rw [←card_product]
  congr 1
  ext p
  simp only [links,mem_filter,mem_product]
  grind

theorem translate (U : Finset α) (f : α → β) (d : β) :
    (links U (fun x => f x+d) f).card ≤ (pairs U f).card := by
  let g := fun x => f x+d
  let B := U.image g ∪ U.image f
  have hg (p) (hp : p∈U) : g p∈B := mem_union_left _ (mem_image_of_mem _ hp)
  have hf (p) (hp : p∈U) : f p∈B := mem_union_right _ (mem_image_of_mem _ hp)
  have he : pairs U g = pairs U f := by
    ext p
    simp [mem_pairs,g]
  have hx : 2*(links U g f).card ≤ (pairs U g).card+(pairs U f).card := by
    rw [count_links U g f B hg,count_pairs U g B hg,count_pairs U f B hf,mul_sum,←sum_add_distrib]
    refine sum_le_sum (fun y _ => ?_)
    generalize (U.filter (g · = y)).card = a
    generalize (U.filter (f · = y)).card = b
    have hh : 2*((a:ℤ)*b) ≤ (a:ℤ)^2+(b:ℤ)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast hh
  rw [he] at hx
  change (links U g f).card ≤ _
  omega

theorem nearby (U : Finset α) (f : α → β) (H : Finset β) (Z : Finset (α × α))
    (hu : ∀ p∈Z,p.1∈U ∧ p.2∈U) (hz : ∀ p∈Z,f p.2 - f p.1∈H) :
    Z.card ≤ (pairs U f).card * H.card := by
  apply card_le_mul_card_image_of_maps_to (f:=fun p => f p.2 - f p.1) hz
  intro d _
  apply le_trans _ (translate U f d)
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr (hu p hp),(sub_eq_iff_eq_add'.mp he).symm⟩

end ChenMoving.Box
end
