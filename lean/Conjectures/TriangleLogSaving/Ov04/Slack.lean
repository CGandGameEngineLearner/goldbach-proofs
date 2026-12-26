import Conjectures.TriangleLogSaving.Ov03.Result

namespace OV04
open PairErasure Finset OV01 OV03

/- An ambiguous reading of C forces a strict nested-cut inequality.
   The second old ambiguity determines a displacement at the selected
   point x. This signed product tests the two constraints together. -/
def slack (C : Finset ℕ) (i j k x : ℕ) : ℤ :=
  let a := z 171 i
  let b := z 171 j
  let c := z 171 k
  (-OU02.value C i*c*b + OU02.value C j*c*a - 330254320*a*b +
    4*OU02.coef x i*c*b - 4*OU02.coef x k*a*b)*a*b

set_option maxHeartbeats 900000 in
private lemma squeeze {a b c u v g h A B G R T : ℝ}
    (cert : 0 < (-u*c*b + v*c*a - 330254320*a*b + 4*g*c*b - 4*h*a*b)*a*b)
    (f : a*A+b*B = 0) (s : a*A+c*G = 0)
    (new : u*A+v*B = 330254320*R)
    (mov : 2*(g*A+h*G) = 330254320*T)
    (neg : G < 0) (gt : 2*T < R-G) : False := by
  let S := -u*c*b + v*c*a - 330254320*a*b + 4*g*c*b - 4*h*a*b
  have eq : 330254320*a*b*(R-G-2*T) = S*G := by
    unfold S
    linear_combination -a*b*new + 2*a*b*mov + v*a*f + ((u-4*g)*b-v*a)*s
  have eq' : 330254320*(a*b)^2*(R-G-2*T) = S*a*b*G := by
    linear_combination a*b*eq
  have n : S*a*b*G < 0 := mul_neg_of_pos_of_neg cert neg
  rw [← eq'] at n
  exact (not_lt_of_ge (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (sub_nonneg.mpr gt.le))) n

set_option maxRecDepth 8192 in
private lemma gap {C A : Finset ℕ} {x : ℕ} (sub : C ⊆ A) (ha : x ∈ A)
    (out : x ∉ C) (hd : x ∈ D) {X : ℕ → ℝ} (px : Pos X) :
    2*X x ≤ obs C X - obs A X := by
  let f (y : ℕ) := (if y ∈ C then -X y else X y) - (if y ∈ A then -X y else X y)
  have nn : ∀ y ∈ D, 0 ≤ f y := by
    intro y hy
    unfold f
    by_cases cy : y ∈ C
    · rw [ite_eq_left cy,ite_eq_left (sub cy),sub_self]
    · rw [ite_eq_right cy]
      split
      · exact sub_nonneg.mpr (neg_le_self (px y hy).le)
      · exact sub_nonneg.mpr le_rfl
  have eq : f x = 2*X x := by
    unfold f
    rw [ite_eq_right out,ite_eq_left ha]
    ring
  unfold obs
  rw [← sum_sub_distrib,← eq]
  exact single_le_sum nn hd

set_option maxRecDepth 8192 in
private lemma localize {X Y : ℕ → ℝ} {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (ij : i ≠ j) (same : ∀ U ∈ M, (obs U X)^2 = (obs U Y)^2)
    (diff : ∀ q ∈ I, lin X q ≠ lin Y q ↔ q = i ∨ q = j) (w : ℕ → ℝ) :
    ∑ q ∈ I, w q * lin (fun x => X x - Y x) q =
      2*(w i * lin X i + w j * lin X j) := by
  have signed (u : ℕ) (hu : u ∈ I) (eq : u = i ∨ u = j) :
      lin X u = -lin Y u :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (same (row u) (mem_image_of_mem _ hu))).resolve_left
      ((diff u hu).mpr eq)
  have delta (u : ℕ) : lin (fun x => X x - Y x) u = lin X u - lin Y u :=
    obs_minus (row u) X Y
  have sub : ({i,j} : Finset ℕ) ⊆ I :=
    insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  rw [← sum_subset sub (by
    intro q hq no
    rw [mem_insert,mem_singleton] at no
    have eq := not_ne_iff.mp (mt (diff q hq).mp no)
    rw [delta,eq,sub_self,mul_zero]),sum_pair ij,delta,delta,
    signed i hi (Or.inl rfl),signed j hj (Or.inr rfl)]
  ring

set_option maxRecDepth 8192 in
private lemma direction {X Y : ℕ → ℝ} {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (ij : i ≠ j) (same : ∀ U ∈ M, (obs U X)^2 = (obs U Y)^2)
    (diff : ∀ q ∈ I, lin X q ≠ lin Y q ↔ q = i ∨ q = j) :
    (z 171 i : ℝ) * lin X i + (z 171 j : ℝ) * lin X j = 0 := by
  have eq := localize hi hj ij same diff (fun u => (z 171 u : ℝ))
  rw [relation _ (show 171 ∈ checks by decide)] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem slack_impossible {C : Finset ℕ} {i j k x : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hk : k ∈ I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (sub : C ⊆ row k) (hx : x ∈ row k) (out : x ∉ C) (cert : 0 < slack C i j k x)
    {X Y Z : ℕ → ℝ} (px : Pos X) (py : Pos Y) (pz : Pos Z)
    (sxy : ∀ U ∈ M, (obs U X)^2 = (obs U Y)^2)
    (sxz : ∀ U ∈ M, (obs U X)^2 = (obs U Z)^2)
    (hxy : ∀ q ∈ I, lin X q ≠ lin Y q ↔ q = i ∨ q = j)
    (hxz : ∀ q ∈ I, lin X q ≠ lin Z q ↔ q = i ∨ q = k)
    (cy : obs C X = -obs C Y) : False := by
  have xd : x ∈ D := row_sub k hk hx
  have xi : x ∈ I := mem_range.mpr (Nat.lt_trans (mem_range.mp xd) (by decide : 171 < 181))
  have gx : 2*X x ≤ obs C X - lin X k := gap sub hx out xd px
  have gy : 2*Y x ≤ obs C Y - lin Y k := gap sub hx out xd py
  have kept : lin X k = lin Y k :=
    not_ne_iff.mp (mt (hxy k hk).mp (not_or.mpr ⟨ik.symm,jk.symm⟩))
  have neg : lin X k < 0 := by linarith only [gx,gy,cy,kept,px x xd,py x xd]
  have gt : 2*(X x-Z x) < obs C X - lin X k := by linarith only [gx,pz x xd]
  have new :
      (OU02.value C i : ℝ)*lin X i + (OU02.value C j : ℝ)*lin X j = 330254320*obs C X := by
    have eq := localize hi hj ij sxy hxy (fun q => (OU02.value C q : ℝ))
    rw [OV03.pairing (Subset.trans sub (row_sub k hk)),obs_minus C X Y] at eq
    linarith only [eq,cy]
  have mov :
      2*((OU02.coef x i : ℝ)*lin X i + (OU02.coef x k : ℝ)*lin X k) =
        330254320*(X x-Z x) := by
    have eq := localize hi hk ik sxz hxz (Rank.coeff x)
    rw [Rank.recover _ xi,ite_eq_left xd] at eq
    simpa [OU02.coef,Rank.coeff] using eq.symm
  refine squeeze ?_ (direction hi hj ij sxy hxy) (direction hi hk ik sxz hxz)
    new mov neg gt
  simp only [slack] at cert
  exact_mod_cast cert

end OV04
