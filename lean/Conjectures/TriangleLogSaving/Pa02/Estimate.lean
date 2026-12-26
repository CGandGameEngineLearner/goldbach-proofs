import Conjectures.TriangleLogSaving.Pa02.Defs

/- The two-row reduction and omitted mass argument follow Ov04/Estimate,
   using the left inverse of OU01 and the restriction of sums to two rows
   in OU02 (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/TriangleLogSaving -/
namespace PA2
open PairErasure Finset OV2
open scoped Classical
noncomputable section

private lemma reading {S : Finset ℕ} (hs : S ⊆ D) (m : ℕ → ℝ) :
    obs S m = (∑ x ∈ D, m x) - 2 * ∑ x ∈ S, m x := by
  have e (x : ℕ) : (if x ∈ S then -m x else m x) =
      m x - 2 * (if x ∈ S then m x else 0) := by split <;> ring
  simp only [obs,e,sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr hs]

-- The repair balances the sum of the two signals. Its strict inclusion
-- leaves positive mass in the omitted part of the unflipped row.
set_option maxRecDepth 8192 in
private lemma omitted {W C : Finset ℕ} {u v : ℕ → ℝ} (hw : W ⊆ D)
    (hc : C ⊂ W) (hu : Pos u) (hv : Pos v) (hw' : obs W u = obs W v)
    (nc : obs C u ≠ obs C v) (sc : (obs C u)^2 = (obs C v)^2) :
    0 < -obs W u ∧ (∑ x ∈ W \ C, (u x + v x)) = -obs W u := by
  have hc' := (sq_eq_sq_iff_eq_or_eq_neg.mp sc).resolve_left nc
  let m := fun x => u x + v x
  have hmC : obs C m = 0 := by
    rw [show obs C m = _ from obs_plus C u v,hc',neg_add_cancel]
  have hmW : obs W m = 2 * obs W u := by
    rw [show obs W m = _ from obs_plus W u v,← hw',two_mul]
  rw [reading (hc.1.trans hw)] at hmC
  rw [reading hw] at hmW
  have hrest : (∑ x ∈ W \ C, m x) = -obs W u := by
    linarith only [hmC,hmW,sum_sdiff hc.1 (f := m)]
  refine ⟨?_,hrest⟩
  rw [← hrest]
  exact sum_pos (fun x hx => by
    have hd := hw (mem_sdiff.mp hx).1
    exact add_pos (hu x hd) (hv x hd)) (sdiff_nonempty.mpr hc.2)

private lemma flipped {i : ℕ} {u v : ℕ → ℝ} (hs : same M u v)
    (hf : row i ∈ diff M u v) :
    lin (fun x => u x - v x) i = 2 * obs (row i) u ∧ obs (row i) u ≠ 0 := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hf
  have h := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs _ hm)).resolve_left hn
  constructor
  · change obs (row i) (fun x => u x - v x) = _
    rw [obs_minus]
    linarith only [h]
  · intro he
    exact hn (by linarith only [he,h])

private lemma coef_cast (x i : ℕ) : (OU02.coef x i : ℝ) = Rank.coeff x i := by
  simp [OU02.coef,Rank.coeff]

set_option maxRecDepth 8192 in
private lemma pair_eqs {i j : ℕ} {u v : ℕ → ℝ}
    (hi : i ∈ fam) (hj : j ∈ fam) (hij : i ≠ j)
    (hs : same M u v) (hd : diff M u v = {row i,row j}) :
    (z 171 i : ℝ) * obs (row i) u + (z 171 j : ℝ) * obs (row j) u = 0 ∧
    (∀ q ∈ I, q ≠ i → q ≠ j → obs (row q) u = obs (row q) v) ∧
    ∀ x ∈ D, Rank.coeff x i * (2 * obs (row i) u) +
        Rank.coeff x j * (2 * obs (row j) u) = 330254320 * (u x - v x) := by
  let d := fun x => u x - v x
  obtain ⟨fi,_⟩ := flipped (i := i) hs (by rw [hd]; exact mem_insert_self _ _)
  obtain ⟨fj,_⟩ := flipped (i := j) hs (by rw [hd]; exact mem_insert_of_mem (mem_singleton_self _))
  have unchanged (q : ℕ) (hq : q ∈ I) (qi : q ≠ i) (qj : q ≠ j) :
      obs (row q) u = obs (row q) v := by
    by_contra hn
    have hm : row q ∈ diff M u v := mem_filter.mpr ⟨mem_image_of_mem row hq,hn⟩
    rw [hd,mem_insert,mem_singleton] at hm
    exact hm.elim (fun h => qi (inj hq (fam_sub hi) h)) (fun h => qj (inj hq (fam_sub hj) h))
  have compress (f : ℕ → ℝ) :
      ∑ q ∈ I, f q * lin d q =
        f i * (2 * obs (row i) u) + f j * (2 * obs (row j) u) := by
    have sub : ({i,j} : Finset ℕ) ⊆ I :=
      insert_subset (fam_sub hi) (singleton_subset_iff.mpr (fam_sub hj))
    rw [← sum_subset sub (by
      intro q hq hnq
      simp only [mem_insert,mem_singleton,not_or] at hnq
      have hz : lin d q = 0 :=
        (obs_minus (row q) u v).trans (sub_eq_zero.mpr (unchanged q hq hnq.1 hnq.2))
      rw [hz,mul_zero]),sum_pair hij]
    dsimp only [d]
    rw [fi,fj]
  have hrel : (z 171 i : ℝ) * obs (row i) u + (z 171 j : ℝ) * obs (row j) u = 0 := by
    have he := relation d (show 171 ∈ checks by decide)
    rw [compress (fun q => (z 171 q : ℝ))] at he
    linarith only [he]
  refine ⟨hrel,unchanged,?_⟩
  intro x hxD
  have hxI : x ∈ I := mem_range.mpr (Nat.lt_trans (mem_range.mp hxD) (by decide : 171 < 181))
  have he := Rank.recover d hxI
  rw [compress (Rank.coeff x),ite_eq_left hxD] at he
  exact he

-- The second linear combination is 2(u-w) - (u-v). Its strict upper
-- bound uses positivity of w, and can improve on the absolute difference.
set_option maxHeartbeats 1000000 in
private lemma point {a b c p q r A B t u v w : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hs : a*A = -c*t) (hj : b*B = c*t)
    (hf : p*(2*A) + q*(2*B) = 330254320*(u-v))
    (hg : r*(2*(-t)) + q*(2*B) = 330254320*(u-w)) :
    |-2*c*(p*b-q*a)*(a*b)| * t < 330254320*(a*b)^2*(u+v) ∧
    (2*c*(p*b+q*a)-4*r*(a*b))*(a*b)*t < 330254320*(a*b)^2*(u+v) := by
  have hpos : 0 < (330254320:ℝ)*(a*b)^2 := by positivity
  have d : -2*c*(p*b-q*a)*(a*b)*t = 330254320*(a*b)^2*(u-v) := by
    linear_combination (a*b)^2 * hf - 2*p*b*(a*b) * hs - 2*q*a*(a*b) * hj
  have e : (2*c*(p*b+q*a)-4*r*(a*b))*(a*b)*t = 330254320*(a*b)^2*(u+v-2*w) := by
    linear_combination 2*(a*b)^2 * hg - (a*b)^2 * hf + 2*p*b*(a*b) * hs - 2*q*a*(a*b) * hj
  constructor
  · have ad := congrArg abs d
    rw [abs_mul,abs_of_pos ht,abs_mul (330254320*(a*b)^2),abs_of_pos hpos] at ad
    rw [ad]
    apply mul_lt_mul_of_pos_left _ hpos
    rw [abs_lt]
    constructor <;> linarith only [hu,hv]
  · rw [e]
    exact mul_lt_mul_of_pos_left (by linarith only [hw]) hpos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem estimate {i j k : ℕ} {u v w : ℕ → ℝ} {C : Finset ℕ}
    (hi : i ∈ fam) (hj : j ∈ fam) (hk : k ∈ fam)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : triad u v w) (f : diff M u v = {row i,row j}) (g : diff M u w = {row k,row j})
    (_h : diff M v w = {row i,row k}) (hc : C ⊂ row k) (nc : obs C u ≠ obs C v)
    (sc : (obs C u)^2 = (obs C v)^2) : passes i j k C := by
  -- The first two differences already give both linear combinations.
  obtain ⟨hu,hv,hw,_,_,_,hs,hs'⟩ := ht
  obtain ⟨rf,unchanged,F⟩ := pair_eqs hi hj hij hs f
  obtain ⟨rg,_,G⟩ := pair_eqs hk hj hjk.symm hs' g
  have hrow := row_sub k (fam_sub hk)
  obtain ⟨hpos,hmass⟩ := omitted hrow hc hu hv
    (unchanged k (fam_sub hk) hik.symm hjk.symm) nc sc
  let t := -obs (row k) u
  have ha : (z 171 i : ℝ) ≠ 0 := by exact_mod_cast OU02.z_ne_zero hi
  have hb : (z 171 j : ℝ) ≠ 0 := by exact_mod_cast OU02.z_ne_zero hj
  have hsA : (z 171 i : ℝ) * obs (row i) u = -(z 171 k : ℝ)*t := by
    dsimp only [t]; linarith only [rf,rg]
  have hsB : (z 171 j : ℝ) * obs (row j) u = (z 171 k : ℝ)*t := by
    dsimp only [t]; linarith only [rg]
  unfold passes
  apply (Int.cast_lt (R := ℝ)).mp
  rw [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  apply (mul_lt_mul_iff_left₀ hpos).mp
  rw [sum_mul]
  conv_rhs => rw [← hmass,mul_sum]
  apply sum_lt_sum_of_nonempty (sdiff_nonempty.mpr hc.2)
  intro x hx
  have hd := hrow (mem_sdiff.mp hx).1
  have gx : Rank.coeff x k * (2 * (-t)) + Rank.coeff x j * (2 * obs (row j) u) =
      330254320 * (u x - w x) := by simpa only [t,neg_neg] using G x hd
  have pp := point ha hb hpos (hu x hd) (hv x hd) (hw x hd) hsA hsB (F x hd) gx
  rcases max_choice |delta x i j k| (bias x i j k) with hdlt | hbias
  · rw [hdlt]
    simp only [delta,factor,Int.cast_abs,Int.cast_mul,Int.cast_sub,Int.cast_neg,
      Int.cast_ofNat,coef_cast]
    exact pp.1
  · rw [hbias]
    simp only [bias,factor,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat,coef_cast]
    exact pp.2

end
end PA2
