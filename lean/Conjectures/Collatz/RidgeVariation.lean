import Mathlib
import Conjectures.Collatz.RidgeMass
import Conjectures.Collatz.RidgeMoment
import Conjectures.Collatz.PeakHarmonic
import Conjectures.Collatz.PeakLog

open Real Finset

namespace ExcursionControl

/-- Allow jumps of either sign, paying a fixed error at the ends of each
interval of a disjoint family. No ordering of the family is assumed. -/
private lemma pack {A : ℕ} {C : ℝ} (f : ℕ → ℝ) (g : ℕ × ℕ → ℝ)
    (cost : ∀ s e : ℕ, s ≤ e → e ≤ A → g (s,e) ≤ (∑ i ∈ Ico s e, f i) + C)
    (nn : ∀ z, 0 ≤ g z)
    (I : Finset (ℕ × ℕ)) (inside : ∀ z ∈ I, z.1 < z.2 ∧ z.2 ≤ A)
    (disj : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) :
    ∑ z ∈ I, g z ≤ (∑ i ∈ range A, f i) + (2*(I.card:ℝ)+1)*C := by
  induction I using Finset.strongInductionOn generalizing A with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · subst I
      have a := (nn (0,A)).trans (cost 0 A (by omega) le_rfl)
      simpa using a
    obtain ⟨z,hz,last⟩ := exists_max_image I Prod.snd h
    obtain ⟨se,ea⟩ := inside z hz
    have t : ∀ v ∈ I.erase z, v.1 < v.2 ∧ v.2 ≤ z.1 := by
      intro v hv
      obtain ⟨ne,m⟩ := mem_erase.mp hv
      refine ⟨(inside v m).1,(disj v m z hz ne).resolve_right ?_⟩
      exact not_le.mpr ((inside v m).1.trans_le (last v m))
    have left := ih (I.erase z) (erase_ssubset hz) (A:=z.1)
      (fun s e hs he => cost s e hs (by omega)) t
      (fun u hu v hv => disj u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
    have mid := cost z.1 z.2 se.le ea
    have right := (nn (z.2,A)).trans (cost z.2 A ea le_rfl)
    rw [sum_Ico_eq_sub _ se.le] at mid
    rw [sum_Ico_eq_sub _ ea] at right
    rw [← sum_erase_add I g hz]
    have card : ((I.erase z).card:ℝ) + 1 = I.card := by
      exact_mod_cast card_erase_add_one hz
    rw [← card]
    linarith only [left,mid,right]

/-- Stop after the last low point. The initial segment pays the discrepancy
cost once. On the remaining segment the weights cover all upward motion. -/
private lemma stop {s e : ℕ} (f h : ℕ → ℝ) (low : ℕ → Prop) (B H U D : ℝ)
    (p : 0 < B) (ph : 0 ≤ H) (pd : 0 ≤ D) (se : s ≤ e)
    (localize : ∀ i, s ≤ i → i ≤ e → low i → h i - h s ≤ H)
    (advance : ∀ i, s ≤ i → i < e → h (i+1) - h i ≤ B+D)
    (lower : ∀ i, s ≤ i → i ≤ e → 0 ≤ (∑ j ∈ Ico s i, f j) + U)
    (high : ∀ i, s ≤ i → i ≤ e → (∀ j ∈ Ico i e, ¬ low j) →
      h e - h i ≤ B*(∑ j ∈ Ico i e, f j) + D) :
    max 0 (h e - h s)/B ≤ (∑ j ∈ Ico s e, f j) + (U+(H+B+2*D)/B) := by
  classical
  have cut : ∃ i, s ≤ i ∧ i ≤ e ∧ h i-h s ≤ H+B+D ∧ ∀ j ∈ Ico i e, ¬low j := by
    let T := (Ico s e).filter low
    rcases T.eq_empty_or_nonempty with ht|ht
    · refine ⟨s,le_rfl,se,by linarith,?_⟩
      intro j hj hj'
      exact notMem_empty j (ht ▸ (show j ∈ T from mem_filter.mpr ⟨hj,hj'⟩))
    let k := T.max' ht
    obtain ⟨mem,lk⟩ := mem_filter.mp (show k ∈ T from max'_mem T ht)
    obtain ⟨sk,ke⟩ := mem_Ico.mp mem
    refine ⟨k+1,by omega,ke,?_,?_⟩
    · linarith only [localize k sk ke.le lk,advance k sk ke]
    intro j hj lj
    obtain ⟨kj,je⟩ := mem_Ico.mp hj
    exact (not_le.mpr kj) (le_max' T j
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,je⟩,lj⟩))
  obtain ⟨i,si,ie,a,b⟩ := cut
  rw [div_le_iff₀ p,add_mul,add_mul,div_mul_cancel₀ _ p.ne']
  apply max_le
  · linarith only [mul_nonneg (lower e se le_rfl) p.le,ph,p,pd]
  · have t := mul_nonneg (lower i si ie) p.le
    rw [← sum_Ico_consecutive f si ie]
    linarith only [t,a,high i si ie b]

end ExcursionControl

namespace ExcursionControl

private lemma alpha_range :
    1 < log 3/log 2 ∧ log 3/log 2 < 2 := by
  have p : 0 < log 2 := Real.log_pos (by norm_num)
  rw [one_lt_div p,div_lt_iff₀ p]
  constructor
  · exact Real.log_lt_log (by norm_num) (by norm_num)
  · have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ)<2^2 by norm_num)
    rwa [Real.log_pow,Nat.cast_ofNat] at h

private lemma gap (p q : ℕ) (hq : 0 < q) :
    0 < |(q:ℝ)*(log 3/log 2)-p| := by
  apply abs_pos.mpr
  intro eq
  have h := sub_eq_zero.mp eq
  rw [← mul_div_assoc,div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    ← Real.log_pow,← Real.log_pow] at h
  have e : 3^q = (2:ℕ)^p :=
    by exact_mod_cast (Real.log_injOn_pos (by simp) (by simp) h)
  have cop : Nat.Coprime (3^q) (2^p) :=
    ((by decide : Nat.Coprime 3 2).pow_left q).pow_right p
  rw [← e] at cop
  exact (Nat.one_lt_pow hq.ne' (by decide : 1 < 3)).ne' (by simpa using cop)

private lemma choose_block {η : ℝ} (pe : 0 < η) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧
      1/(q:ℝ) + |(q:ℝ)*(log 3/log 2)-p| ≤ η := by
  let a := log 3 / log 2
  obtain ⟨lo,hi⟩ : 1 < a ∧ a < 2 := alpha_range
  obtain ⟨N,hn⟩ := exists_nat_one_div_lt (half_pos pe)
  let S := Icc 1 (N+1) ×ˢ Icc 0 (2*(N+1)+1)
  obtain ⟨z,hz,least⟩ := exists_min_image S (fun z => |(z.1:ℝ)*a-z.2|)
    (show S.Nonempty from ⟨(1,0),by simp [S]⟩)
  have h := gap z.2 z.1 (mem_Icc.mp (mem_product.mp hz).1).1
  obtain ⟨n,small⟩ := exists_nat_one_div_lt (lt_min (half_pos pe) (lt_min h one_pos))
  obtain ⟨r,err,_⟩ := Real.exists_rat_abs_sub_le_and_den_le a (Nat.succ_pos n)
  let q := r.den
  have qp : 0 < q := r.den_pos
  have est : |(q:ℝ)*a-r.num| < min (η/2) (min |(z.1:ℝ)*a-z.2| 1) := by
    have eq : |(q:ℝ)*a-r.num| = |a-r| * (q:ℝ) := by
      rw [Rat.cast_def]
      calc
        _ = |(a - (r.num:ℝ)/q)*q| := by rw [sub_mul,div_mul_cancel₀ _ (by positivity),mul_comm a]
        _ = _ := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    rw [eq]
    apply (mul_le_mul_of_nonneg_right err (Nat.cast_nonneg q)).trans_lt
    rw [div_mul_eq_div_div]
    rw [div_mul_cancel₀ _ (by positivity : (r.den:ℝ) ≠ 0)]
    refine lt_of_le_of_lt ?_ small
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨tiny,nz,u⟩ := lt_min_iff.mp est |>.imp_right lt_min_iff.mp
  have e := abs_lt.mp u
  have ps : 0 ≤ r.num := by
    have t : (1:ℝ) ≤ q := by exact_mod_cast qp
    have w := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α:=ℝ) q)
    exact_mod_cast (show (0:ℝ) ≤ r.num by linarith)
  have pn : (r.num.natAbs:ℝ) = r.num := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg ps]
  have qt : N+1 ≤ q := by
    by_contra! qn
    have pu : r.num.natAbs ≤ 2*(N+1)+1 := by
      have k := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α:=ℝ) q)
      exact_mod_cast (show (r.num.natAbs:ℝ) ≤ 2*((N:ℝ)+1)+1 by
        linarith [show (q:ℝ) < N+1 by exact_mod_cast qn])
    have m := least (q,r.num.natAbs) (mem_product.mpr
      ⟨mem_Icc.mpr ⟨qp,qn.le⟩,mem_Icc.mpr ⟨Nat.zero_le _,pu⟩⟩)
    exact (not_le.mpr nz) (by simpa only [pn] using m)
  refine ⟨r.num.natAbs,q,qp,r.reduced,?_⟩
  rw [pn]
  have w : 1/(q:ℝ) ≤ 1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast qt)
  linarith only [w,hn,tiny]

private lemma height_bound (Y : ℕ → ℕ) (h : ℕ → ℝ)
    (P : ℕ → Prop) [DecidablePred P] (a D : ℝ) (A : ℕ)
    (defect : ∀ t : ℕ, h t - h 0 + ((t:ℝ) - a * ((range t).filter P).card) =
      (∑ i ∈ (range t).filter P, log (1 + 1/(3*(Y i:ℝ)))) / log 2)
    (full : D = h A - h 0 + ((A:ℝ) - a * ((range A).filter P).card)) :
    ∀ u v : ℕ, u ≤ v → v ≤ A →
      h v - h u ≤ (a-1)*((Ico u v).filter P).card + D := by
  let f := fun i => log (1 + 1/(3*(Y i:ℝ)))
  let g := fun t => ∑ i ∈ (range t).filter P, f i
  have nn (i) : 0 ≤ f i := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  intro u v uv va
  have m1 : 0 ≤ g u / log 2 := div_nonneg (sum_nonneg fun i _ => nn i) l.le
  have m2 : g v / log 2 ≤ g A / log 2 :=
    div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter P (range_mono va)) (fun i _ _ => nn i)) l.le
  have d (t) : h t - h 0 + ((t:ℝ) - a * ((range t).filter P).card) = g t/log 2 := defect t
  rw [← d u] at m1
  rw [← d v,← d A,←full] at m2
  have split : (range u).filter P ∪ (Ico u v).filter P = (range v).filter P := by
    rw [← filter_union,← Nat.Ico_zero_eq_range,← Nat.Ico_zero_eq_range v,
      Ico_union_Ico_eq_Ico (by omega) uv]
  have dj : Disjoint ((range u).filter P) ((Ico u v).filter P) := by
    rw [← Nat.Ico_zero_eq_range]
    exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
  have eq : (((range v).filter P).card:ℝ) =
      ((range u).filter P).card + (↑((Ico u v).filter P).card:ℝ) := by
    rw [← split,card_union_of_disjoint dj,Nat.cast_add]
  have ct : (((Ico u v).filter P).card:ℝ) ≤ (v:ℝ)-u := by
    rw [← Nat.cast_sub uv, ← Nat.card_Ico]
    exact_mod_cast card_filter_le _ _
  rw [eq] at m2
  linarith only [m1,m2,ct]

private lemma price {L q r W U D M ε : ℝ}
    (pl : 0 < L) (pq : 0 < q) (pw : 0 ≤ W)
    (fit : L*r ≤ ε/2) (dm : D ≤ M)
    (mass : U ≤ (1/(2*L)+r/2)*W + q*(1+D)/2) :
    0 ≤ ((1+ε/2)*W - 2*L*U) + L*q*(1+M) := by
  have a := mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 2*L)
  have simp1 : 2*L*(1/(2*L)+r/2) = 1+L*r := by field_simp
  rw [mul_add,← mul_assoc,simp1] at a
  linarith only [a,mul_le_mul_of_nonneg_right fit pw,
    mul_le_mul_of_nonneg_left dm (by positivity : 0 ≤ L*q)]

private lemma count_cost {K n C ε : ℝ} (cp : 0 < C) (ep : 0 < ε)
    (high : 4*C/ε ≤ K) (small : n ≤ ε/(8*C)*K) :
    (2*n+1)*C ≤ ε/2*K := by
  have w := mul_le_mul_of_nonneg_right small cp.le
  have v : ε/(8*C)*K*C = ε*K/8 := by field_simp
  rw [v] at w
  linarith only [w,(div_le_iff₀ ep).mp high]

end ExcursionControl

theorem Conjectures.Collatz.RidgeVariation : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let h : ℕ → ℕ → ℝ := fun i x => Real.log (X i x : ℝ) / Real.log 2; ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ x A : ℕ, Btm x A → N < W A x → ∀ I : Finset (ℕ × ℕ), (∀ z ∈ I, z.1 < z.2 ∧ z.2 ≤ A) → (∀ u ∈ I, ∀ v ∈ I, u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1) → (I.card : ℝ) ≤ δ * (W A x : ℝ) → 6 * (Real.log 2) ^ 2 * (x : ℝ) * D A x + (∑ z ∈ I, max 0 (h z.2 x - h z.1 x)) / (a - 1) ≤ (1 + ε) * (W A x : ℝ))) := by
  classical
  intro T X O W C a D Btm h ε ep
  have pl : 0 < log 2 := Real.log_pos (by norm_num)
  let β := a-1
  have bp : 0 < β := sub_pos.mpr ExcursionControl.alpha_range.1
  obtain ⟨V,pv,all⟩ := Conjectures.Collatz.RidgeMoment
  let M := 1+V^2
  have pm : 0 < M := by unfold M; positivity
  obtain ⟨p,q,qp,cop,err⟩ := ExcursionControl.choose_block (by positivity : 0 < ε/2/log 2)
  let r := 1/(q:ℝ) + |(q:ℝ)*a-p|
  have tune : log 2*r ≤ ε/2 := (mul_comm _ r).le.trans ((le_div_iff₀ pl).mp err)
  let R := 1+4*log 2/ε
  have r1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have pr : 0 < R := zero_lt_one.trans_le r1
  let H := log R/log 2
  have ph : 0 ≤ H := div_nonneg (Real.log_nonneg r1) pl.le
  let U := log 2*q*(1+M)
  have pu : 0 < U := by unfold U; positivity
  let E := U+(H+β+2*M)/β
  have pe : 0 < E := by unfold E; positivity
  obtain ⟨N,en⟩ := exists_nat_gt (4*E/ε)
  refine ⟨ε/(8*E),by positivity,N,?_⟩
  intro x A bt many I inside disj few
  let Y := fun i => X i x
  let y := fun i => h i x
  let P := fun i => Y i % 2 = 1
  let J := fun s e => (Ico s e).filter P
  let d := D A x
  have cyc := bt.1
  have xp := cyc.1
  have ap := cyc.2.1
  have ret := cyc.2.2.1
  obtain ⟨pd,_,harm⟩ := Conjectures.Collatz.PeakHarmonic x A xp ap ret
  change 0 < d at pd
  have dm : d ≤ M := by
    have cost := all {(x,A)} (by simpa only [mem_singleton,forall_eq] using bt)
    rw [sum_singleton] at cost
    change d^(19/20 : ℝ) ≤ V at cost
    rcases le_total d 1 with sm|big
    · unfold M; nlinarith
    have k : √d ≤ V := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le big (by norm_num : (1:ℝ)/2 ≤ 19/20)).trans cost
    unfold M
    nlinarith [Real.sq_sqrt pd.le,Real.sqrt_nonneg d]
  have floorY (i) (hi : i ≤ A) : x ≤ Y i := by
    rcases hi.eq_or_lt with rfl|hi
    · exact ret.ge
    exact bt.2 _ hi
  have Y0 : Y 0 = x := rfl
  have YA : Y A = x := ret
  have grow : ∀ u v, u ≤ v → v ≤ A → y v - y u ≤ β*(J u v).card + d := by
    apply ExcursionControl.height_bound Y y P a d A
    · intro t
      have sum := Conjectures.Collatz.PeakLog x t xp
      change log (Y t)-log x + D t x*log 2 =
        ∑ i ∈ O t x, log (1+1/(3*(Y i:ℝ))) at sum
      change log (Y t)/log 2 - log (Y 0)/log 2 + D t x =
        (∑ i ∈ O t x, log (1+1/(3*(Y i:ℝ))))/log 2
      rw [Y0,← sum,add_div,mul_div_cancel_right₀ _ pl.ne',sub_div]
    · have e : y A = y 0 := by
        change log (Y A)/log 2 = log (Y 0)/log 2
        rw [YA,Y0]
      rw [e,sub_self,zero_add]
  let w := fun i => (1+ε/2) - 2*log 2*((x:ℝ)/Y i)
  let f := fun i => if P i then w i else 0
  have identity (s e : ℕ) : (∑ i ∈ Ico s e, f i) =
      (1+ε/2)*(J s e).card - 2*log 2*(∑ i ∈ J s e, (x:ℝ)/Y i) := by
    unfold f
    rw [← sum_filter]
    unfold w J
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm _ (1+ε/2)]
  have baseline (s e : ℕ) (se : s ≤ e) (ea : e ≤ A) : 0 ≤ (∑ i ∈ Ico s e, f i) + U := by
    rw [identity]
    apply ExcursionControl.price pl (by exact_mod_cast qp) (by positivity) tune dm
    exact Conjectures.Collatz.RidgeMass x A cyc s e se (by omega) p q qp cop x xp
      (fun i hi => floorY i (le_trans (mem_Ico.mp (mem_filter.mp hi).1).2.le ea))
  let g := fun z : ℕ × ℕ => max 0 (y z.2 - y z.1) / β
  have arc (s e : ℕ) (se : s ≤ e) (ea : e ≤ A) : g (s,e) ≤ (∑ i ∈ Ico s e, f i) + E := by
    refine ExcursionControl.stop f y (fun j => (Y j:ℝ) ≤ R*x)
      β H U M bp ph pm.le se ?_ ?_ (fun i si ie => baseline s i si (ie.trans ea)) ?_
    · intro i si ie m
      have ys := xp.trans_le (floorY s (se.trans ea))
      have yi := xp.trans_le (floorY i (ie.trans ea))
      have lim := Real.log_le_log (by positivity : (0:ℝ)<Y i) m
      rw [Real.log_mul pr.ne' (by positivity)] at lim
      change log (Y i)/log 2 - log (Y s)/log 2 ≤ log R/log 2
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ pl.le
      linarith only [lim,Real.log_le_log (by positivity : (0:ℝ)<x)
        (show (x:ℝ) ≤ Y s by exact_mod_cast floorY s (se.trans ea))]
    · intro i si ie
      have cap : ((J i (i+1)).card:ℝ) ≤ 1 := by
        exact_mod_cast (show (J i (i+1)).card ≤ 1 from
          (card_filter_le _ _).trans (by simp))
      exact (grow i (i+1) (Nat.le_succ i) (ie.trans_le ea)).trans
        (add_le_add (mul_le_of_le_one_right bp.le cap) dm)
    · intro i si ie large
      have cap : ((J i e).card:ℝ) ≤ ∑ j ∈ Ico i e, f j := by
        unfold f
        rw [← sum_filter]
        calc
          _ = ∑ _ ∈ J i e, (1:ℝ) := by simp
          _ ≤ _ := by
            refine sum_le_sum fun j hj => ?_
            have high := lt_of_not_ge (large j (mem_filter.mp hj).1)
            have py := xp.trans_le (floorY j ((mem_Ico.mp (mem_filter.mp hj).1).2.le.trans ea))
            have b : 2*log 2*((x:ℝ)/Y j) ≤ ε/2 := by
              rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
              have clear := mul_lt_mul_of_pos_left high ep
              unfold R at clear
              rw [← mul_assoc,mul_add,mul_div_cancel₀ _ ep.ne'] at clear
              linarith only [clear,mul_pos ep (by positivity : (0:ℝ)<x)]
            unfold w
            linarith
      exact (grow i e ie ea).trans (add_le_add (mul_le_mul_of_nonneg_left cap bp.le) dm)
  have packed := ExcursionControl.pack f g arc (fun z => div_nonneg (le_max_left _ _) bp.le)
    I inside disj
  rw [← Nat.Ico_zero_eq_range,identity] at packed
  have j0 : J 0 A = O A x := by unfold J;rw [Nat.Ico_zero_eq_range]
  rw [j0] at packed
  have useCost : (2*(I.card:ℝ)+1)*E ≤ ε/2*(W A x:ℝ) :=
    ExcursionControl.count_cost pe ep (en.le.trans (by exact_mod_cast many.le)) few
  have sumg : (∑ z ∈ I, g z) = (∑ z ∈ I, max 0 (h z.2 x - h z.1 x)) / (a-1) :=
    (sum_div _ _ _).symm
  rw [sumg] at packed
  change D A x*log 2 ≤ (∑ i ∈ O A x, 1/(Y i:ℝ))/3 at harm
  have harm' := mul_le_mul_of_nonneg_left harm (show 0 ≤ (x:ℝ) by positivity)
  rw [← mul_div_assoc,mul_sum] at harm'
  simp only [← mul_div_assoc,mul_one] at harm'
  change (2*(I.card:ℝ)+1)*E ≤ ε/2*((O A x).card:ℝ) at useCost
  change _ ≤ (1+ε)*((O A x).card:ℝ)
  linarith only [packed,useCost,mul_le_mul_of_nonneg_left harm' pl.le]
