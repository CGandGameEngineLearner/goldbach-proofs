import Conjectures.TriangleLogSaving.Gv06.Base
import Conjectures.TriangleLogSaving.Gc07

/- Adapted from tiphereth-a's Gc07 (wt_pos, wt_mass, uniform), using
kamyururi's Gu01 and our GW09 Counts approach. We remove small prime
values separately since the prime arguments need not exceed N/4. -/
open Finset Filter
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open SiftGU DualSieve319 CellP
noncomputable section
namespace PairG

private lemma wt_pos (dims : ℕ → ℕ) (y r d p : ℕ) (hdim : ∀ p, 0 < dims p ∧ dims p ≤ r) (m : p ∈ good y r d) :
    0 < rho (dims p) p ∧ rho (dims p) p < 1 := by
  have q : (dims p:ℝ) < p := by exact_mod_cast lt_of_le_of_lt (hdim p).2 (mem_filter.mp m).2.1
  have rp : 0 < (dims p:ℝ) := by exact_mod_cast (hdim p).1
  exact ⟨div_pos rp (rp.trans q),(div_lt_one (rp.trans q)).mpr q⟩

private lemma wt_mass (dims : ℕ → ℕ) (y r d : ℕ) (hdim : ∀ p, 0 < dims p ∧ dims p ≤ r) : 0 < mass2 dims y r d := by
  apply prod_pos
  intro p m
  obtain ⟨a,b⟩ := wt_pos dims y r d p hdim m
  exact add_pos zero_lt_one (div_pos a (sub_pos.mpr b))

private lemma trimmed (k l : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℤ, B ⊆ A → A.card = k+l → B.card = k →
      (∀ a ∈ A, |a| ≤ 2*(n:ℤ)) → ∀ T : Finset ℕ,
      (∀ x ∈ T, x ≤ n ∧ avoids A (slow n) x ∧ avoids B (fast (k+l) n) x) →
      (T.card:ℝ)*(Real.log n)^((k:ℝ)+(l:ℝ)/2-ε) ≤ n ∧
      (fast (k+l) n:ℝ)*(Real.log n)^((k:ℝ)+(l:ℝ)/2-ε) ≤ n := by
  obtain ⟨C,hC,N,hN⟩ := costBound
  let r := k+l
  have hr : 0 < r := by unfold r; omega
  let K := 32*(r:ℝ)
  have hK : 1 ≤ K := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    unfold K
    linarith
  have hKp : 0 < K := by linarith
  have hKr : (r:ℝ) ≤ K := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he1 := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (log_negligible ((k:ℝ)+(l:ℝ)/2-ε) (1/2) (1/2) (by norm_num) (by norm_num))
  have he2 := lim.eventually (main_negligible r ε (K*C) he (by positivity))
  have he3 := (Real.tendsto_sqrt_atTop.comp lim).eventually_ge_atTop K
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1024,lim.eventually_ge_atTop 6,
    he1,he2,he3] with n hn hn' hg hs hs' hroot
  intro A B hba ha hb hab T hT
  change K ≤ Real.sqrt (Real.log n) at hroot
  change 6 ≤ Real.log n at hg
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 1 < Real.log n := by linarith
  obtain ⟨hz,hzy,-⟩ := cuts_info hr hn' hroot
  let D : Data := ⟨A,B,slow n,fast r n⟩
  have heT : ∀ x ∈ T, x < n+1 ∧ avoids A (slow n) x ∧ avoids B (fast r n) x := by
    intro x hx
    obtain ⟨hh,hw,hp⟩ := hT x hx
    exact ⟨Nat.lt_succ_of_le hh, hw, hp⟩
  have hb' : 0 < B.card := hb.symm ▸ hk
  have hc := counted2 D (n+1) hb' hba (hz.trans hzy) T heT
  have hd := discr_pos A
  have hac : (A.card:ℝ) ≤ Real.sqrt (Real.log n) := by rw [ha]; exact hKr.trans hroot
  have hcost := hN n hn _ (Nat.mul_pos (Nat.factorial_pos A.card) hd)
    (disc_bound n hn' hg A hac hab)
  have hu := two_control D hba hzy hz _ hd hcost
  rw [div_eq_mul_inv] at hc
  have hfac : (2:ℝ) * ((n+1:ℕ):ℝ) ≤ 4 * n := by
    exact_mod_cast (show 2*(n+1) ≤ 4*n by omega)
  have hmass := (wt_mass (dims D) D.limit _ (discr A) (dim_bounds (D:=D) hba hb')).le
  have hbound := hc.trans (add_le_add (mul_le_mul hfac hu (inv_nonneg.mpr hmass) (by positivity)) le_rfl)
  dsimp only [D] at hbound
  rw [hb,ha,Nat.add_sub_cancel_left] at hbound
  have hfin := mul_le_mul_of_nonneg_right hbound
    (Real.rpow_nonneg (by linarith : 0 ≤ Real.log n) ((k:ℝ)+(l:ℝ)/2-ε))
  rw [add_mul] at hfin
  have hm := main_arith (k:=k) (l:=l) (ε:=ε) hn0 hl hK hC
    (log_floor (Real.log n/K)) (log_floor (Real.sqrt (Real.log n))) hs'
  have her := error_arith hr hn0 (Nat.cast_nonneg (fast r n)) (Nat.floor_le (Real.exp_pos _).le) hs
  refine ⟨hfin.trans ((add_le_add hm her).trans_eq (by ring)), ?_⟩
  have hy : (1:ℝ) ≤ fast r n := by exact_mod_cast (show 1 ≤ fast r n by omega)
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hy (by omega : 16*r ≠ 0))
    (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)).trans (her.trans (by linarith))

private lemma dualBound (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℤ, B ⊆ A → A.card = 2+l → B.card = 2 →
      (∀ a ∈ A, |a| ≤ 2*(n:ℤ)) → ∀ T : Finset ℕ,
      (∀ x ∈ T, x ≤ n ∧ avoids (A \ B) (slow n) x ∧
        ∀ a ∈ B, ∃ q : ℕ, q.Prime ∧ (x:ℤ)+a = q) →
      (T.card:ℝ)*tau n^(3+l) ≤ δ*n := by
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim' := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp lim
  filter_upwards [trimmed 2 l (by decide) (1/4) (by norm_num),
    lim'.eventually_ge_atTop (3/δ), lim.eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp lim).eventually_ge_atTop (32*((2+l:ℕ):ℝ)),
    eventually_ge_atTop 1024] with n hn hd hg ht hn'
  intro A B hba ha hb hab T hT
  obtain ⟨-,hs,-⟩ := cuts_info (by omega : 0 < 2+l) hn' ht
  let y := fast (2+l) n
  let E := B.biUnion fun a => (Icc 1 y).image fun (q : ℕ) => ((q:ℤ)-a).toNat
  have ce : E.card ≤ 2*y := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ B, y := sum_le_sum fun a _ => card_image_le.trans (by simp)
      _ = _ := by simp [hb]
  have ct : (T.card:ℝ) ≤ ((T \ E).card:ℝ) + 2*y := by
    exact_mod_cast (show T.card ≤ (T \ E).card + 2*y from
      (card_le_card (show T ⊆ (T \ E) ∪ E by grind)).trans
        (card_union_le _ _ |>.trans (Nat.add_le_add_left ce _)))
  obtain ⟨hm,hy⟩ := hn A B hba ha hb hab (T \ E) (by
    intro x hx
    obtain ⟨hx,hnE⟩ := mem_sdiff.mp hx
    obtain ⟨hl,ho,hp⟩ := hT x hx
    have h : avoids B y x := by
      intro a hA p hP hdiv
      obtain ⟨q,hq,he⟩ := hp a hA
      rw [he] at hdiv
      obtain ⟨hpy,hpr⟩ := Nat.mem_primesLE.mp hP
      have eq := (Nat.prime_dvd_prime_iff_eq hpr hq).mp (Int.natCast_dvd_natCast.mp hdiv)
      exact hnE (mem_biUnion.mpr ⟨a,hA,mem_image.mpr ⟨p,mem_Icc.mpr ⟨hpr.pos,hpy⟩,by omega⟩⟩)
    refine ⟨hl,?_,h⟩
    intro a hA p hP
    by_cases hB : a ∈ B
    · exact h a hB p (Nat.primesLE_mono hs hP)
    exact ho a (mem_sdiff.mpr ⟨hA,hB⟩) p hP)
  change 1 ≤ Real.log n at hg
  change 3/δ ≤ (Real.log n)^((1:ℝ)/4) at hd
  let w := (Real.log n)^(((2:ℕ):ℝ)+(l:ℝ)/2-1/4)
  have htau : tau n^(3+l) * (Real.log n)^((1:ℝ)/4) = w := by
    unfold tau w
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log n),
      ← Real.rpow_add (by linarith : 0 < Real.log n)]
    push_cast
    ring_nf
  have hw : (T.card:ℝ)*w ≤ 3*n := by
    refine (mul_le_mul_of_nonneg_right ct (Real.rpow_nonneg (by linarith : 0 ≤ Real.log n) _)).trans ?_
    change ((T \ E).card:ℝ)*w ≤ n at hm
    change (y:ℝ)*w ≤ n at hy
    unfold w at hm hy
    linarith
  rw [← htau, ← mul_assoc] at hw
  have hp : 0 ≤ (T.card:ℝ)*tau n^(3+l) := by unfold tau; positivity
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hd) hp,
    mul_le_mul_of_nonneg_right hw hδ.le]

theorem dual (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
    (∀ d : ℤ, d ≠ 0 → d.natAbs ≤ N →
      ((pair N d).card:ℝ) * tau N ^ 3 ≤ δ * N) ∧
    ∀ d e : ℕ, 0 < d → 0 < e → d ≤ N → e ≤ N → d ≠ e →
      ((triple N d e).card:ℝ) * tau N ^ 4 ≤ δ * N := by
  filter_upwards [dualBound 0 δ hδ, dualBound 1 δ hδ] with N hp ht
  constructor
  · intro d hd hN
    have hc : ({0,d} : Finset ℤ).card = 2 := by simp [Ne.symm hd]
    refine hp {0,d} {0,d} (by exact Subset.rfl) hc hc ?_ _ ?_
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rw [abs_le]
      omega
    intro x hx
    obtain ⟨hx,hpr,y,_,hy,he⟩ := mem_filter.mp hx
    refine ⟨(mem_Icc.mp hx).2, ?_, ?_⟩
    · intro a ha
      simp at ha
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨x,hpr,by omega⟩
    exact ⟨y,hy,he.symm⟩
  intro d e hd he hD hE hne
  let B : Finset ℤ := {-(d:ℤ),-(e:ℤ)}
  have hb : B.card = 2 := by simp [B,hne]
  have hz : (0:ℤ) ∉ B := by simp only [B,mem_insert,mem_singleton]; omega
  refine ht (insert 0 B) B (subset_insert _ _) (by rw [card_insert_of_notMem hz,hb]) hb ?_ _ ?_
  · intro a ha
    simp only [B,mem_insert,mem_singleton] at ha
    rw [abs_le]
    omega
  intro x hx
  obtain ⟨hx,⟨j,hj⟩,hxd,hxe,hpD,hpE,hs⟩ := mem_filter.mp hx
  refine ⟨(mem_Icc.mp hx).2,?_,?_⟩
  · intro a ha p hP hdiv
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    rw [(mem_insert.mp ha).resolve_right hn,add_zero] at hdiv
    have hv := Int.natCast_dvd_natCast.mp hdiv
    exact hs p (mem_erase.mpr ⟨by intro h; subst p; omega,hP⟩) hv
  intro a ha
  simp only [B,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨_,hpD,by omega⟩
  exact ⟨_,hpE,by omega⟩

end PairG
