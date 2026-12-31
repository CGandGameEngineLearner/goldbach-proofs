import Conjectures.TriangleLogSaving.Gr05.Defs
import Conjectures.TriangleLogSaving.Gc07

/- Progression version of the two-scale sieve of tiphereth-a (Gc07),
   using kamyururi's Gf05 and the Selberg sieve of BinaryShiftShortMixedEnergy. -/

open Finset Filter Real
open scoped Classical Topology
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open SiftGU DualSieve319

noncomputable section
namespace Crown

private lemma localCost (p : ℕ) (hp : p.Prime) : 1 ≤ (1-(p:ℝ)⁻¹)⁻¹ := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  rw [le_inv_comm₀ (by norm_num) (by linarith), inv_one]
  exact sub_le_self _ (by positivity)

lemma one_le_cost (d : ℕ) : 1 ≤ cost d :=
  Finset.one_le_prod₀ fun p hp => localCost p (Nat.prime_of_mem_primeFactors hp)

lemma cost_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : cost (a*b) ≤ cost a * cost b := by
  have h := one_le_cost (a*b)
  unfold cost at *
  rw [Nat.primeFactors_mul ha.ne' hb.ne'] at h ⊢
  rw [← prod_union_inter]
  exact le_mul_of_one_le_right (zero_le_one.trans h)
    (Finset.one_le_prod₀ fun p hp => localCost p (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1))

private lemma sliceDisc (D : Data) (n j q r : ℕ) [NeZero j] (hj : j.Coprime q) :
    |(((Ico 0 n).filter fun x => j ∣ meval D (q*x+r)).card : ℝ) -
      mdens D j * ((Ico 0 n).card : ℝ)| ≤ (j : ℝ) := by
  let e : Equiv.Perm (ZMod j) :=
    (Units.mulLeft (ZMod.unitOfCoprime q hj.symm)).trans (Equiv.addRight (r : ZMod j))
  let F := fun x : ZMod j => mix D (e x) = 0
  have E : ((Ico 0 n).filter fun x => j ∣ meval D (q*x+r)) =
      ((Ico 0 n).filter fun x : ℕ => F (x : ZMod j)) := by
    apply filter_congr
    intro x _
    rw [meval_dvd, Nat.cast_add, Nat.cast_mul]
    rfl
  have c : mcount D j = (univ.filter F).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)).symm
  have B : (univ.filter F).card ≤ j := by
    simpa only [card_univ, ZMod.card] using card_filter_le univ F
  rw [E, mdens_eq, c, Nat.card_Ico, Nat.sub_zero]
  refine le_trans ?_ (Nat.cast_le.mpr B)
  simpa only [zero_add, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy j F 0 n

private lemma sliceCount (D : Data) (n q r : ℕ) (hr : 0 < D.large.card) (hsub : D.large ⊆ D.small)
    (hy : 2 ≤ D.limit) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x < n ∧ avoids D.small D.cutoff (q*x+r) ∧
      avoids D.large D.limit (q*x+r)) :
    (T.card:ℝ) ≤ 2 * n / mass2 (dims D) D.limit D.small.card (q * discr D.small)
      + (D.limit:ℝ)^(16*D.small.card) := by
  let d := q * discr D.small
  let P := ∏ p ∈ good D.limit D.small.card d, p
  have hP : Squarefree P := goodSquarefree _ _ _
  have loc (p) (hp : p ∈ good D.limit D.small.card d) : mdens D p = rho (dims D p) p :=
    mix_density D (mem_filter.mp hp).1 (fun h => (mem_filter.mp hp).2.2 (dvd_mul_of_dvd_right h q)) hsub
  have hpos (p) (h : p.Prime) (hp : p ∣ P) : 0 < mdens D p := by
    rw [loc p (goodMem h hp),rho]
    exact div_pos (by exact_mod_cast (dim_bounds hsub hr p).1) (by exact_mod_cast h.pos)
  have hlt (p) (h : p.Prime) (hp : p ∣ P) : mdens D p < 1 := by
    have hm := goodMem h hp
    rw [loc p hm,rho,div_lt_one (by exact_mod_cast h.pos : (0:ℝ) < p)]
    exact_mod_cast lt_of_le_of_lt (dim_bounds hsub hr p).2 (mem_filter.mp hm).2.1
  let S := PrimePairSieve.imageSieve (Ico 0 n) (fun x => meval D (q*x+r)) P hP (mdens D) (mdens_mult D) hpos hlt
  have herr : ∀ j : ℕ, j ∣ S.prodPrimes → |S.rem j| ≤ (j:ℝ) := by
    intro j hj
    let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hP.ne_zero hj⟩
    unfold S
    rw [PrimePairSieve.imageSieve_rem]
    have H : P.Coprime q := by
      apply Nat.Coprime.prod_left
      intro p hp
      rw [(goodPrime hp).coprime_iff_not_dvd]
      exact fun h => (mem_filter.mp hp).2.2 (dvd_mul_of_dvd_left h _)
    exact sliceDisc D n j q r (H.of_dvd_left hj)
  have he : S.totalMass = n := by
    change (((Ico 0 n).card : ℝ)) = n
    rw [Nat.card_Ico,Nat.sub_zero]
  have hb := sieveBound2 (dims D) S D.limit D.small.card d hy (dim_bounds hsub hr) rfl loc herr
    (he.symm ▸ Nat.cast_nonneg n)
  rw [he] at hb
  refine le_trans ?_ hb
  unfold S
  rw [PrimePairSieve.imageSieve_siftedSum, Nat.cast_le]
  refine card_le_card (fun x hx => mem_filter.mpr ?_)
  obtain ⟨hxn,hs,hl⟩ := hT x hx
  refine ⟨mem_Ico.mpr ⟨Nat.zero_le _,hxn⟩,?_⟩
  apply Nat.Coprime.prod_left
  intro p hp
  have pm := (mem_filter.mp hp).1
  rw [(goodPrime hp).coprime_iff_not_dvd,meval_dvd,mix_roots D pm]
  rintro ⟨a,ha,e⟩
  have hno : ¬ (p:ℤ) ∣ ((q*x+r:ℕ):ℤ)+a := by
    unfold used at ha
    split at ha
    · rename_i hv
      exact hs a ha p (Nat.mem_primesLE.mpr ⟨hv,goodPrime hp⟩)
    · exact hl a ha p pm
  apply hno
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast]
  exact eq_neg_iff_add_eq_zero.mp e

private lemma sliceError {N q k : ℕ} (hn : 0 < (N:ℝ)) (hq : 0 < q) (hk : k ≤ 7)
    (hl : 1 ≤ log N)
    (hs : (log N)^(7:ℝ) ≤ (q:ℝ)⁻¹ * (N:ℝ)^(1/2:ℝ)) :
    (fast 7 N:ℝ)^(16*7) * q * (log N)^k * (sqrt (log N))^(7-k) ≤ N := by
  have hf : (fast 7 N:ℝ)^(16*7) ≤ sqrt (N:ℝ) := by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (exp_pos _).le) _)
    rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn]
    apply le_of_eq
    congr 1
    norm_num
    ring
  rw [← Real.sqrt_eq_rpow, show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hs
  have hu : (log N)^k * (sqrt (log N))^(7-k) ≤ (log N)^7 := by
    have h : sqrt (log N) ≤ log N := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hl, by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hl) hl⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) h _)
      (pow_nonneg (zero_le_one.trans hl) k)).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hk])
  rw [mul_assoc _ ((log N)^k)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg q)) (hu.trans hs)
    (by positivity) (by positivity)).trans_eq ?_
  have hq' : (q:ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel_right₀ hq', Real.mul_self_sqrt hn.le]

private lemma sliceMain {x y l t c : ℝ} (k : ℕ) (hk : k ≤ 7) (hl : 0 < l) (ht : 0 < t)
    (hc : 0 < c) (hx : l / (32*7) ≤ x) (hy : t ≤ y) :
    (c/x)^k * (c/y)^(7-k) * l^k * t^(7-k) ≤ (224*c)^7 := by
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy' : 0 < y := ht.trans_le hy
  have h1 : c/x*l ≤ 224*c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hx']
    nlinarith [mul_le_mul_of_nonneg_left hx hc.le]
  have h2 : c/y*t ≤ 224*c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hy']
    nlinarith
  calc
    _ = (c/x*l)^k * (c/y*t)^(7-k) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (224*c)^k * (224*c)^(7-k) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]

theorem slice : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → cost q ≤ 2 → ∀ᶠ N : ℕ in atTop,
    ∀ (A B : Finset ℤ) (k : ℕ), A.card = 7 → B ⊆ A → B.card = k → 6 ≤ k → k ≤ 7 →
    ∀ (T : Finset ℕ) (r : ℕ), (∀ z ∈ T, z ≤ 16*N ∧ z % q = r % q ∧ avoids A (Y N) z ∧
      ∀ a ∈ B, N ≤ ((z:ℤ)+a).natAbs ∧ ((z:ℤ)+a).natAbs.Prime) →
    (T.card:ℝ)*q*(level N)^k*(root N)^(7-k) ≤ C*(N:ℝ)*(cost (discr A))^7 := by
  let K := cost (Nat.factorial 7) * 2
  have hK : 0 < K := mul_pos (zero_lt_one.trans_le (one_le_cost _)) (by norm_num)
  refine ⟨34*(224*K)^7 + 1, by positivity, ?_⟩
  intro q hq hcost
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (log_negligible 7 (1/2) (q:ℝ)⁻¹ (by norm_num) (by positivity))
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop 1024, lim.eventually_ge_atTop 2,
    (Real.tendsto_sqrt_atTop.comp lim).eventually_ge_atTop (32*(7:ℕ) : ℝ), he]
    with N hN hn hl hg heN
  intro A B k ha hba hb hk hk' T r hT
  change 2 ≤ log N at hl
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl' : 0 < log N := by linarith
  obtain ⟨hz,hzy,hy⟩ := cuts_info (r:=7) (by decide) hn hg
  let D : Data := ⟨A,B,slow N,fast 7 N⟩
  let U := T.image fun z => z/q
  have undo (z) (h : z ∈ T) : q*(z/q) + r % q = z := by
    rw [← (hT z h).2.1, Nat.div_add_mod]
  have hU : U.card = T.card := by
    apply card_image_of_injOn
    intro z hz' w hw e
    change z/q = w/q at e
    exact (undo z hz').symm.trans (by rw [e, undo w hw])
  have hx : ∀ x ∈ U, x < 16*N/q+1 ∧ avoids A (slow N) (q*x+r % q) ∧
      avoids B (fast 7 N) (q*x+r % q) := by
    intro x hx'
    obtain ⟨z, hzt, rfl⟩ := mem_image.mp hx'
    rw [undo z hzt]
    obtain ⟨hu,_,hs,hp⟩ := hT z hzt
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hu), ?_, ?_⟩
    · have hcut : slow N ≤ Y N :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt
          (Real.log_le_log hn0 (by linarith))))
      exact fun a h p hm => hs a h p (Nat.primesLE_mono hcut hm)
    · intro a h p hm
      obtain ⟨hn',hp'⟩ := hp a h
      exact strong_excl (n:=N) ⟨hp', by omega⟩ hy hm
  have hbp : 0 < B.card := by omega
  have hc := sliceCount D (16*N/q+1) q (r % q) hbp hba (hz.trans hzy) U hx
  have hd := discr_pos A
  have hd' := Nat.mul_pos hq hd
  have hca := zero_lt_one.trans_le (one_le_cost (discr A))
  have hL : cost (D.small.card.factorial * (q * discr A)) ≤ K * cost (discr A) := by
    change cost (A.card.factorial * _) ≤ _
    rw [ha]
    refine (cost_mul_le (Nat.factorial_pos _) hd').trans ?_
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((cost_mul_le hq hd).trans
      (mul_le_mul_of_nonneg_right hcost hca.le)) (zero_le_one.trans (one_le_cost _))
  have hu := two_control D hba hzy hz _ hd' hL
  rw [hU, div_eq_mul_inv] at hc
  have hbound := hc.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl)
  dsimp only [D] at hbound
  rw [hb,ha] at hbound
  have hf : (2:ℝ) * ((16*N/q+1:ℕ):ℝ) * q ≤ 34*N := by
    exact_mod_cast (show 2*(16*N/q+1)*q ≤ 34*N by
      rw [mul_assoc, add_mul, one_mul]
      have := Nat.div_mul_le_self (16*N) q
      omega)
  have hm := sliceMain k hk' hl' (Real.sqrt_pos.mpr hl') (mul_pos hK hca)
    (log_floor (log N/(32*7))) (log_floor (sqrt (log N)))
  have hs := sliceError hn0 hq hk' (by linarith) heN
  have hc1 : 1 ≤ cost (discr A)^7 := one_le_pow₀ (one_le_cost _)
  unfold root level
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg q)) (pow_nonneg hl'.le k))
    (by positivity)).trans ?_
  rw [add_mul, add_mul, add_mul]
  have hfin := (mul_le_mul_of_nonneg_left hm (show 0 ≤ (2:ℝ) * ((16*N/q+1:ℕ):ℝ) * q by positivity)).trans (mul_le_mul_of_nonneg_right hf (by positivity))
  refine le_trans ?_ (show 34*(N:ℝ)*(224*(K*cost (discr A)))^7 + N * cost (discr A)^7 ≤ _
    by exact le_of_eq (by ring))
  refine add_le_add ?_ (hs.trans (le_mul_of_one_le_right hn0.le hc1))
  apply le_trans _ hfin
  unfold fast slow
  push_cast
  exact le_of_eq (by ring)

end Crown
