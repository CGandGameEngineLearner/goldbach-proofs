import Conjectures.CenterManuscripts.PlaneMazurBound.Height

namespace PlaneWard
open WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
variable {n : ℕ} [Fact n.Prime] {E : WeierstrassCurve ℚ} [E.IsShortNF]
  (f : ZMod n →+ E.toAffine.Point) (hf : Function.Injective f)
  {u : ZMod n} (hu : u ≠ 0) (hmax : ∀ i : ZMod n, i ≠ 0 → X (f i) ≤ X (f u))

include hu hmax hf in
theorem real_order (hn : 7 ≤ n) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n/2) :
    X (f (j • u)) < X (f (i • u)) := by
  obtain ⟨k,hk⟩ := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  have one (a : ℕ) (ha : 1 < a) (h : a ≤ n/2) : Valid u (a • u) := by
    simpa only [one_smul] using Spectrum.pair hu (by decide : 1 ≤ 1) ha (by omega)
  have step (m : ℕ) (hm : 1 ≤ m) (hm' : m < n/2) :
      X (f ((m+1) • u)) < X (f (m • u)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hz : m = 0
      · subst m
        change X (f (2 • u)) < X (f ((1:ℕ) • u))
        rw [one_smul]
        have hv := one 2 (by decide) (by omega)
        exact lt_of_le_of_ne (hmax _ hv.2.1) (sub_ne_zero.mp (diff_ne f hf hv.rev))
      have hv := one (m+1) (by omega) (by omega)
      have hb : 2 • ((m+1) • u) ≠ 0 := by
        rw [←mul_smul]
        exact Spectrum.smul_ne hu (by omega) (by omega)
      have he := product_formula f hf hv hb
      have eu : u - (m+1) • u = -(m • u) := by rw [add_smul,one_smul]; abel
      have ev : u + (m+1) • u = (m+1+1) • u := by rw [add_smul (m+1) 1,one_smul,add_comm]
      have en : X (f (-(m • u))) = X (f (m • u)) := by
        rw [map_neg]
        cases f (m • u) with
        | zero => rfl
        | some x y h => simp [Point.neg_some,X]
      have ht : diff f (2 • ((m+1) • u)) u ≤ 0 := sub_nonpos.mpr (hmax _ hb)
      have ht' := mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ 4*(Y (f ((m+1) • u)))^2) ht
      rw [←he,eu,ev] at ht'
      have ha := sub_pos.mpr (ih (by omega) (by omega))
      have hl : 0 < diff f (-(m • u)) ((m+1) • u) := by unfold diff; rw [en]; exact ha
      have hne := diff_ne f hf (Spectrum.pair hu (by omega : 1 ≤ m+1) (by omega : m+1 < m+1+1) (by omega)).rev
      apply lt_of_not_ge
      intro hge
      have hh : 0 < diff f ((m+1+1) • u) ((m+1) • u) :=
        lt_of_le_of_ne (sub_nonneg.mpr hge) (Ne.symm hne)
      exact (not_lt_of_ge ht') (mul_pos (mul_pos hl (sq_pos_of_ne_zero (diff_ne f hf hv))) hh)
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (show i ≤ j by omega) with h|h
    · subst j
      exact step i hi (by omega)
    exact (step j (by omega) (by omega)).trans (ih h (by omega))

end PlaneWard

namespace PlaneWard
open WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def Lined (n : ℕ) (x : ZMod n → ℤ) (u : ZMod n) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n/2 → x (j • u) < x (i • u)

theorem positive_adapter {n : ℕ} [Fact n.Prime] (hn : 7 ≤ n) (X : ZMod n → ℚ)
    (hX : ∀ i j, Valid i j → X i ≠ X j) :
    ∃ (x : ZMod n → ℤ) (a : ℚ), 0 < a ∧
      (∀ i j, i ≠ 0 → j ≠ 0 → ((x i - x j : ℤ) : ℚ) = a * (X i - X j)) ∧
      ∀ p : ℕ, p.Prime → ∃ i j, Valid i j ∧ ¬ (p : ℤ) ∣ x i - x j := by
  obtain ⟨x,a,ha,hx,h0⟩ := integer_adapter hn X hX
  rcases ha.lt_or_gt with hu|hu
  · refine ⟨fun i => -x i,-a,neg_pos.mpr hu,?_,?_⟩
    · intro i j hi hj
      rw [show -x i - -x j = -(x i - x j) by ring,Int.cast_neg,hx _ _ hi hj,neg_mul]
    · intro p hp
      obtain ⟨i,j,hij,h⟩ := h0 p hp
      exact ⟨i,j,hij,by rw [show -x i - -x j = -(x i-x j) by ring,dvd_neg]; exact h⟩
  exact ⟨x,a,hu,hx,h0⟩

theorem lined_data {n : ℕ} [Fact n.Prime] (hn : 7 ≤ n)
    {E : WeierstrassCurve ℚ} [E.IsShortNF] (f : ZMod n →+ E.toAffine.Point)
    (hf : Function.Injective f) :
    ∃ x : ZMod n → ℤ, Configuration n x ∧ ∃ u, u ≠ 0 ∧ Lined n x u := by
  obtain ⟨x,a,ha,hx,h0⟩ := positive_adapter hn (fun i => X (f i))
    (fun i j h => sub_ne_zero.mp (diff_ne f hf h))
  refine ⟨x,⟨?_,?_,?_⟩,?_⟩
  · intro i j h e
    have ht := hx i j h.1 h.2.1
    rw [e, Int.cast_zero] at ht
    exact mul_ne_zero ha.ne' (diff_ne f hf h) ht.symm
  · intro i
    by_cases hi : i = 0
    · simp only [hi, neg_zero]
    have he : X (-(f i)) = X (f i) := by
      cases f i with
      | zero => rfl
      | some x y h => simp [Point.neg_some,X]
    have e := hx (-i) i (neg_ne_zero.mpr hi) hi
    rw [map_neg,he,sub_self,mul_zero] at e
    apply sub_eq_zero.mp
    exact_mod_cast e
  · intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    exact progression hn f hf x ha.ne' (fun i j h => hx i j h.1 h.2.1) p (h0 p hp)
  · let S := Finset.univ.erase (0:ZMod n)
    have sm : ∀ i, i ∈ S ↔ i ≠ 0 := fun i => by simp [S]
    obtain ⟨u,hu,hm⟩ := Finset.exists_max_image S (fun i => X (f i))
      ⟨1,(sm _).mpr one_ne_zero⟩
    have hu' := (sm _).mp hu
    refine ⟨u,hu',?_⟩
    intro i j hi hij hj
    have he := real_order f hf hu' (fun v hv => hm v ((sm _).mpr hv)) hn i j hi hij hj
    have h : 0 < ((x (i • u) - x (j • u) : ℤ) : ℚ) := by
      rw [hx _ _ (Spectrum.smul_ne hu' hi (by omega))
        (Spectrum.smul_ne hu' (by omega) (by omega))]
      exact mul_pos ha (sub_pos.mpr he)
    exact sub_pos.mp (by exact_mod_cast h : 0 < x (i • u) - x (j • u))

theorem lined_configuration {n : ℕ} [Fact n.Prime] (hn : 7 ≤ n)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = n) : ∃ x : ZMod n → ℤ, Configuration n x ∧ ∃ u, u ≠ 0 ∧ Lined n x u := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange E c).symm
  have hq : addOrderOf (e P) = n := (e.addOrderOf_eq P).trans ho
  exact lined_data hn (orbitMap (e P) hq) (orbit_injective _ hq)

end PlaneWard

namespace PlaneLP
open PlaneGain

def points : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 85119
  | 3 => 170238
  | 4 => 255050
  | 5 => 336249
  | 6 => 414762
  | 7 => 491773
  | 8 => 567855
  | 9 => 643324
  | 10 => 718365
  | 11 => 793097
  | 12 => 867598
  | 13 => 941920
  | 14 => 1016103
  | 15 => 1090174
  | 16 => 1164155
  | 17 => 1238062
  | 18 => 1311906
  | 19 => 1385699
  | t => 72931*t

def coeff (a b c : ℕ) : ℤ :=
  if b < min a c then
    let t := min a c - b
    3 * (points t : ℤ) - 200000 * (t : ℤ)
  else
    let t := min (max a c) b - min a c;
    -(100000 * ((3 - t : ℕ) : ℤ))

def triangle (n i j k r : ℕ) : ℤ :=
  coeff (rank n (i*r)) (rank n (j*r)) (rank n (k*r))

noncomputable def length (n : ℕ) (h : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (n/2), (min (rank n (i*r)) (rank n (j*r)) : ℕ) * h r

end PlaneLP

noncomputable section
namespace PlaneLP
open Real PlaneGain WardMin
variable {n H : ℕ} {r : ℕ → ℕ}

def bucket (H : ℕ) (r : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ H.primeFactors, if r p = k then (H.factorization p : ℝ)*log p else 0

theorem bucket_pos (H : ℕ) (r : ℕ → ℕ) (k : ℕ) : 0 ≤ bucket H r k := by
  apply Finset.sum_nonneg
  intro p hp
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  split <;> positivity

theorem parts (H : ℕ) (hr : ∀ p, r p ∈ Finset.Icc 1 (n/2)) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (n/2), f k * bucket H r k) =
      ∑ p ∈ H.primeFactors, f (r p) * H.factorization p * log p := by
  simp only [bucket,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp [mul_ite,hr p,mul_assoc]

theorem large_bucket (hn : 41 ≤ n) (hH : 0 < H) (hd : (∏ p ∈ primeSet n, p) ∣ H)
    (hr : ∀ p, r p ∈ Finset.Icc 1 (n/2)) :
    ∃ k ∈ Finset.Icc 1 (n/2), 2.94 ≤ bucket H r k := by
  have hp : Nat.Prime 19 := by decide
  have hm : 19 ∈ primeSet n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, by omega⟩
  have hv : 19 ∣ H := (Finset.dvd_prod_of_mem (fun p => p) hm).trans hd
  have hf : 19 ∈ H.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hv,hH.ne'⟩
  have he : (1:ℝ) ≤ H.factorization 19 := by
    exact_mod_cast
      (show 1 ≤ H.factorization 19 from hp.factorization_pos_of_dvd hH.ne' hv)
  have hl : 2.94 ≤ log 19 := by
    have h := log_le_log (by positivity : (0:ℝ) < 2^140)
      (show (2:ℝ)^140 ≤ 19^33 by norm_num)
    rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
    linarith only [h,log_two_gt_d9]
  refine ⟨r 19,hr 19,?_⟩
  unfold bucket
  refine le_trans ?_ (Finset.single_le_sum (f := fun p =>
    if r p = r 19 then (H.factorization p : ℝ)*log p else 0) ?_ hf)
  · simp only [ite_true,Nat.cast_ofNat]
    exact hl.trans (le_mul_of_one_le_left (by linarith only [hl]) he)
  · intro p h
    have h0 : 0 ≤ log p := log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le)
    split <;> positivity

theorem total_bucket (hn : 53 ≤ n) (hH : 0 < H) (hd : (∏ p ∈ primeSet n, p) ∣ H)
    (hr : ∀ p, r p ∈ Finset.Icc 1 (n/2)) :
    18.7 ≤ ∑ k ∈ Finset.Icc 1 (n/2), bucket H r k := by
  have h := parts H hr (fun _ => 1)
  simp only [one_mul] at h
  have hl : log H = ∑ p ∈ H.primeFactors, (H.factorization p : ℝ)*log p := by
    rw [log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  rw [h,←hl]
  let T : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  have hs : ∀ p ∈ T, Nat.Prime p ∧ p ≤ 23 := by decide +kernel
  have sz : 2^27 ≤ ∏ p ∈ T, p := by decide +kernel
  have sub : T ⊆ primeSet n := by
    intro p hv
    obtain ⟨pp,pl⟩ := hs p hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp,by omega⟩
  have hd' : (∏ p ∈ T, p) ∣ H := dvd_trans
    (Finset.prod_dvd_prod_of_subset T (primeSet n) (fun p => p) sub) hd
  have hH1 : 2^27 ≤ H := sz.trans (Nat.le_of_dvd hH hd')
  have hh := log_le_log (by positivity : (0:ℝ) < 2^27)
    (show (2:ℝ)^27 ≤ H by exact_mod_cast hH1)
  rw [log_pow,Nat.cast_ofNat] at hh
  linarith only [hh,log_two_gt_d9]

end PlaneLP
end

namespace PlaneLP
open PlaneGain PlaneWard WardMin
open scoped Classical
variable {n H : ℕ} [Fact n.Prime]

def A (n : ℕ) (r : ℕ → ℕ) (i p : ℕ) := rank n (i*r p)

def Edge (n : ℕ) (i j : ℕ) : Prop := 1 ≤ i ∧ i < j ∧ j ≤ n/2

def Gap (x : ZMod n → ℤ) (u : ZMod n) (i j : ℕ) : ℕ :=
  (x (i • u)-x (j • u)).natAbs

theorem tagged {x : ZMod n → ℤ} (hn : 41 ≤ n) (hc : Configuration n x)
    {u : ZMod n} (hu : u ≠ 0) :
    ∃ (H : ℕ) (r : ℕ → ℕ), 0 < H ∧ (∏ p ∈ primeSet n, p) ∣ H ∧
      (∀ p, r p ∈ Finset.Icc 1 (n/2)) ∧
      (∀ p : ℕ, p.Prime → ∀ i j : ℕ, Edge n i j →
        (Gap x u i j).factorization p =
          min (A n r i p) (A n r j p) * H.factorization p) := by
  obtain ⟨hne,hs,ha⟩ := hc
  obtain ⟨H,hH,hdv,he⟩ := global_scale (by omega : 7 ≤ n) hne hs ha hu
  have key (p : ℕ) : ∃ k ∈ Finset.Icc 1 (n/2), p.Prime → ∀ i j : ℕ, Edge n i j →
      (Gap x u i j).factorization p =
        min (rank n (i*k)) (rank n (j*k))*H.factorization p := by
    by_cases hp : p.Prime
    case neg => exact ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,fun h => (hp h).elim⟩
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨v,hv,d,hval⟩ := ha p hp
    obtain ⟨a,heq⟩ := representatives hv hu
    let k := a.val+1
    have eqx (t : ℕ) : x (t • u) = x ((t*k) • v) := by
      rw [mul_smul]
      rcases heq with h|h <;> simp only [k,h,smul_neg,hs]
    have hvk (t : ℕ) (ht : 1 ≤ t) (hi : t ≤ n/2) : (t*k) • v ≠ 0 := by
      have htu := Spectrum.smul_ne hu ht (by omega)
      rw [mul_smul]
      rcases heq with h|h <;> simp only [k,h,smul_neg,neg_ne_zero] <;> exact htu
    refine ⟨k,Finset.mem_Icc.mpr ⟨by unfold k; omega, by unfold k; omega⟩,?_⟩
    rintro _ i j ⟨hi,hij,hj⟩
    have ne := sub_ne_zero.mp (hne _ _ (Spectrum.pair hu hi hij (by omega)))
    rw [eqx,eqx] at ne
    unfold Gap
    rw [Nat.factorization_def _ hp,eqx,eqx,
      scale_step (by omega : 7 ≤ n) hne hs hv hval hu he]
    exact ordered (by omega : 17 ≤ n) hs hv hval (hvk i hi (by omega)) (hvk j (by omega) hj) ne
  choose r hr h using key
  exact ⟨H,r,hH,hdv,hr,h⟩

end PlaneLP

namespace PlaneLP
open PlaneGain WardMin PlaneWard Real
variable {n H : ℕ} {r : ℕ → ℕ} {x : ZMod n → ℤ} {u : ZMod n}

theorem min_product (a b c : ℕ) : min a b * c = min (a*c) (b*c) := by
  rcases le_total a b with ha|hb
  · rw [min_eq_left ha, min_eq_left (Nat.mul_le_mul_right c ha)]
  · rw [min_eq_right hb, min_eq_right (Nat.mul_le_mul_right c hb)]

theorem max_product (a b c : ℕ) : max a b * c = max (a*c) (b*c) := by
  rcases le_total a b with ha|hb
  · rw [max_eq_right ha, max_eq_right (Nat.mul_le_mul_right c ha)]
  · rw [max_eq_left hb, max_eq_left (Nat.mul_le_mul_right c hb)]
theorem normalize (s t H : ℕ) (hs : 0 < s) (ht : 0 < t)
    (α β γ : ℕ → ℕ)
    (fs : ∀ p : ℕ, p.Prime → s.factorization p = min (α p) (β p) * H.factorization p)
    (ft : ∀ p : ℕ, p.Prime → t.factorization p = min (β p) (γ p) * H.factorization p)
    (fst : ∀ p : ℕ, p.Prime → (s+t).factorization p = min (α p) (γ p) * H.factorization p) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧
      (∀ p : ℕ, p.Prime → (a*b).factorization p =
        (min (max (α p) (γ p)) (β p) - min (α p) (γ p)) * H.factorization p) ∧
      (∀ p : ℕ, p.Prime → (a+b).factorization p =
        (min (α p) (γ p) - β p) * H.factorization p) := by
  obtain ⟨a,b,hab,ea,eb⟩ := Nat.exists_coprime s t
  let g := Nat.gcd s t
  have ha : 0 < a := Nat.pos_of_mul_pos_right (ea ▸ hs : 0 < a*g)
  have hb : 0 < b := Nat.pos_of_mul_pos_right (eb ▸ ht : 0 < b*g)
  have hg : 0 < g := Nat.pos_of_mul_pos_left (ea ▸ hs : 0 < a*g)
  have es : s+t = (a+b)*g := by rw [add_mul]; exact congrArg₂ (· + ·) ea eb
  have hm (p : ℕ) : g.factorization p = min (s.factorization p) (t.factorization p) := by
    unfold g
    rw [Nat.factorization_gcd hs.ne' ht.ne']
    rfl
  have factor (p k l : ℕ) (hk : 0 < k) (e : l = k*g) :
      l.factorization p = k.factorization p + g.factorization p := by
    rw [e,Nat.factorization_mul hk.ne' hg.ne',Finsupp.add_apply]
  refine ⟨a,b,ha,hb,hab,?_,?_⟩
  · intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,Nat.sub_mul,
        min_product,max_product,min_product]
    have h1 := fs p hp
    have h2 := ft p hp
    rw [min_product] at h1 h2
    have h3 := factor p a s ha ea
    have h4 := factor p b t hb eb
    have h5 := hm p
    omega
  · intro p hp
    rw [Nat.sub_mul,min_product]
    have h1 := fs p hp
    have h2 := ft p hp
    have h3 := fst p hp
    rw [min_product] at h1 h2 h3
    have h4 := factor p (a+b) (s+t) (by omega) es
    have h5 := hm p
    omega

variable [Fact n.Prime]

theorem log_length (hr : ∀ p, r p ∈ Finset.Icc 1 (n/2))
    (hH : 0 < H) (i j : ℕ)
    (he : ∀ p : ℕ, p.Prime → (Gap x u i j).factorization p =
      min (A n r i p) (A n r j p)*H.factorization p) :
    length n (bucket H r) i j = log (Gap x u i j) := by
  unfold length
  rw [parts H hr (fun k => (↑(min (rank n (i*k)) (rank n (j*k)) : ℕ) : ℝ)),
      log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  have sub : (Gap x u i j).primeFactors ⊆ H.primeFactors := by
    intro p hp
    obtain ⟨pp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,hH.ne'⟩
    by_contra h
    have hpos := pp.factorization_pos_of_dvd hn hd
    rw [he p pp,Nat.factorization_eq_zero_of_not_dvd h,mul_zero] at hpos
    omega
  symm
  refine (Finset.sum_subset sub ?_).trans ?_
  · intro p hp h
    have h0 : (Gap x u i j).factorization p = 0 := by
      by_contra heq
      exact h (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr heq)
    simp [h0]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [he p (Nat.prime_of_mem_primeFactors hp),Nat.cast_mul]
    rfl

theorem gap_pos (hl : Lined n x u) {i j : ℕ} (he : Edge n i j) : 0 < Gap x u i j :=
  Int.natAbs_pos.mpr (sub_ne_zero.mpr (hl i j he.1 he.2.1 he.2.2).ne')

theorem gap_add (hl : Lined n x u) {i j k : ℕ} (h : Edge n i j) (h' : Edge n j k) :
    Gap x u i j + Gap x u j k = Gap x u i k := by
  have := hl i j h.1 h.2.1 h.2.2
  have := hl j k h'.1 h'.2.1 h'.2.2
  unfold Gap
  omega
end PlaneLP
