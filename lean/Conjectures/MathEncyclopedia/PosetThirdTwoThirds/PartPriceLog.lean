import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartChord

/- PriceLog -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Real
open scoped Classical
noncomputable section
namespace Balance
variable {l a b c : ℝ}

theorem log_refined (hl : 0 < l) :
    log (1+1/l) ≤ (6*l+1)/(l*(6*l+4)) := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  apply le_trans _ (sum_le_exp_of_nonneg (by positivity) 5)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem exp_small_a : 0.62 ≤ log (3 * 0.62) := by
  apply (le_log_iff_exp_le (by norm_num)).mpr
  have he := le_of_abs_le (exp_bound (x := 0.62) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

theorem exp_small_b : 0.4 ≤ log (3 * 0.4973) := by
  apply (le_log_iff_exp_le (by norm_num)).mpr
  have he := le_of_abs_le (exp_bound (x := 0.4) (by norm_num) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

theorem exp_tangent {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    1 + (1+v)*t - v^2/2 ≤ exp t := by
  have he := sum_le_exp_of_nonneg ht 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [sq_nonneg (t-v),he]

theorem tangent_gain (hl : 0 < l) (hc : 0 < c) (ha : a ≤ log (3*c))
    (j : ℕ) (hj : (1+1/l)^j ≤ 3*c)
    (hb : b ≤ l * (1/(2*l+1/3)) * (a - 1/(2*l+1/3)/2)) :
    a*l+b ≤ (j : ℝ) + l * (3*c/(1+1/l)^j - 1) := by
  let r := 1 + 1/l
  let v := 1/(2*l + 1/3)
  have hr : 0 < r := by dsimp [r];positivity
  have hv : 0 < v := by dsimp [v];positivity
  have H : l*(1+v)*log r ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (log_refined hl) (show 0 ≤ l*(1+v) by positivity))
    dsimp [v]
    field_simp
    linarith
  have he : 0 ≤ log (3*c/r^j) := log_nonneg ((one_le_div (by positivity)).mpr hj)
  have ht := exp_tangent he v
  rw [Real.exp_log (by positivity),log_div (by positivity) (by positivity),log_pow] at ht
  change b ≤ l*v*(a-v/2) at hb
  change _ ≤ (j : ℝ) + l*(3*c/r^j - 1)
  linarith only [hb, mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ l*(1+v) by positivity)]

theorem threshold_index (hl : 0 < l) (hc : 1 < 3*c) :
    ∃ j : ℕ, (1+1/l)^j ≤ 3*c ∧ 3*c ≤ (1+1/l)^(j+1) := by
  have hr : 1 < 1+1/l := lt_add_of_pos_right _ (by positivity)
  obtain ⟨n,hn,hm⟩ := bracket _ hr _ hc
  cases n with
  | zero => simp only [pow_zero] at hn;linarith
  | succ j =>
    rw [pow_succ] at hm
    exact ⟨j,le_of_mul_le_mul_right hm (by positivity),hn⟩

theorem index_long (hl : 1 ≤ l) (j : ℕ) (hj : (1+1/l)^j ≤ 3*0.62) :
    0.62*l+0.236 ≤ (j : ℝ) + l * (3*0.62/(1+1/l)^j - 1) := by
  have hp : 0 < l := by linarith
  by_cases hn : 9/4 ≤ l
  · apply tangent_gain hp (by norm_num) exp_small_a j hj
    field_simp
    let z := l-9/4
    have hz : 0 ≤ z := sub_nonneg.mpr hn
    rw [show l=z+9/4 by dsimp [z];ring]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have h₁ : 4/9 ≤ 1/l := by field_simp;linarith
  have hj' : j < 2 := by
    by_contra! hh
    have h₂ := (pow_le_pow_right₀ (show 1 ≤ 1+1/l by linarith) hh).trans hj
    nlinarith
  interval_cases j
  · norm_num;linarith
  · rw [pow_one,Nat.cast_one]
    field_simp
    nlinarith only [sq_nonneg (l-0.856/0.48)]

theorem index_short (hl : 1 ≤ l) (j : ℕ) (hj : (1+1/l)^j ≤ 3*0.4973) :
    0.4*l+0.091 ≤ (j : ℝ) + l * (3*0.4973/(1+1/l)^j - 1) := by
  have hp : 0 < l := by linarith
  by_cases hn : 3/2 ≤ l
  · apply tangent_gain hp (by norm_num) exp_small_b j hj
    field_simp
    let z := l-3/2
    have hz : 0 ≤ z := sub_nonneg.mpr hn
    rw [show l=z+3/2 by dsimp [z];ring]
    apply sub_nonneg.mp
    ring_nf
    positivity
  cases j with
  | zero => norm_num;linarith
  | succ j =>
    have h₁ : 2/3 ≤ 1/l := by field_simp;linarith
    have h₂ := (pow_le_pow_right₀ (show 1 ≤ 1+1/l by linarith) (Nat.succ_le_succ (Nat.zero_le j))).trans hj
    rw [pow_one] at h₂;linarith

end Balance
end
end

/- LimitScale -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Real
open scoped Classical
noncomputable section
namespace Balance

theorem exp_tiny {v t : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/60) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    exp (t*v+v^2/12) ≤ 1+t*v+5/8*v^2 := by
  let z := t*v+v^2/12
  have hz : 0 ≤ z := by unfold z;positivity
  have ha : z ≤ 1.002*v := by
    unfold z;linarith only [mul_le_mul_of_nonneg_right hu hv,mul_le_mul_of_nonneg_right ht' hv,hv]
  have hb : z ≤ 1/50 := by linarith
  have he := le_of_abs_le (exp_bound (x := z) (by rw [abs_of_nonneg hz];linarith) (n := 3) (by decide))
  rw [abs_of_nonneg hz] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hc : exp z ≤ 1+z+0.51*z^2 := by
    linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg z),sq_nonneg z]
  have hd := pow_le_pow_left₀ hz ha 2
  change exp z ≤ _
  linarith only [hc,hd,show z=t*v+v^2/12 by rfl,sq_nonneg v]

theorem power_tiny {l : ℝ} (hl : 60 ≤ l) {n : ℕ}
    (hn : l-1/2 ≤ n) (hn' : (n:ℝ) ≤ l+1/2) :
    let v := 1/l
    (1+v)^(n+1) ≤ 2.7186*(1+(n+1/2-l)*v+5/8*v^2) := by
  have hp : 0 < l := by linarith
  let t : ℝ := n+1/2-l
  have ht : 0 ≤ t := by unfold t;linarith
  have hu : t ≤ 1 := by unfold t;linarith
  have he : (l+1/2) * log (1+1/l) ≤ 1+(1/l)^2/12 := by
    refine (mul_le_mul_of_nonneg_left (log_refined hp) (show 0 ≤ l+1/2 by positivity)).trans ?_
    field_simp;linarith
  have hf : log (1+1/l) ≤ 1/l := by
    linarith only [log_le_sub_one_of_pos (show 0 < 1+1/l by positivity)]
  have hh : ((n+1:ℕ):ℝ) * log (1+1/l) ≤ 1+(t*(1/l)+(1/l)^2/12) := by
    rw [Nat.cast_succ,show (n:ℝ)+1=l+1/2+t by unfold t;ring]
    linarith only [he,mul_le_mul_of_nonneg_left hf ht]
  dsimp only
  refine le_trans (show (1+1/l)^(n+1) ≤ exp (1+(t*(1/l)+(1/l)^2/12)) from ?_) ?_
  · rwa [← log_le_iff_le_exp (by positivity),log_pow]
  rw [exp_add]
  exact mul_le_mul (le_trans exp_one_lt_d9.le (by norm_num)) (exp_tiny (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hl) ht hu) (exp_pos _).le (by norm_num)

theorem charge_large {k n : ℕ} {c l : ℝ} (hl : 60 ≤ l) (hn : l-1/2 ≤ n)
    (hn' : (n:ℝ) ≤ l+1/2)
    (hk : k = 1 ∧ c = 0 ∨ k = 2 ∧ c = 0.0666057) :
    let v := 1/l
    let t := (n:ℝ)+1/2-l
    charge k 0.0938 c n 0 v ≤
      2.7186 * (1+(t-c)*v+0.81*v^2) + (3*c-k*0.0938)*v +
      (c-(k-1:ℝ)*0.0938)*n*v^2 := by
  let v := 1/l
  let t := (n:ℝ)+1/2-l
  have hp : 0 < l := by linarith
  have hv : 0 ≤ v := by unfold v;positivity
  have hu : v ≤ 1/60 := one_div_le_one_div_of_le (by norm_num) hl
  have ht : 0 ≤ t := by unfold t;linarith
  have ht' : t ≤ 1 := by unfold t;linarith
  have he := power_tiny hl hn hn'
  have ha : 0 ≤ c ∧ c ≤ 1 := by rcases hk with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have hr := pow_nonneg (by positivity : 0 ≤ 1+v) n
  have hm : (1+v)^n ≤ 2.7186*1.02 := by
    refine (show (1+v)^n ≤ (1+v)^(n+1) from by
      rw [pow_succ];linarith only [mul_nonneg hr hv]).trans ?_
    refine le_trans he ?_
    change 2.7186*(1+t*v+5/8*v^2) ≤ _
    linarith only [mul_le_mul_of_nonneg_right ht' hv,mul_le_mul_of_nonneg_right hu hv,hu]
  have hb : 0 ≤ 1-c*v := by
    linarith only [mul_le_mul_of_nonneg_right ha.2 hv,hu]
  have ha₁ : patch k 1 = 0 ∧ patch k 0 ≤ 1/6 := by
    rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [patch,rise,max_def]
  dsimp only [charge]
  simp only [sub_zero,ha₁.1,zero_mul,add_zero]
  have hi := mul_le_mul_of_nonneg_right he hb
  change (1+v)^(n+1)*(1-c*v) ≤ 2.7186*(1+t*v+5/8*v^2)*(1-c*v) at hi
  rw [pow_succ] at hi
  change (1+(1-c)*v+(0-c+patch k 0)*v^2)*(1+v)^n + (3*c-k*0.0938)*v +
      (c*n-(k-1:ℝ)*0.0938*n)*v^2 ≤
    2.7186 * (1+(t-c)*v+0.81*v^2) + (3*c-k*0.0938)*v + (c-(k-1:ℝ)*0.0938)*n*v^2
  linarith only [hi,mul_le_mul_of_nonneg_right ha₁.2 (mul_nonneg (sq_nonneg v) hr),
    mul_le_mul_of_nonneg_right hm (sq_nonneg v),
    mul_nonneg (mul_nonneg ha.1 ht) (sq_nonneg v),
    mul_nonneg ha.1 (pow_nonneg hv 3),sq_nonneg v]

end Balance
end
end

/- LimitWait -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Real
open scoped Classical
noncomputable section
namespace Balance

theorem large_index {l : ℝ} (hl : 60 ≤ l) :
    ∃ n : ℕ, 1 ≤ n ∧ l-1/2 ≤ n ∧ (n:ℝ) ≤ l+1/2 := by
  refine ⟨⌊l+1/2⌋₊,?_,?_,Nat.floor_le (by linarith)⟩
  · have he := Nat.lt_floor_add_one (l+1/2)
    exact_mod_cast (show (1:ℝ) ≤ ⌊l+1/2⌋₊ by linarith)
  · linarith only [Nat.lt_floor_add_one (l+1/2)]

theorem large_pay {k n : ℕ} {c l z B η : ℝ} (hl : 60 ≤ l)
    (hn : l-1/2 ≤ n) (hn' : (n:ℝ) ≤ l+1/2)
    (hk : k = 1 ∧ c = 0 ∧ η = 0.0938 ∧ B ≤ 0.472 ∨
      k = 2 ∧ c = 0.0666057 ∧ η = 0.0735 ∧ B ≤ 0.407) :
    charge k 0.0938 c n 0 (1/l) ≤ pay k 0.0938 c n 0 B η z * (1/l) := by
  have hp : 0 < l := by linarith
  have hv : 0 < 1/l := one_div_pos.mpr hp
  have hu : (1/l)^2 ≤ 1/60*(1/l) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hl) hv.le
  have he : l*(1/l) = 1 := mul_one_div_cancel hp.ne'
  have h₂ : (l-1/2)*(1/l)^2 ≤ n*(1/l)^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have h₃ := congrArg (· * (1/l)) he
  refine (charge_large hl hn hn' (by
    rcases hk with h|h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨h.1,h.2.1⟩)).trans ?_
  rcases hk with ⟨rfl,rfl,rfl,hb⟩|⟨rfl,rfl,rfl,hb⟩ <;>
    simp only [pay,requireCost,Nat.cast_ofNat,Nat.cast_one,show (2:ℕ) ≠ 1 by decide,ite_true,ite_false] <;>
    linarith only [hv,hu,he,h₂,h₃,mul_le_mul_of_nonneg_right hb hv.le]

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

theorem Opposed.large (o : Opposed S x y) (hl : 60 ≤ scale S x y) {k : ℕ} {η B : ℝ}
    (hk : k = 1 ∧ η = 0.0938 ∧ B ≤ 0.472 ∨ k = 2 ∧ η = 0.0735 ∧ B ≤ 0.407) :
    B + η * measureWait k (wait S x) (wait S y) ≤ delta S x y := by
  obtain ⟨n,h₁,hn,hn'⟩ := large_index hl
  rcases hk with ⟨rfl,rfl,hb⟩|⟨rfl,rfl,hb⟩
  · have g : Gauge 1 0.0938 0 n 0 := ⟨h₁,le_rfl,zero_le_one,Or.inl (by norm_num)⟩
    exact o.paid g (large_pay hl hn hn' (Or.inl ⟨rfl,rfl,rfl,hb⟩))
  · have g : Gauge 2 0.0938 0.0666057 n 0 := by
      refine ⟨h₁,le_rfl,zero_le_one,Or.inr ⟨rfl,?_,?_,?_,?_,⟨0.434,?_⟩⟩⟩ <;> norm_num
    exact o.paid g (large_pay hl hn hn' (Or.inr ⟨rfl,rfl,rfl,hb⟩))

end Balance
end
end

/- WindowSound -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open scoped Classical
noncomputable section
namespace Balance

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}
variable {L : Band} {p : Pane} {b : ℚ}

def Band.valid (L : Band) :=
  (L.k = 1 ∧ (L.rate:ℝ) = 0.0938 ∧ (L.level:ℝ) ≤ 0.472) ∨
  (L.k = 2 ∧ (L.rate:ℝ) = 0.0735 ∧ (L.level:ℝ) ≤ 0.407)

def Band.test (L : Band) (S : Finset P) (x y : P) :=
  (L.level:ℝ) + L.rate * measureWait L.k (wait S x) (wait S y) ≤ delta S x y

theorem Pane.sound (h : p.verify L b = true) (o : Opposed S x y)
    (hz : (L.start:ℝ) ≤ measureWait L.k (wait S x) (wait S y))
    (hl : (p.a:ℝ) ≤ 1/scale S x y) (hu : 1/scale S x y ≤ b) : L.test S x y := by
  unfold verify at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hn,hu₀,hu₁,hs,ht,ha,hp,hd,hg,hz',h₁,h₂⟩ := h
  have g : Gauge L.k p.s p.c p.n p.u := by
    refine ⟨hn,by exact_mod_cast hu₀,by exact_mod_cast hu₁,?_⟩
    rcases hg with ⟨hk,hc⟩|⟨hk,hc,h₆,hw,hr,hc'⟩
    · exact Or.inl ⟨hk,by exact_mod_cast hc,by exact_mod_cast hs,by have ht := (Rat.cast_le (K := ℝ)).mpr ht;push_cast at ht;exact ht⟩
    · exact Or.inr ⟨hk,by exact_mod_cast hs,by have ht := (Rat.cast_le (K := ℝ)).mpr ht;push_cast at ht;exact ht,by exact_mod_cast hc,
        by have ht := (Rat.cast_le (K := ℝ)).mpr h₆;push_cast at ht;exact ht,⟨p.w,by exact_mod_cast hw,by exact_mod_cast hr,by have ht := (Rat.cast_le (K := ℝ)).mpr hc';push_cast at ht;exact ht⟩⟩
  refine o.cover (z := p.z) g (by exact_mod_cast hp) ?_ (by exact_mod_cast ha) hl hu ?_ ?_ ?_
  · unfold slope
    split at hd <;> rename_i he
    · rw [ite_eq_left he];exact_mod_cast hd
    · rw [ite_eq_right he];exact_mod_cast hd
  · rcases hz' with he|⟨hx,hy⟩
    · exact Or.inl (le_trans (by exact_mod_cast he : (p.z:ℝ) ≤ L.start) hz)
    · rw [arcQ_cast,Rat.cast_add,Rat.cast_mul] at hx hy
      exact Or.inr ⟨_,hx,hy⟩
  · rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,fee_cast,pay_cast] at h₁
    exact h₁
  · rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,fee_cast,pay_cast] at h₂
    exact h₂

theorem Pane.all_sound (o : Opposed S x y) (hv : L.valid)
    (hz : (L.start:ℝ) ≤ measureWait L.k (wait S x) (wait S y))
    (ps : List Pane) (h : coverQ L ps b = true) (hu : 1/scale S x y ≤ b) : L.test S x y := by
  induction ps generalizing b with
  | nil =>
    rw [coverQ,decide_eq_true_eq] at h
    have ht : 1 / scale S x y ≤ 1/60 := hu.trans (by have hh := (Rat.cast_le (K := ℝ)).mpr h;push_cast at hh;exact hh)
    exact o.large ((one_div_le_one_div o.positive (by norm_num : (0:ℝ) < 60)).mp ht) hv
  | cons p ps ih =>
    rw [coverQ,Bool.and_eq_true] at h
    rcases le_total (p.a:ℝ) (1/scale S x y) with he|he
    · exact sound h.1 o hz he hu
    · exact ih h.2 he

theorem Pane.certified (o : Opposed S x y) (hv : L.valid)
    (hz : (L.start:ℝ) ≤ measureWait L.k (wait S x) (wait S y))
    {ps : List Pane} (h : coverQ L ps 1 = true) : L.test S x y := by
  apply all_sound o hv hz ps h
  rw [Rat.cast_one]
  exact (div_le_one o.positive).mpr o.one

end Balance
end
end

/- WindowData -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open scoped Classical
namespace Balance
def goal1at0 : Band := ⟨1,(469/5000),(453/1000),0⟩
def set1at0 : List Pane := [
  ⟨1361,1,0,2200,0,663325,1,22778⟩,
  ⟨1746,1,40,1850,0,608277,1,26635⟩,
  ⟨2144,1,80,1550,0,556777,4,30161⟩,
  ⟨2377,2,15,938,0,433129,4,29314⟩,
  ⟨2743,2,45,950,0,435890,5,34022⟩,
  ⟨3274,2,90,1100,0,469042,5,40175⟩,
  ⟨3920,3,50,938,0,433129,6,43658⟩,
  ⟨4678,4,20,938,0,433129,6,46817⟩,
  ⟨5595,5,5,938,0,433129,7,58073⟩,
  ⟨6662,6,5,938,0,433129,8,67825⟩,
  ⟨7880,7,20,938,0,433129,10,77669⟩,
  ⟨9252,8,50,938,0,433129,11,92957⟩,
  ⟨10774,9,95,938,0,433129,12,107663⟩,
  ⟨12447,11,55,938,0,433129,14,123784⟩,
  ⟨14270,13,30,938,0,433129,16,141072⟩,
  ⟨16245,15,20,938,0,433129,18,160251⟩,
  ⟨18372,17,25,938,0,433129,20,181228⟩,
  ⟨20649,19,45,938,0,433129,22,203452⟩,
  ⟨23078,21,80,938,0,433129,25,227337⟩,
  ⟨25656,24,30,938,0,433129,27,252676⟩,
  ⟨28387,26,95,938,0,433129,30,280015⟩,
  ⟨31268,29,75,938,0,433129,33,308723⟩,
  ⟨34352,32,75,938,0,433129,36,338834⟩,
  ⟨37587,35,90,938,0,433129,40,371444⟩,
  ⟨40973,39,20,938,0,433129,43,405351⟩,
  ⟨44561,42,70,938,0,433129,47,441098⟩,
  ⟨48351,46,40,938,0,433129,51,478817⟩,
  ⟨52293,50,25,938,0,433129,55,518625⟩,
  ⟨56437,54,30,938,0,433129,55,530867⟩,
  ⟨60000,58,20,938,0,433129,55,503036⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified1at0 : Pane.coverQ goal1at0 set1at0 1 = true := by decide +kernel

def goal1at4 : Band := ⟨1,(469/5000),(463/1000),4⟩
def set1at4 : List Pane := [
  ⟨2666,1,45,3150,0,793726,0,40000⟩,
  ⟨3025,2,75,1300,0,509902,0,40000⟩,
  ⟨3225,3,5,938,0,433129,0,40000⟩,
  ⟨3455,3,25,938,0,433129,6,41415⟩,
  ⟨3815,3,55,950,0,435890,6,46043⟩,
  ⟨4255,3,95,938,0,433129,6,49237⟩,
  ⟨4797,4,45,938,0,433129,7,53743⟩,
  ⟨5444,5,5,938,0,433129,7,58167⟩,
  ⟨6196,5,75,938,0,433129,8,67031⟩,
  ⟨7042,6,55,938,0,433129,9,74689⟩,
  ⟨7989,7,45,938,0,433129,10,83358⟩,
  ⟨9039,8,45,938,0,433129,11,93405⟩,
  ⟨10191,9,55,938,0,433129,12,104598⟩,
  ⟨11442,10,75,938,0,433129,13,116386⟩,
  ⟨12793,12,5,938,0,433129,15,129122⟩,
  ⟨14298,13,50,938,0,433129,16,143922⟩,
  ⟨15903,15,5,938,0,433129,18,159538⟩,
  ⟨17609,16,70,938,0,433129,20,175843⟩,
  ⟨19414,18,45,938,0,433129,21,194072⟩,
  ⟨21372,20,35,938,0,433129,23,213105⟩,
  ⟨23430,22,35,938,0,433129,26,233498⟩,
  ⟨25590,24,45,938,0,433129,28,255569⟩,
  ⟨27901,26,70,938,0,433129,30,278313⟩,
  ⟨30312,29,5,938,0,433129,33,302481⟩,
  ⟨32876,31,55,938,0,433129,35,327778⟩,
  ⟨35540,34,15,938,0,433129,38,354890⟩,
  ⟨38356,36,90,938,0,433129,41,382920⟩,
  ⟨41272,39,75,938,0,433129,44,412483⟩,
  ⟨44341,42,75,938,0,433129,47,442986⟩,
  ⟨47561,45,90,938,0,433129,51,475371⟩,
  ⟨50932,49,20,938,0,433129,54,509186⟩,
  ⟨54456,52,65,938,0,433129,55,535553⟩,
  ⟨58080,56,20,938,0,433129,55,518947⟩,
  ⟨60000,59,5,938,0,433129,55,501970⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified1at4 : Pane.coverQ goal1at4 set1at4 1 = true := by decide +kernel

def goal1at5 : Band := ⟨1,(469/5000),(117/250),5⟩
def set1at5 : List Pane := [
  ⟨3365,1,65,3450,0,830663,0,50000⟩,
  ⟨3884,3,55,1350,0,519616,0,50000⟩,
  ⟨4071,3,90,950,0,435890,0,50000⟩,
  ⟨4343,4,15,938,0,433129,0,50000⟩,
  ⟨4685,4,45,938,0,433129,7,54661⟩,
  ⟨5130,4,85,938,0,433129,7,58256⟩,
  ⟨5608,5,30,938,0,433129,8,62220⟩,
  ⟨6204,5,85,938,0,433129,8,67856⟩,
  ⟨6892,6,50,938,0,433129,9,74261⟩,
  ⟨7628,7,20,938,0,433129,10,80512⟩,
  ⟨8471,8,0,938,0,433129,10,87804⟩,
  ⟨9414,8,90,938,0,433129,11,97402⟩,
  ⟨10405,9,85,938,0,433129,12,107203⟩,
  ⟨11497,10,90,938,0,433129,13,117292⟩,
  ⟨12690,12,5,938,0,433129,15,129362⟩,
  ⟨13932,13,25,938,0,433129,16,142348⟩,
  ⟨15277,14,55,938,0,433129,17,154929⟩,
  ⟨16722,15,95,938,0,433129,19,169403⟩,
  ⟨18268,17,45,938,0,433129,20,184139⟩,
  ⟨19915,19,5,938,0,433129,22,200872⟩,
  ⟨21664,20,75,938,0,433129,24,218195⟩,
  ⟨23513,22,55,938,0,433129,26,236527⟩,
  ⟨25463,24,45,938,0,433129,28,255976⟩,
  ⟨27514,26,45,938,0,433129,30,276497⟩,
  ⟨29666,28,55,938,0,433129,32,297907⟩,
  ⟨31919,30,75,938,0,433129,35,320434⟩,
  ⟨34273,33,5,938,0,433129,37,344322⟩,
  ⟨36727,35,45,938,0,433129,40,368946⟩,
  ⟨39283,37,95,938,0,433129,42,394651⟩,
  ⟨41991,40,60,938,0,433129,45,421685⟩,
  ⟨44800,43,35,938,0,433129,48,450164⟩,
  ⟨47710,46,20,938,0,433129,51,479647⟩,
  ⟨50771,49,20,938,0,433129,54,510082⟩,
  ⟨53934,52,30,938,0,433129,55,534342⟩,
  ⟨57249,55,55,938,0,433129,55,524354⟩,
  ⟨60000,58,60,938,0,433129,55,501437⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified1at5 : Pane.coverQ goal1at5 set1at5 1 = true := by decide +kernel

def goal1at6 : Band := ⟨1,(469/5000),(59/125),6⟩
def set1at6 : List Pane := [
  ⟨4056,1,85,3650,0,854401,0,60000⟩,
  ⟨4722,4,30,1450,0,538517,0,60000⟩,
  ⟨4901,4,75,1000,0,447214,0,60000⟩,
  ⟨5102,4,95,938,0,433129,0,60000⟩,
  ⟨5319,5,15,938,0,433129,8,61292⟩,
  ⟨5599,5,40,938,0,433129,8,64650⟩,
  ⟨5993,5,75,938,0,433129,8,67369⟩,
  ⟨6414,6,15,938,0,433129,9,70620⟩,
  ⟨6902,6,60,938,0,433129,9,76128⟩,
  ⟨7479,7,15,938,0,433129,10,80254⟩,
  ⟨8117,7,75,938,0,433129,10,86870⟩,
  ⟨8795,8,40,938,0,433129,11,93980⟩,
  ⟨9579,9,15,938,0,433129,12,100587⟩,
  ⟨10415,9,95,938,0,433129,13,108297⟩,
  ⟨11299,10,80,938,0,433129,13,116920⟩,
  ⟨12285,11,75,938,0,433129,14,126393⟩,
  ⟨13320,12,75,938,0,433129,16,136787⟩,
  ⟨14456,13,85,938,0,433129,17,148133⟩,
  ⟨15642,15,0,938,0,433129,18,160437⟩,
  ⟨16929,16,25,938,0,433129,19,172732⟩,
  ⟨18268,17,55,938,0,433129,21,186032⟩,
  ⟨19707,18,95,938,0,433129,22,200445⟩,
  ⟨21196,20,40,938,0,433129,24,215355⟩,
  ⟨22787,21,95,938,0,433129,25,230968⟩,
  ⟨24479,23,60,938,0,433129,27,247940⟩,
  ⟨26220,25,30,938,0,433129,29,265725⟩,
  ⟨28063,27,10,938,0,433129,31,283983⟩,
  ⟨30007,29,0,938,0,433129,33,303365⟩,
  ⟨32002,30,95,938,0,433129,35,323822⟩,
  ⟨34097,33,0,938,0,433129,37,344720⟩,
  ⟨36294,35,15,938,0,433129,40,366431⟩,
  ⟨38592,37,40,938,0,433129,42,389889⟩,
  ⟨40991,39,75,938,0,433129,44,413782⟩,
  ⟨43491,42,20,938,0,433129,47,439258⟩,
  ⟨46093,44,75,938,0,433129,50,465509⟩,
  ⟨48795,47,40,938,0,433129,53,492782⟩,
  ⟨51599,50,15,938,0,433129,55,520835⟩,
  ⟨54504,53,0,938,0,433129,55,536696⟩,
  ⟨57561,56,0,938,0,433129,55,521803⟩,
  ⟨60000,58,75,938,0,433129,55,501010⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified1at6 : Pane.coverQ goal1at6 set1at6 1 = true := by decide +kernel

def goal2at0 : Band := ⟨2,(147/2000),(387/1000),0⟩
def set2at0 : List Pane := [
  ⟨1354,1,5,2500,1321488,707107,1,38049⟩,
  ⟨1658,1,35,2200,1227123,663325,1,44205⟩,
  ⟨1739,1,45,2100,1192694,648075,4,45706⟩,
  ⟨1829,1,55,2000,1156725,632456,4,47355⟩,
  ⟨2197,2,0,1250,833333,500000,4,48495⟩,
  ⟨2377,2,25,938,667149,433129,4,46390⟩,
  ⟨2527,2,40,938,667149,433129,5,52399⟩,
  ⟨2734,2,60,1000,701857,447214,5,56656⟩,
  ⟨3315,3,0,938,667149,433129,5,59981⟩,
  ⟨3862,3,55,938,667149,433129,6,65845⟩,
  ⟨4666,4,25,938,667149,433129,6,68897⟩,
  ⟨5651,5,15,938,667149,433129,7,82454⟩,
  ⟨6774,6,20,938,667149,433129,8,94290⟩,
  ⟨8041,7,40,938,667149,433129,10,111043⟩,
  ⟨9455,8,75,938,667149,433129,11,130378⟩,
  ⟨11062,10,25,938,667149,433129,13,147142⟩,
  ⟨12768,11,90,938,667149,433129,14,170662⟩,
  ⟨14663,13,70,938,667149,433129,16,193702⟩,
  ⟨16753,15,70,938,667149,433129,18,219003⟩,
  ⟨19039,17,90,938,667149,433129,20,246318⟩,
  ⟨21555,20,30,938,667149,433129,23,277750⟩,
  ⟨24237,22,90,938,667149,433129,26,311254⟩,
  ⟨27145,25,70,938,667149,433129,29,347152⟩,
  ⟨30251,28,70,938,667149,433129,32,386399⟩,
  ⟨33555,31,90,938,667149,433129,35,427922⟩,
  ⟨37131,35,35,938,667149,433129,39,472395⟩,
  ⟨40956,39,5,938,667149,433129,43,520330⟩,
  ⟨44959,42,95,938,667149,433129,47,571681⟩,
  ⟨49251,47,10,938,667149,433129,51,625091⟩,
  ⟨53774,51,50,938,667149,433129,55,681143⟩,
  ⟨58543,56,15,938,667149,433129,55,667906⟩,
  ⟨60000,59,35,938,667149,433129,55,650949⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified2at0 : Pane.coverQ goal2at0 set2at0 1 = true := by decide +kernel

def goal2at6 : Band := ⟨2,(147/2000),(39/100),6⟩
def set2at6 : List Pane := [
  ⟨2381,1,55,2900,1427615,761578,0,60000⟩,
  ⟨2755,2,55,1350,882345,519616,0,60000⟩,
  ⟨3275,3,0,938,667149,433129,0,60000⟩,
  ⟨3765,3,50,938,667149,433129,6,64316⟩,
  ⟨4479,4,10,938,667149,433129,6,70828⟩,
  ⟨5177,4,80,938,667149,433129,7,82662⟩,
  ⟨6061,5,60,938,667149,433129,8,91032⟩,
  ⟨7134,6,60,938,667149,433129,9,102740⟩,
  ⟨8301,7,70,938,667149,433129,10,117856⟩,
  ⟨9716,9,0,938,667149,433129,11,133358⟩,
  ⟨11269,10,50,938,667149,433129,13,151943⟩,
  ⟨13015,12,15,938,667149,433129,15,171311⟩,
  ⟨14956,14,0,938,667149,433129,16,196037⟩,
  ⟨17041,16,0,938,667149,433129,18,221636⟩,
  ⟨19272,18,15,938,667149,433129,21,250356⟩,
  ⟨21702,20,50,938,667149,433129,23,280305⟩,
  ⟨24310,23,0,938,667149,433129,26,313009⟩,
  ⟨27086,25,70,938,667149,433129,29,347850⟩,
  ⟨30089,28,60,938,667149,433129,32,385147⟩,
  ⟨33290,31,70,938,667149,433129,35,425492⟩,
  ⟨36713,35,0,938,667149,433129,39,468158⟩,
  ⟨40312,38,50,938,667149,433129,42,514096⟩,
  ⟨44182,42,25,938,667149,433129,46,562450⟩,
  ⟨48302,46,25,938,667149,433129,51,614289⟩,
  ⟨52622,50,45,938,667149,433129,55,669800⟩,
  ⟨57177,54,90,938,667149,433129,55,680390⟩,
  ⟨60000,58,65,938,667149,433129,55,650541⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified2at6 : Pane.coverQ goal2at6 set2at6 1 = true := by decide +kernel

def goal2at7 : Band := ⟨2,(147/2000),(397/1000),7⟩
def set2at7 : List Pane := [
  ⟨2814,1,70,3150,1483175,793726,0,70000⟩,
  ⟨3406,3,10,1350,882345,519616,0,70000⟩,
  ⟨3601,3,50,950,673936,435890,0,70000⟩,
  ⟨3737,3,65,938,667149,433129,6,70149⟩,
  ⟨4278,4,0,938,667149,433129,6,71612⟩,
  ⟨4758,4,50,938,667149,433129,7,78080⟩,
  ⟨5461,5,10,938,667149,433129,7,83063⟩,
  ⟨6146,5,80,938,667149,433129,8,94736⟩,
  ⟨6975,6,55,938,667149,433129,9,103426⟩,
  ⟨7941,7,45,938,667149,433129,10,114111⟩,
  ⟨9049,8,50,938,667149,433129,11,127362⟩,
  ⟨10252,9,65,938,667149,433129,12,142604⟩,
  ⟨11706,11,0,938,667149,433129,13,158099⟩,
  ⟨13198,12,45,938,667149,433129,15,178100⟩,
  ⟨14886,14,5,938,667149,433129,17,197087⟩,
  ⟨16674,15,80,938,667149,433129,18,220036⟩,
  ⟨18604,17,65,938,667149,433129,20,244172⟩,
  ⟨20679,19,65,938,667149,433129,22,269731⟩,
  ⟨22902,21,80,938,667149,433129,25,298201⟩,
  ⟨25355,24,15,938,667149,433129,27,328059⟩,
  ⟨27923,26,65,938,667149,433129,30,361051⟩,
  ⟨30669,29,30,938,667149,433129,33,395332⟩,
  ⟨33613,32,15,938,667149,433129,36,432196⟩,
  ⟨36755,35,20,938,667149,433129,39,471827⟩,
  ⟨40046,38,40,938,667149,433129,42,513640⟩,
  ⟨43537,41,80,938,667149,433129,46,558113⟩,
  ⟨47250,45,40,938,667149,433129,50,604922⟩,
  ⟨51162,49,20,938,667149,433129,54,654750⟩,
  ⟨55319,53,25,938,667149,433129,55,691786⟩,
  ⟨59650,57,50,938,667149,433129,55,653948⟩,
  ⟨60000,60,0,938,667149,433129,55,649589⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified2at7 : Pane.coverQ goal2at7 set2at7 1 = true := by decide +kernel

def goal2at8 : Band := ⟨2,(147/2000),(403/1000),8⟩
def set2at8 : List Pane := [
  ⟨3236,1,80,3400,1530856,824622,0,80000⟩,
  ⟨3856,3,55,1450,929433,538517,0,80000⟩,
  ⟨4219,4,5,1050,729219,458258,0,80000⟩,
  ⟨4461,4,35,938,667149,433129,0,80000⟩,
  ⟨4632,4,55,938,667149,433129,7,80627⟩,
  ⟨4757,4,70,938,667149,433129,7,82723⟩,
  ⟨5304,5,5,938,667149,433129,7,83432⟩,
  ⟨5773,5,55,938,667149,433129,8,91646⟩,
  ⟨6427,6,10,938,667149,433129,8,95437⟩,
  ⟨7051,6,75,938,667149,433129,9,106688⟩,
  ⟨7830,7,45,938,667149,433129,10,114704⟩,
  ⟨8743,8,30,938,667149,433129,11,124462⟩,
  ⟨9747,9,25,938,667149,433129,12,136781⟩,
  ⟨10845,10,30,938,667149,433129,13,150712⟩,
  ⟨12038,11,45,938,667149,433129,14,165800⟩,
  ⟨13328,12,70,938,667149,433129,15,181384⟩,
  ⟨14819,14,10,938,667149,433129,17,198569⟩,
  ⟨16353,15,60,938,667149,433129,18,218554⟩,
  ⟨18032,17,20,938,667149,433129,20,239577⟩,
  ⟨19904,19,0,938,667149,433129,22,262004⟩,
  ⟨21784,20,85,938,667149,433129,24,287148⟩,
  ⟨23802,22,80,938,667149,433129,26,312376⟩,
  ⟨25968,24,90,938,667149,433129,28,339327⟩,
  ⟨28315,27,15,938,667149,433129,31,368016⟩,
  ⟨30826,29,60,938,667149,433129,33,399899⟩,
  ⟨33517,32,20,938,667149,433129,36,433615⟩,
  ⟨36327,34,95,938,667149,433129,39,469691⟩,
  ⟨39264,37,80,938,667149,433129,42,507412⟩,
  ⟨42401,40,85,938,667149,433129,45,546753⟩,
  ⟨45760,44,10,938,667149,433129,49,588673⟩,
  ⟨49295,47,55,938,667149,433129,52,633798⟩,
  ⟨53001,51,15,938,667149,433129,55,679404⟩,
  ⟨56870,54,95,938,667149,433129,55,681090⟩,
  ⟨60000,58,50,938,667149,433129,55,648772⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified2at8 : Pane.coverQ goal2at8 set2at8 1 = true := by decide +kernel

def goal2at10 : Band := ⟨2,(147/2000),(407/1000),10⟩
def set2at10 : List Pane := [
  ⟨4152,2,15,3850,1597757,877497,0,100000⟩,
  ⟨5045,4,60,1450,929433,538517,0,100000⟩,
  ⟨5423,5,25,1050,729219,458258,0,100000⟩,
  ⟨5635,5,55,938,667149,433129,0,100000⟩,
  ⟨5755,5,70,938,667149,433129,0,100000⟩,
  ⟨6293,6,5,938,667149,433129,0,100000⟩,
  ⟨6708,6,50,938,667149,433129,9,104443⟩,
  ⟨7360,7,5,938,667149,433129,9,108156⟩,
  ⟨7927,7,65,938,667149,433129,10,118544⟩,
  ⟨8656,8,30,938,667149,433129,11,125754⟩,
  ⟨9518,9,10,938,667149,433129,12,134485⟩,
  ⟨10517,10,5,938,667149,433129,12,145819⟩,
  ⟨11610,11,10,938,667149,433129,14,159871⟩,
  ⟨12750,12,20,938,667149,433129,15,175278⟩,
  ⟨13987,13,40,938,667149,433129,16,190752⟩,
  ⟨15271,14,65,938,667149,433129,17,206543⟩,
  ⟨16758,16,5,938,667149,433129,19,224399⟩,
  ⟨18285,17,55,938,667149,433129,20,243645⟩,
  ⟨19960,19,15,938,667149,433129,22,264861⟩,
  ⟨21686,20,85,938,667149,433129,24,287377⟩,
  ⟨23554,22,65,938,667149,433129,26,310469⟩,
  ⟨25519,24,55,938,667149,433129,28,335549⟩,
  ⟨27631,26,60,938,667149,433129,30,361897⟩,
  ⟨29841,28,75,938,667149,433129,32,389846⟩,
  ⟨32233,31,5,938,667149,433129,35,419813⟩,
  ⟨34739,33,50,938,667149,433129,37,451522⟩,
  ⟨37425,36,10,938,667149,433129,40,485484⟩,
  ⟨40231,38,85,938,667149,433129,43,521551⟩,
  ⟨43215,41,75,938,667149,433129,46,559136⟩,
  ⟨46347,44,80,938,667149,433129,50,598912⟩,
  ⟨49703,48,5,938,667149,433129,53,641277⟩,
  ⟨53183,51,45,938,667149,433129,55,682638⟩,
  ⟨56869,55,5,938,667149,433129,55,680554⟩,
  ⟨60000,58,50,938,667149,433129,55,648228⟩]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem verified2at10 : Pane.coverQ goal2at10 set2at10 1 = true := by decide +kernel

end Balance
end

/- Separation -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open scoped Classical
noncomputable section
namespace Balance

structure WaitSeparation (a b d : ℝ) : Prop where
  short : 2/3 ≤ d
  b1_0 : 0.453 + 0.0938 * max a b ≤ d
  b1_4 : 4 ≤ max a b → 0.463 + 0.0938 * max a b ≤ d
  b1_5 : 5 ≤ max a b → 0.468 + 0.0938 * max a b ≤ d
  b1_6 : 6 ≤ max a b → 0.472 + 0.0938 * max a b ≤ d
  b2_0 : 0.387 + 0.0735 * (a+b) ≤ d
  b2_6 : 6 ≤ (a+b) → 0.39 + 0.0735 * (a+b) ≤ d
  b2_7 : 7 ≤ (a+b) → 0.397 + 0.0735 * (a+b) ≤ d
  b2_8 : 8 ≤ (a+b) → 0.403 + 0.0735 * (a+b) ≤ d
  b2_10 : 10 ≤ (a+b) → 0.407 + 0.0735 * (a+b) ≤ d

theorem WaitSeparation.comparable {a b d : ℝ} (ha : 1 ≤ a) (hl : a ≤ d) (hr : b ≤ d) :
    WaitSeparation a b d := by
  have hm := max_le hl hr
  constructor <;> intros <;> linarith only [hl,hr,ha,hm]

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

theorem Opposed.strong (o : Opposed S x y) : WaitSeparation (wait S x) (wait S y) (delta S x y) := by
  have hx := wait_one o.fwd.left
  have hy := wait_one o.fwd.right
  have hm : 1 ≤ max (wait S x) (wait S y) := hx.trans (le_max_left ..)
  constructor
  · exact o.prof.strict.le
  · have hv : goal1at0.valid := by norm_num [Band.valid,goal1at0]
    have he := Pane.certified o hv (by norm_num [goal1at0,measureWait];rw [← le_max_iff];linarith) verified1at0
    norm_num [Band.test,goal1at0,measureWait] at he ⊢
    exact he
  · intro hz
    have hv : goal1at4.valid := by norm_num [Band.valid,goal1at4]
    have he := Pane.certified o hv (by norm_num [goal1at4,measureWait];rw [← le_max_iff];exact hz) verified1at4
    norm_num [Band.test,goal1at4,measureWait] at he ⊢
    exact he
  · intro hz
    have hv : goal1at5.valid := by norm_num [Band.valid,goal1at5]
    have he := Pane.certified o hv (by norm_num [goal1at5,measureWait];rw [← le_max_iff];exact hz) verified1at5
    norm_num [Band.test,goal1at5,measureWait] at he ⊢
    exact he
  · intro hz
    have hv : goal1at6.valid := by norm_num [Band.valid,goal1at6]
    have he := Pane.certified o hv (by norm_num [goal1at6,measureWait];rw [← le_max_iff];exact hz) verified1at6
    norm_num [Band.test,goal1at6,measureWait] at he ⊢
    exact he
  · have hv : goal2at0.valid := by norm_num [Band.valid,goal2at0]
    have he := Pane.certified o hv (by norm_num [goal2at0,measureWait];linarith) verified2at0
    norm_num [Band.test,goal2at0,measureWait] at he ⊢
    exact he
  · intro hz
    have hv : goal2at6.valid := by norm_num [Band.valid,goal2at6]
    have he := Pane.certified o hv (by norm_num [goal2at6,measureWait];exact hz) verified2at6
    norm_num [Band.test,goal2at6,measureWait] at he ⊢
    exact he
  · intro hz
    have hv : goal2at7.valid := by norm_num [Band.valid,goal2at7]
    have he := Pane.certified o hv (by norm_num [goal2at7,measureWait];exact hz) verified2at7
    norm_num [Band.test,goal2at7,measureWait] at he ⊢
    exact he
  · intro hz
    have hv : goal2at8.valid := by norm_num [Band.valid,goal2at8]
    have he := Pane.certified o hv (by norm_num [goal2at8,measureWait];exact hz) verified2at8
    norm_num [Band.test,goal2at8,measureWait] at he ⊢
    exact he
  · intro hz
    have hv : goal2at10.valid := by norm_num [Band.valid,goal2at10]
    have he := Pane.certified o hv (by norm_num [goal2at10,measureWait];exact hz) verified2at10
    norm_num [Band.test,goal2at10,measureWait] at he ⊢
    exact he

theorem separated.wait_gap (h : separated S) (hx : x ∈ S) (hy : y ∈ S)
    (hl : mean S x < mean S y) : WaitSeparation (wait S x) (wait S y) (delta S x y) := by
  have hn : x ≠ y := fun e => hl.ne (congrArg _ e)
  rcases compare_pair hx hy hn (h.ordered hx hy hl) with he|he
  · exact .comparable (wait_one hx) (wait_to hx hy he) (wait_from hx hy he)
  · exact he.strong

end Balance
end
end
