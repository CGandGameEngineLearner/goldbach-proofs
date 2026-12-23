import Conjectures.CenterManuscripts.PyramidSecondOrder.Analysis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Conjectures.CenterManuscripts.PyramidSecondOrder.Joining

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Original formalization. Community results from goldbach-proofs are used
under Apache-2.0. -/

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Convert the mean degree bound to the scale in the statement. -/
namespace PyramidCount
open Real
noncomputable section

def core (L : ℝ) := L - log L - 1 + (3/2 - 2*log 2)/L

lemma core_upper {L H : ℝ} (hl : 10 ≤ L) (hh : L ≤ H) : core L ≤ H := by
  have hp : 0 < L := by linarith
  have h : (3/2 - 2*log 2)/L ≤ 1 := by
    rw [div_le_iff₀ hp]
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  unfold core
  linarith [log_nonneg (by linarith : 1 ≤ L)]

lemma log_quad {x : ℝ} (hx : 0 ≤ x) : x-x^2 ≤ log (1+x) := by
  have h := log_step _ _ (show 0 < 1+x by linarith) one_pos
  rw [log_one] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by linarith)
  linarith [pow_nonneg hx 3]

lemma log_mean_est {H M D : ℝ} (hh : 200000 ≤ H) (hm : 0 < M)
    (hd : 2*M*(H^2+(3/2-log 2)*H)-200*M ≤ H^3*D) :
    log (2*M) - log H + (3/2-log 2)/H - 104/H^2 ≤ log D := by
  have hp : 0 < H := by linarith
  let x := ((3/2-log 2)*H-100)/H^2
  have hx : 0 ≤ x := div_nonneg (by nlinarith [log_two_lt_d9]) (by positivity)
  have hx' : x ≤ 2/H := by
    unfold x
    field_simp
    nlinarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hd' : 2*M/H*(1+x) ≤ D := by
    unfold x
    field_simp
    linarith
  have hl := log_le_log (by positivity) hd'
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) hp.ne'] at hl
  have hx'' := pow_le_pow_left₀ hx hx' 2
  conv_rhs at hx'' => rw [div_pow]
  have he : (3/2-log 2)/H - 104/H^2 = x - 2^2/H^2 := by
    unfold x
    field_simp
    ring
  linarith [log_quad hx]

lemma switch_scale {L H : ℝ} (hl : 10 ≤ L) (hh : L ≤ H) (hu : H ≤ L+log 2) :
    -log L + (3/2-2*log 2)/L ≤ -log H + (3/2-log 2)/H + 2/L^2 := by
  have hp : 0 < L := by linarith
  have hq := hp.trans_le hh
  have h1 : log H - log L ≤ log 2/L := by
    rw [le_div_iff₀ hp,mul_comm]
    linarith [log_step _ _ hp hq]
  have h2 : (3/2-log 2)/L - (3/2-log 2)/H ≤ 2/L^2 := by
    have hx : (3/2-log 2)*(H-L) ≤ 2 := by
      nlinarith [log_two_lt_d9,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    field_simp
    linarith [mul_le_mul_of_nonneg_right hx hp.le]
  rw [show (3/2-2*log 2)/L = (3/2-log 2)/L-log 2/L by ring]
  linarith

lemma core_est {L H M D : ℝ} (hl : 10 ≤ L) (hh : L ≤ H) (hu : H ≤ L+log 2)
    (hm : 0 < M) (hn : L ≤ log (2*M) + 1/L^2) (hh' : 200000 ≤ H)
    (hd : 2*M*(H^2+(3/2-log 2)*H)-200*M ≤ H^3*D) :
    core L - 107/L^2 ≤ log D - 1 := by
  have hp : 0 < L := by linarith
  have hr : 104/H^2 ≤ 104/L^2 := by gcongr
  unfold core
  have h := log_mean_est hh' hm hd
  have hs := switch_scale hl hh hu
  simp only [div_eq_mul_inv] at hr hn h hs ⊢
  linarith

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The same lower estimate applies independently to each matching. -/
namespace PyramidCount
open Finset Real Filter
noncomputable section

variable {m N n r : ℕ} {L H : ℝ}

structure Scales (m : ℕ) (L : ℝ) : Prop where
  pos : 0 < m
  large : 200000 ≤ height m
  room : height m^4 ≤ m
  low : 10 ≤ L
  mid : L ≤ height m
  high : height m ≤ L+log 2
  next : L ≤ log (2*m) + 1/L^2

lemma scale_pair (hm : 0 < m) (hh : 200000 ≤ height m) (ht : height m^4 ≤ m)
    (hn : 2*m ≤ N) (hn' : N ≤ 2*m+1) : Scales m (log N) := by
  have hp : 0 < (m:ℝ) := by positivity
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < log N := log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : 2*(m:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (N:ℝ) ≤ 2*m+1 := by exact_mod_cast hn'
  have h3 : log N ≤ height m := by
    rw [height_eq]
    exact log_le_log hn0 (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have h4 : height m ≤ log N+log 2 := by
    rw [height_eq,← log_mul hn0.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  refine ⟨hm,hh,ht,by linarith [log_two_lt_d9],h3,h4,?_⟩
  have hr : (log N)^2 ≤ 2*m := by
    linarith [pow_le_pow_left₀ hl.le h3 2,pow_le_pow_right₀
      (show 1 ≤ height m by linarith) (by decide : 2 ≤ 4)]
  have h5 : log N - log (2*m) ≤ 1/(2*m) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    linarith [log_step _ _ (show 0 < 2*(m:ℝ) by positivity) hn0]
  exact sub_le_iff_le_add'.mp (h5.trans (one_div_le_one_div_of_le (by positivity) hr))

lemma Scales.loss (h : Scales m L) {a : ℝ} (ha : 0 ≤ a) (hc : height m^3*a ≤ m) :
    a*height m ≤ m/L^2 := by
  have hl : 0 < L := by linarith [h.low]
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h.mid 2)
    (mul_nonneg ha (hl.trans_le h.mid).le)]

lemma Scales.unit (h : Scales m L) : height m ≤ m/L^2 := by
  have hp : 1 ≤ height m := by linarith [h.large]
  simpa using h.loss (show (0:ℝ) ≤ 1 by norm_num) (by
    rw [mul_one]; exact (pow_le_pow_right₀ hp (by decide : 3 ≤ 4)).trans h.room)

lemma Scales.half (h : Scales m L) (hc : height m^3 * ((m:ℝ)-n) ≤ m) : m ≤ 2*n := by
  by_contra! hn
  have hp : 2 ≤ height m^3 := by
    linarith [h.large,pow_le_pow_right₀ (show 1 ≤ height m by linarith [h.large])
      (by decide : 1 ≤ 3)]
  have hu : 2*(n:ℝ) < m := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (m:ℝ)-n by linarith)]

def quota (m : ℕ) (L : ℝ) := m*core L-10000001000*(m/L^2)

def Plenty (m : ℕ) (L : ℝ) := ∀ n ≤ m, height m^3*((m:ℝ)-n) ≤ m →
  ∀ u v : Fin n ↪ Fin m, exp (quota m L) ≤ (covers u v).card

set_option maxHeartbeats 600000 in
lemma plenty : ∀ᶠ m : ℕ in atTop, ∀ L, Scales m L → Plenty m L := by
  filter_upwards [mean_lower,cover_count] with m hd hc
  intro L h n hn hs u v
  have hn' := h.half hs
  have hpos : 0 < (m:ℝ) := by exact_mod_cast h.pos
  have hl : 0 < L := by linarith [h.low]
  have hp := hl.trans_le h.mid
  have hm : (n:ℝ) ≤ m := by exact_mod_cast hn
  have hh : height m ^ 4 ≤ 2*m := by linarith [h.room]
  have hq := core_est h.low h.mid h.high hpos h.next h.large (hd n hn hn' hs u v)
  have ha := h.loss (sub_nonneg.mpr hm) hs
  have hb := mul_le_mul_of_nonneg_left (core_upper h.low h.mid) (sub_nonneg.mpr hm)
  have h1 : (n:ℝ)*(107/L^2) ≤ 107*(m/L^2) := by
    rw [← mul_div_assoc,mul_comm (n:ℝ),mul_div_assoc]
    gcongr
  have h2 : (n:ℝ)*(100000/height m)^2 ≤ 10000000000*(m/L^2) := by
    rw [div_pow,← mul_div_assoc,mul_comm (n:ℝ),mul_div_assoc]
    norm_num
    have := h.mid
    gcongr
  have h3 : height m^2 ≤ m/L^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h.mid 2)
      (sq_nonneg (height m)),h.room]
  have hr := (rank_cost h.pos hn hn' h.large hh).2
  have hlog : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  refine le_trans ?_ (hc n hn hn' hs u v)
  conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<4)]
  rw [← exp_add,exp_le_exp]
  unfold quota
  linarith only [ha,hb,h1,h2,h3,hr,hlog,h.unit,h.large,mul_le_mul_of_nonneg_left hq
    (Nat.cast_nonneg (α := ℝ) n)]

lemma recorded_lower (hs : Scales m L) (h : Plenty m L) (hd : Ready m r)
    {B : Fin m} (hb : Terminal N B) {ρ : Equiv.Perm (Fin m)} (ha : Marked ρ B) :
    exp (quota m L - 2*(m/L^2)) ≤ (recorded N ρ B).card := by
  obtain ⟨S,q,cs⟩ := hd.2.2 ρ
  let n := Sᶜ.card
  have he : n + S.card = m := by simp [n]
  have hn : n ≤ m := by omega
  have hc : height m^3*((m:ℝ)-n) ≤ m := by
    have hh : (n:ℝ)+S.card = m := by exact_mod_cast he
    rwa [show (m:ℝ)-n = S.card by linarith]
  have hn0 : 0 < n := by have := hs.half hc; have := hs.pos; omega
  obtain ⟨u,hu⟩ := enumerate Sᶜ
  have hq := code_count hb ha hn0 q hu (by have := hd.2.1; omega)
  have hq' : ((covers (u.trans ρ.toEmbedding) u).card:ℝ) ≤
      (recorded N ρ B).card * ((n:ℝ)*n)^r := by exact_mod_cast hq
  have hp : 0 < (n:ℝ) := by positivity
  have hl : log n ≤ height m := by
    rw [height_eq]
    exact log_le_log hp (by linarith [show (n:ℝ) ≤ m by exact_mod_cast hn])
  have hh : ((n:ℝ)*n)^r ≤ exp (2*(m/L^2)) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,log_mul hp.ne' hp.ne']
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) r),
      hs.loss (Nat.cast_nonneg r) hd.1]
  rw [exp_sub,div_le_iff₀ (exp_pos _)]
  exact (h n hn hc _ _).trans (hq'.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Both permanent inequalities and the estimates for prime sums are used via
the goldbach-proofs community contributions under Apache-2.0. -/
namespace PyramidCount
open Finset Real Filter

lemma lower_product {m N r : ℕ} {L : ℝ} (hs : Scales m L) (h : Plenty m L)
    (hd : Ready m r) {B : Fin m} (hb : Terminal N B) :
    exp (quota m L + (quota m L - 2*(m/L^2))) ≤ count N := by
  cases m with
  | zero => exact Fin.elim0 B
  | succ n =>
    have h1 : height (n+1)^3 ≤ (↑(n+1 : ℕ):ℝ) := by
      exact (pow_le_pow_right₀ (show 1 ≤ height (n+1) by linarith [hs.large])
        (by decide : 3 ≤ 4)).trans hs.room
    have hc : height (n+1)^3 * ((↑(n+1 : ℕ):ℝ)-n) ≤ (↑(n+1 : ℕ):ℝ) := by
      rwa [show (↑(n+1 : ℕ):ℝ)-n = 1 by push_cast; ring,mul_one]
    have hl : exp (quota (n+1) L) ≤ (firsts B).card := h n (by omega) hc _ _
    rw [exp_add]
    exact (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans
      (first_total B N _ (fun _ ha => recorded_lower hs h hd hb ha))

lemma lower_result {m N r : ℕ} {L : ℝ} (hs : Scales m L) (h : Plenty m L)
    (hd : Ready m r) {B : Fin m} (hb : Terminal N B) (hn : 2*m ≤ N) (hn' : N ≤ 2*m+1) :
    0 < count N ∧ N * core L - log (count N) ≤ 20000003000*N/L^2 := by
  have hp := lower_product hs h hd hb
  have hpos := (exp_pos _).trans_le hp
  refine ⟨by exact_mod_cast hpos,?_⟩
  rw [← le_log_iff_exp_le hpos] at hp
  have h1 : 2*(m:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (N:ℝ) ≤ 2*m+1 := by exact_mod_cast hn'
  have h3 : ((N:ℝ)-2*m)*core L ≤ height m :=
    (mul_le_mul_of_nonneg_left (core_upper hs.low hs.mid) (by linarith)).trans
      (mul_le_of_le_one_left (by linarith [hs.large]) (by linarith))
  have h4 : (m:ℝ)/L^2 ≤ N/L^2 :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (sq_nonneg _)
  rw [mul_div_assoc]
  unfold quota at hp
  linarith only [hp,h3,h4,hs.unit,hs.large]

theorem result : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, 0 < count n ∧
    |log (count n) - n * (log n - log (log n) - 1 + (3/2 - 2*log 2) / log n)| ≤
      C*n/(log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (2*i)] with j hj
    omega
  refine ⟨20000003000,by norm_num,?_⟩
  filter_upwards [ht.eventually ready,ht.eventually terminals,ht.eventually plenty,
    ht.eventually height_large,ht.eventually (height_small 4 1),upper,eventually_ge_atTop 4]
    with N hd hb hh hl hs hu hn
  let m := N/2
  have hn1 : 2*m ≤ N := by unfold m; omega
  have hn2 : N ≤ 2*m+1 := by unfold m; omega
  obtain ⟨r,hr⟩ := hd
  obtain ⟨B,hB⟩ := hb N hn1 hn2
  rw [one_mul] at hs
  have h := scale_pair (by unfold m; omega : 0 < m) hl.1 hs hn1 hn2
  obtain ⟨hc,hc'⟩ := lower_result h (hh _ h) hr hB hn1 hn2
  refine ⟨hc,abs_le.mpr ⟨?_,(hu hc).trans ?_⟩⟩
  · unfold core at hc'
    linarith only [hc']
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)) (sq_nonneg _)

end PyramidCount

theorem Conjectures.CenterManuscripts.PyramidSecondOrder : (by
  classical
  exact let A := fun n : ℕ => Nat.card {σ : Equiv.Perm (Fin n) | (∀ i, i.val = 0 → (σ i).val = 0) ∧ (∀ i, i.val+1 = n → (σ i).val+1 = n) ∧ ∀ i j, i.val+1 = j.val → Nat.Prime ((σ i).val + (σ j).val + 2)}; ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, 0 < A n ∧ |Real.log (A n) - n * (Real.log n - Real.log (Real.log n) - 1 + (3/2 - 2*Real.log 2) / Real.log n)| ≤ C*n/(Real.log n)^2) := by
  exact PyramidCount.result
