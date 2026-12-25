import Conjectures.Bsd.ClosureUpperWaveCV1

/- Mathematical reference: openai/math (Apache-2.0), revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, OAI/NumberTheory/RankCircuits/
   Sharp/LP.lean (design notes) and Sharp/LP/{Seed,Iterate,Solution}.
   The proof below uses the public exchange idea with a direct two-price
   inequality, independent grid and terminal scales, and a cofinal argument. -/
open Real Filter Finset
open Conjectures.Bsd.UpperWaveCV1.SharpLP
namespace PriceStep
noncomputable section

section
def ok (A : Set Pair) : Prop := A.Nonempty ∧ ∀ a ∈ A, 0 ≤ a.x ∧ -1 ≤ a.d

def fee (s : ℝ) (a : Pair) : ℝ := a.x + s * (a.d+1)
def price (A : Set Pair) (s : ℝ) := sInf (fee s '' A)

variable {A : Set Pair} {s t r b X K : ℝ} {H L : ℝ → Set Pair}

lemma floorP (h : ok A) (s : ℝ) (e : ∀ a ∈ A, b ≤ fee s a) : b ≤ price A s := by
  apply le_csInf (h.1.image _)
  rintro _ ⟨a,ha,rfl⟩
  exact e a ha

lemma ceilP (h : ok A) (hs : 0 ≤ s) {a : Pair} (ha : a ∈ A) :
    price A s ≤ fee s a := by
  refine csInf_le ⟨0,?_⟩ (Set.mem_image_of_mem _ ha)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨x,d⟩ := h.2 p hp
  unfold fee
  nlinarith only [x,mul_nonneg hs (show 0 ≤ p.d+1 by linarith)]

lemma posP (h : ok A) (hs : 0 ≤ s) : 0 ≤ price A s := by
  apply floorP h
  intro a ha
  unfold fee
  obtain ⟨x,d⟩ := h.2 a ha
  linarith only [x,mul_nonneg hs (show 0 ≤ a.d+1 by linarith)]

lemma monoP (h : ok A) (hs : 0 ≤ s) (ht : s ≤ t) : price A s ≤ price A t := by
  apply floorP h
  intro a ha
  have e := ceilP h hs ha
  unfold fee at *
  linarith only [e,mul_le_mul_of_nonneg_right ht (show 0 ≤ a.d+1 by linarith [(h.2 a ha).2])]

lemma okH (a : AtWidth H L X K) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) : ok (H u) := by
  obtain ⟨_,h⟩ := a.high
  obtain ⟨p,hp,_⟩ := (h u hu).2
  exact ⟨⟨p,hp⟩,(h u hu).1⟩

lemma okL (a : AtWidth H L X K) {v} (hv : v ∈ Set.Icc (0:ℝ) 2) : ok (L v) := by
  obtain ⟨p,hp,_⟩ := (a.low v hv).2
  exact ⟨⟨p,hp⟩,(a.low v hv).1⟩

lemma scaledFloor (h : ok A) (hr : 0 < r) (s : ℝ) (e : ∀ a ∈ A, b ≤ r * fee s a) :
    b ≤ r * price A s := by
  rw [mul_comm,←div_le_iff₀ hr]
  exact floorP h _ fun a ha => (div_le_iff₀ hr).mpr (by rw [mul_comm];exact e a ha)

def toll (r K s : ℝ) := r * (3*s*(K * log (8 / ((1-r)*s))) + (1-r)*s)

set_option maxHeartbeats 860000 in
lemma transfer (a : AtWidth H L X K) (hr : 0 < r) (h1 : r < 1)
    (hs : 0 < s) {u v} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 2)
    (gap : v - u = (1-r)*s) (hk : 1 ≤ K) :
    r * (price (H u) (2*s) - price (H u) s) ≤
      (price (L v) (r*(2*s)) - price (L v) (r*s)) + toll r K s := by
  have pos : 0 < v-u := gap.symm ▸ mul_pos (sub_pos.mpr h1) hs
  let k := K * log (8 / ((1-r)*s))
  have kn : 0 ≤ k := by
    unfold k
    rw [←gap]
    apply mul_nonneg (by linarith)
    exact log_nonneg ((le_div_iff₀ pos).mpr (by linarith [hu.1,hv.2]))
  have h := okH a hu
  have l := okL a hv
  have e : r*price (H u) (2*s) + price (L v) (r*s) - toll r K s -
      price (L v) (r*(2*s)) ≤ r*price (H u) s := by
    apply scaledFloor h hr
    intro x hx
    rw [sub_le_iff_le_add,←sub_le_iff_le_add']
    apply floorP l
    intro y hy
    obtain ⟨z,hz,w,hw,t,ex⟩ := a.exchange u hu v ⟨by linarith,hv.2⟩ x hx y hy
    rw [gap] at ex
    have Hout := ceilP h (show 0 ≤ 2*s by positivity) hz
    have Lout := ceilP l (show 0 ≤ r*s by positivity) hw
    have Lin := ceilP l (show 0 ≤ r*s by positivity) hy
    have key : fee (2*s) z + fee (r*s) w ≤ fee s x + fee ((1+r)*s) y +
        (3*s*k+(1-r)*s) := by
      unfold fee k
      linarith only [ex.cost,mul_le_mul_of_nonneg_left ex.copy hs.le,
        mul_le_mul_of_nonneg_left ex.shiftH hs.le,
        mul_le_mul_of_nonneg_left ex.shiftL (mul_pos hr hs).le,
        mul_nonneg (mul_pos (sub_pos.mpr h1) hs).le kn]
    have pair := mul_le_mul_of_nonneg_left
      ((add_le_add Hout Lout).trans key) hr.le
    have last := mul_le_mul_of_nonneg_left Lin (sub_pos.mpr h1).le
    unfold toll
    unfold fee k at pair
    unfold fee at last ⊢
    linarith only [pair,last]
  linarith only [e]
end

section
variable {s r X K : ℝ} {H L : ℝ → Set Pair}
def pot (r K s : ℝ) := toll r K s + 6*r*K*s

lemma bill (hr : 0 < r) (h1 : r < 1) (hs : 0 < s) (hk : 1 ≤ K) :
    toll r K s ≤ pot r K (2*s) - pot r K s := by
  have pos := sub_pos.mpr h1
  unfold pot toll
  rw [show 8 / ((1-r)*(2*s)) = 8 / ((1-r)*s) / 2 by field_simp,
    log_div (show (8 / ((1-r)*s) : ℝ) ≠ 0 by positivity) (show (2:ℝ) ≠ 0 by norm_num)]
  have b : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ r*K*s from mul_nonneg (mul_nonneg hr.le (by linarith)) hs.le)]

lemma shiftSum {Q N j : ℕ} (hj : j+Q ≤ N) (f : ℕ → ℝ)
    (hf : ∀ i < N, 0 ≤ f i) :
    ∑ i ∈ range Q, f (j+i) ≤ ∑ i ∈ range N, f i := by
  have h : ∑ i ∈ range (j+Q), f i ≤ ∑ i ∈ range N, f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i hi _ => hf i (mem_range.mp hi))
  have t : 0 ≤ ∑ i ∈ range j, f i :=
    sum_nonneg fun i hi => hf i (by have := mem_range.mp hi; omega)
  rw [sum_range_add] at h
  linarith

def gridBill (Q N : ℕ) (z : ℕ → ℝ) (H L : ℝ → Set Pair) (r K t : ℝ) :=
  r * (∑ i ∈ range Q, price (H (z i)) t) -
  (∑ i ∈ range N, price (L (z i)) (r*t)) - (Q:ℝ)*pot r K t

lemma gridStep (a : AtWidth H L X K) (hr : 0 < r) (h1 : r < 1) (hk : 1 ≤ K)
    (hs : 0 < s) {Q N j : ℕ} (hj : j+Q ≤ N)
    {z : ℕ → ℝ} (hz : ∀ i < N, z i ∈ Set.Icc (0:ℝ) 1)
    (shift : ∀ i : ℕ, z (j+i) - z i = (1-r)*s) :
    gridBill Q N z H L r K (2*s) ≤ gridBill Q N z H L r K s := by
  let F := fun i => price (L (z i)) (r*(2*s)) - price (L (z i)) (r*s)
  have mem (i) (hi : i < N) : z i ∈ Set.Icc (0:ℝ) 2 :=
    ⟨(hz i hi).1, (hz i hi).2.trans (by norm_num)⟩
  have x := shiftSum hj F (fun i hi => sub_nonneg.mpr
    (monoP (okL a (mem i hi)) (by positivity) (by nlinarith)))
  have t : (∑ i ∈ range Q, r * (price (H (z i)) (2*s) - price (H (z i)) s)) ≤
      ∑ i ∈ range Q, (F (j+i) + toll r K s) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    exact transfer a hr h1 hs (hz i (by omega)) (mem (j+i) (by omega)) (shift i) hk
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at t
  unfold F at x
  rw [sum_sub_distrib (s:=range N)] at x
  unfold gridBill
  linarith only [t,x,mul_le_mul_of_nonneg_left (bill hr h1 hs hk) (Nat.cast_nonneg (α:=ℝ) Q)]
end

section
open scoped Topology

lemma smooth (r K : ℝ) (h : r < 1) : Continuous (pot r K) := by
  have eq : pot r K = fun s : ℝ =>
      r*(3*K*(s*log (8/(1-r)) - s * log s)+(1-r)*s)+6*r*K*s := by
    funext s
    unfold pot toll
    by_cases hs : s = 0
    · simp [hs]
    have pos := sub_pos.mpr h
    rw [show 8 / ((1-r)*s) = 8 / (1-r) / s by field_simp,
      log_div (show (8 / (1-r) : ℝ) ≠ 0 by positivity) hs]
    ring
  rw [eq]
  have sm := Real.continuous_mul_log
  fun_prop

variable {s r X K : ℝ} {H L : ℝ → Set Pair}

def gain (X K e r m s : ℝ) :=
  m * (r*(X+e) - pot r K s) - (m+1) * (X + r*s*(K+1))

lemma room {e : ℝ} (hx : 0 ≤ X) (he : 0 < e) (K : ℝ) :
    ∃ (m : ℕ) (r s : ℝ), 0 < r ∧ r < 1 ∧ (m+1:ℝ)*(1-r) = 1 ∧
      0 < s ∧ s ≤ 1 ∧ 0 < gain X K e r m s := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((3*X+e)/e)
  have top := (div_lt_iff₀ he).mp hm
  have mp : 1 < (m:ℝ) := by nlinarith
  let r : ℝ := m / ((m:ℝ)+1)
  have hp : 0 < r := by unfold r; positivity
  have h1 : r < 1 := by unfold r; rw [div_lt_iff₀ (by positivity)]; linarith
  have eq : (m+1:ℝ)*(1-r) = 1 := by unfold r; field_simp; ring
  have win : 0 < gain X K e r m 0 := by
    simp only [gain,pot,toll,mul_zero,zero_mul,sub_zero,add_zero]
    have hb := mul_lt_mul_of_pos_left top (show 0 < (m:ℝ) by linarith)
    have hc : X < (m:ℝ)*e + (m:ℝ)*X := by nlinarith
    unfold r
    field_simp
    linarith
  have lim : Continuous (gain X K e r m) := by
    have p := smooth r K h1
    unfold gain
    fun_prop
  have ev := (lim.continuousAt (x:=0)).tendsto.eventually_const_lt win
  have pos : ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨s,hs,hw⟩ := (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨m,r,s,hp,h1,eq,hs.1,hs.2,hw⟩

lemma initialSmall (s r K m D b : ℝ) (h1 : r < 1) (hb : 0 < b) :
    ∃ n : ℕ, let t := s / (2:ℝ)^n
             m * (r * (t*(D+1)) - pot r K t) < b := by
  have p := smooth r K h1
  have a : Continuous (fun t => m * (r * (t*(D+1)) - pot r K t)) := by fun_prop
  have z : Tendsto (fun n : ℕ => s / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have w := (a.tendsto 0).comp z
  have h : m * (r * (0*(D+1)) - pot r K 0) < b := by simpa [pot,toll] using hb
  exact (w.eventually_lt_const h).exists
end

section
variable {X K r s : ℝ} {H L : ℝ → Set Pair}

lemma spanGrid {m n : ℕ} {z : ℕ → ℝ} {t : ℝ}
    (a : AtWidth H L X K) (hk : 1 ≤ K)
    (hr : 0 < r) (h1 : r < 1) (ht : 0 < t)
    (hz : ∀ i < (m+1)*2^n, z i ∈ Set.Icc (0:ℝ) 1)
    (eq : ∀ i, z i = (1-r)*t*(i:ℝ)) :
    gridBill (m*2^n) ((m+1)*2^n) z H L r K ((2:ℝ)^n*t) ≤
      gridBill (m*2^n) ((m+1)*2^n) z H L r K t := by
  suffices g : ∀ i : ℕ, i ≤ n →
      gridBill (m*2^n) ((m+1)*2^n) z H L r K ((2:ℝ)^i*t) ≤
      gridBill (m*2^n) ((m+1)*2^n) z H L r K t from g n le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have sh : 2^i + m*2^n ≤ (m+1)*2^n := by
      rw [add_mul,one_mul,add_comm (2^i)]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) (by omega)) _
    rw [pow_succ',mul_assoc]
    apply le_trans _ (ih (by omega))
    apply gridStep a hr h1 hk (by positivity) sh hz
    intro j
    rw [eq,eq,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    ring

set_option maxHeartbeats 900000 in
lemma cheap (a : AtWidth H L X K) (hk : 1 ≤ K) (hr : 0 < r) (h1 : r < 1)
    {m : ℕ} (eq : ((m:ℝ)+1)*(1-r) = 1) (hs : 0 < s) (hs' : s ≤ 1)
    {e : ℝ} (hg : 0 < gain X K e r m s) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, price (H u) s < X+e := by
  obtain ⟨D,hd⟩ := a.high
  obtain ⟨n,hn⟩ := initialSmall s r K m D _ h1 hg
  let t := s / (2:ℝ)^n
  let Q := m*2^n
  let N := (m+1)*2^n
  let z (i : ℕ) := (1-r)*t*(i:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ss : (2:ℝ)^n*t = s := mul_div_cancel₀ _ (by positivity)
  have hq : Q ≤ N := Nat.mul_le_mul_right _ (Nat.le_succ m)
  have hz (i) (hi : i < N) : z i ∈ Set.Icc (0:ℝ) 1 := by
    have pr := sub_pos.mpr h1
    refine ⟨by unfold z; positivity, ?_⟩
    calc z i
      _ ≤ z N := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (by positivity)
      _ = s := by
        unfold z N
        push_cast
        calc
          _ = (((m:ℝ)+1)*(1-r))*((2:ℝ)^n*t) := by ring
          _ = s := by rw [eq,ss,one_mul]
      _ ≤ 1 := hs'
  have qz i (hi : i ∈ range Q) := hz i ((mem_range.mp hi).trans_le hq)
  have lz i (hi : i ∈ range N) : z i ∈ Set.Icc (0:ℝ) 2 :=
    ⟨(hz i (mem_range.mp hi)).1, (hz i (mem_range.mp hi)).2.trans (by norm_num)⟩
  have step := spanGrid a hk hr h1 ht (m:=m) (n:=n) hz (fun _ => rfl)
  rw [ss] at step
  by_contra! no
  have high1 : (Q:ℝ)*(X+e) ≤ ∑ i ∈ range Q, price (H (z i)) s := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range Q) (f:=fun _ => X+e)
      (g:=fun i => price (H (z i)) s) (fun i hi => no _ (qz i hi))
  have high0 : (∑ i ∈ range Q, price (H (z i)) t) ≤ (Q:ℝ)*(t*(D+1)) := by
    suffices w : ∀ i ∈ range Q, price (H (z i)) t ≤ t*(D+1) by
      simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum w
    intro i hi
    obtain ⟨p,hp,hx,hb⟩ := (hd _ (qz i hi)).2
    apply (ceilP (okH a (qz i hi)) ht.le hp).trans
    unfold fee
    linarith [mul_le_mul_of_nonneg_left hb ht.le]
  have low1 : (∑ i ∈ range N, price (L (z i)) (r*s)) ≤ (N:ℝ)*(X+r*s*(K+1)) := by
    suffices w : ∀ i ∈ range N, price (L (z i)) (r*s) ≤ X+r*s*(K+1) by
      simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum w
    intro i hi
    obtain ⟨p,hp,hx,hb⟩ := (a.low _ (lz i hi)).2
    apply (ceilP (okL a (lz i hi)) (mul_pos hr hs).le hp).trans
    unfold fee
    linarith [mul_le_mul_of_nonneg_left hb (mul_pos hr hs).le]
  have low0 : 0 ≤ ∑ i ∈ range N, price (L (z i)) (r*t) :=
    sum_nonneg fun i hi => posP (okL a (lz i hi)) (mul_pos hr ht).le
  have cmp : r*((Q:ℝ)*(X+e)) - (N:ℝ)*(X+r*s*(K+1)) - (Q:ℝ)*pot r K s ≤
      r*((Q:ℝ)*(t*(D+1))) - (Q:ℝ)*pot r K t := by
    change gridBill Q N z H L r K s ≤ gridBill Q N z H L r K t at step
    unfold gridBill at step
    linarith only [step,low0,low1,mul_le_mul_of_nonneg_left high1 hr.le,
      mul_le_mul_of_nonneg_left high0 hr.le]
  change (m:ℝ)*(r*(t*(D+1))-pot r K t) < gain X K e r m s at hn
  unfold Q N at cmp
  push_cast at cmp
  unfold gain at hn
  linarith only [cmp,mul_lt_mul_of_pos_left hn (show 0 < (2:ℝ)^n by positivity)]
end

section
variable {R : Region} {X K x d x' d' p C M y : ℝ}

lemma liftSeed (a : Seed R X K) (hx : 0 ≤ X) (hk : 1 ≤ K) (hp : 0 < p) :
    ∃ d : ℝ, Reach R (X+p) d := by
  obtain ⟨m,r,s,hr,h1,eq,hs,hs',hg⟩ := room hx hp K
  refine ⟨(X+p)/s,Filter.Eventually.frequently ?_⟩
  filter_upwards [a] with w ha
  obtain ⟨L,h⟩ := ha
  obtain ⟨u,hu,hp'⟩ := cheap h hk hr h1 eq hs hs' hg
  obtain ⟨_,⟨b,hb,rfl⟩,e⟩ := exists_lt_of_csInf_lt ((okH h hu).1.image _) hp'
  obtain ⟨bx,bd⟩ := (okH h hu).2 b hb
  unfold fee at e
  refine ⟨u,hu,b,hb,?_,(le_div_iff₀ hs).mpr ?_⟩
  · nlinarith
  · linarith

lemma weaken (a : Reach R x d) (hx : x ≤ x') (hd : d ≤ d') : Reach R x' d' := by
  apply Filter.Frequently.mono a
  rintro w ⟨u,hu,h,hh,b,c⟩
  exact ⟨u,hu,h,hh,b.trans hx,c.trans hd⟩

lemma lower (a : Seed R X K) (h : Reach R x d) : -1 ≤ d := by
  obtain ⟨w,⟨u,hu,b,hb,_,hd⟩,L,bld⟩ := (Filter.Frequently.and_eventually h a).exists
  exact ((okH bld hu).2 _ hb).2.trans hd

structure Big (C y : ℝ) : Prop where
  one : 1 ≤ C
  size : C ≤ y
  grow : 2048*y^5 ≤ exp y

lemma large (hc : 1 ≤ C) : ∃ A, 1 ≤ A ∧ ∀ y ≥ A, Big C y := by
  obtain ⟨A,h⟩ := eventually_atTop.mp
    ((tendsto_exp_div_pow_atTop 5).eventually (eventually_ge_atTop 2048))
  refine ⟨max A C,hc.trans (le_max_right ..),fun y hy => ?_⟩
  obtain ⟨ha,hc'⟩ := max_le_iff.mp hy
  have yp : 0 < y := by linarith
  exact ⟨hc,hc',(le_div_iff₀ (by positivity)).mp (h y ha)⟩

lemma halfE (y : ℝ) : 2*exp (-(y+1)) ≤ exp (-y) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (1:ℝ)) (exp_pos (-(y+1))).le
  rw [← exp_add,show 1+ -(y+1) = -y by ring] at h
  linarith

lemma charge (a : Big C y) (hd : d ≤ C*(6*(y+1))) :
    exp (-(6*y)) * (1 + (d + exp (-(6*y)))) ≤ exp (-(4*y)) := by
  have cy := a.size
  have cy1 := a.one
  have oy : 1 ≤ y := cy1.trans cy
  have yp : 0 < y := by linarith
  have bound : 1 + (d + exp (-(6*y))) ≤ exp (2*y) := by
    have he : exp (-(6*y)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have b : y^2 ≤ y^5 := pow_le_pow_right₀ oy (by norm_num)
    have f : 1 + (d + exp (-(6*y))) ≤ 2048*y^5 := by
      nlinarith [mul_le_mul_of_nonneg_right cy (show 0 ≤ 6*(y+1) by linarith),sq_nonneg (y-1)]
    exact f.trans (a.grow.trans (exp_le_exp.mpr (by linarith)))
  apply (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans
  rw [←exp_add]
  exact exp_le_exp.mpr (by linarith)

lemma descend (a : Big C y) (law : Soft R p C)
    (h : Reach R (x+2*exp (-(y+1))) (C*(6*(y+1)))) :
    Reach R (x+2*exp (-y)) (C*(6*y)) := by
  apply frequently_atTop.mpr
  intro W
  have yp := a.one.trans a.size
  obtain ⟨w,⟨u,hu,b,hb,bx,bd⟩,run⟩ :=
    (Filter.Frequently.and_eventually h (law (6*y) (by linarith [a.size]) W)).exists
  obtain ⟨v,hv,z,hz,_,_,_,_,t,_,te,_,c,f,_⟩ := run u hu b hb
  refine ⟨v,hv,u,hu,z,hz,?_,c⟩
  have fee := (mul_le_mul_of_nonneg_left (add_le_add_right te 1)
    (exp_pos (-(6*y))).le).trans (charge a bd)
  linarith only [f,bx,fee,halfE y,show exp (-(4*y)) ≤ exp (-y) by
    exact exp_le_exp.mpr (by linarith)]
end

section
variable {R : Region} {X K p C G M : ℝ}

lemma firstCap (big : ∀ y ≥ G, Big C y) (seed : Seed R X K)
    (hx : 0 ≤ X) (hk : 1 ≤ K) (hp : 0 < p) (fee : exp (-G) ≤ p)
    (law : Soft R p C) :
    Reach R (X+3*p) (C*(6*G)) := by
  obtain ⟨d,hd⟩ := liftSeed seed hx hk hp
  have c := (big G le_rfl).one
  have g := c.trans (big G le_rfl).size
  obtain ⟨n,hn⟩ := exists_nat_gt d
  let P (z : ℝ) := Reach R (X+p+2*exp (-z)) (C*(6*z))
  have lift : ∀ j : ℕ, P (G+j) → P G := by
    intro j
    induction j with
    | zero => simp
    | succ j step =>
      rw [Nat.cast_succ,←add_assoc]
      exact fun h => step (descend (big _ (le_add_of_nonneg_right (Nat.cast_nonneg _))) law h)
  have h : P (G+n) := by
    apply weaken hd
    · linarith [exp_pos (-(G+n))]
    · nlinarith [mul_le_mul_of_nonneg_right c (show 0 ≤ 6*(G+n) by positivity)]
  exact weaken (lift n h) (by linarith) le_rfl

set_option maxHeartbeats 900000 in
lemma reduceDeficit (big : ∀ y ≥ G, Big C y) (seed : Seed R X K)
    (hx : 0 ≤ X) (hk : 1 ≤ K) (hp : 0 < p) (fee : exp (-G) ≤ p)
    (law : Soft R p C) :
    Reach R (X+(4+12*C*G)*p) (2*exp (-(2*G))) := by
  have a := big G le_rfl
  have c := a.one
  have g := c.trans a.size
  let δ := exp (-(2*G))
  have dp : 0 < δ := exp_pos _
  have small : δ ≤ p := (exp_le_exp.mpr (by linarith : -(2*G) ≤ -G)).trans fee
  let cap := C*(6*G)
  let allow (d : ℝ) := X+3*p+δ*(cap-d)
  let S := {d : ℝ | d ≤ cap ∧ Reach R (allow d) d}
  have ne : S.Nonempty := by
    refine ⟨cap,le_rfl,?_⟩
    simpa [allow,cap] using firstCap big seed hx hk hp fee law
  have bd : BddBelow S := ⟨-1, fun _ h => lower seed h.2⟩
  obtain ⟨d,⟨dc,h⟩,hd⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + δ by linarith)
  have low := lower seed h
  by_contra no
  rw [Reach,frequently_atTop] at no
  push Not at no
  obtain ⟨B,ban⟩ := no
  have better : Reach R (allow (d-δ)) (d-δ) := by
    apply frequently_atTop.mpr
    intro W
    obtain ⟨w,⟨u,hu,b,hb,bx,bq⟩,run⟩ :=
      (Filter.Frequently.and_eventually h (law (6*G) (by linarith [a.size]) (max B W))).exists
    obtain ⟨v,hv,z,hz,v',hv',z',hz',t,_,te,up,_,pay,clip,cost⟩ := run u hu b hb
    have paid : z'.x ≤ X+(4+12*C*G)*p := by
      have m := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr dc)
      have u' := mul_le_mul_of_nonneg_left low hp.le
      unfold allow cap at bx
      unfold cap at m
      linarith only [cost,bx,m,u']
    have jump : 2*δ < t + exp (-(6*G)) := by
      by_contra! bad
      exact lt_irrefl _ ((clip.trans bad).trans_lt (ban v' ((le_max_left ..).trans hv') u hu z' hz' paid))
    have tiny : 2*exp (-(6*G)) ≤ δ :=
      (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (show -(6*G) ≤ -(2*G+1) by linarith)) (by norm_num : (0:ℝ) ≤ 2)).trans
        (halfE (2*G))
    refine ⟨v,(le_max_right ..).trans hv,u,hu,z,hz,?_,?_⟩
    · have c' : b.d ≤ C*(6*(G+1)) := by unfold cap at dc; linarith
      have bill' := (mul_le_mul_of_nonneg_left (add_le_add_right te 1)
        (exp_pos (-(6*G))).le).trans (charge a c')
      rw [show exp (-(4*G)) = δ*δ by unfold δ; rw [← exp_add]; ring_nf] at bill'
      unfold allow at bx ⊢
      linarith only [pay,bill',bx]
    · linarith
  have low' := csInf_le bd (show d-δ ∈ S from ⟨by linarith,better⟩)
  linarith
end

section
variable {R : Region} {x d C y M G : ℝ}

def limitCost (x M y : ℝ) := x - 2*exp (-y) + 256*y^6/M

set_option maxHeartbeats 1250000 in
lemma stepHard (h : Big C y) (hm : 1 ≤ M)
    (law : Hard R M C (fun _ => 0))
    (pr : Reach R (limitCost x M y) (2*exp (-(2*y)))) :
    Reach R (limitCost x M (y+1)) (2*exp (-(2*(y+1)))) := by
  have c := h.one
  have cy := h.size
  have oy := c.trans cy
  have yp : 0 < y := by linarith
  have cp : 0 < C := by linarith
  have mp : 0 < M := by linarith
  let g := 2*(y+1)
  have e : exp (-g) ≤ exp (-(2*y)) := exp_le_exp.mpr (by unfold g; linarith)
  have bound : C*g^4 ≤ 256*y^5 := by
    calc C*g^4
      _ ≤ y*(4*y)^4 := by
        have l : 0 ≤ g := by unfold g; positivity
        have u : g ≤ 4*y := by unfold g; linarith
        gcongr
      _ = 256*y^5 := by ring
  have pay : C*g^4 * (3*exp (-(2*y))) ≤ exp (-y) := by
    have f := mul_le_mul_of_nonneg_right
      (show C*g^4*3 ≤ exp y by linarith [h.grow,show 0 ≤ y^5 by positivity])
      (exp_pos (-(2*y))).le
    rw [←exp_add,show y+ -(2*y) = -y by ring,mul_assoc] at f
    exact f
  have powd : y^5 ≤ (y+1)^6-y^6 := by
    have f := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ yp.le (by linarith : y ≤ y+1) 5) (show 0 ≤ y+1 by linarith)
    linarith
  have poly := mul_le_mul_of_nonneg_right
    (show C*g^4 ≤ 256*((y+1)^6-y^6) by linarith) (inv_pos.mpr mp).le
  apply frequently_atTop.mpr
  intro W
  obtain ⟨w,hw,⟨u,hu,b,hb,bx,bd⟩,run⟩ := frequently_atTop.mp
    (Filter.Frequently.and_eventually pr (law g (by unfold g;linarith))) W
  obtain ⟨v,hv,z,hz,zd,zx⟩ := run u hu b hb
  refine ⟨v,hw.trans hv,u,hu,z,hz,?_,zd.trans (by change exp (-g) ≤ 2*exp (-g); linarith [exp_pos (-g)])⟩
  have m : max 0 b.d ≤ 2*exp (-(2*y)) := max_le (by positivity) bd
  have f := (mul_le_mul_of_nonneg_left (show max 0 b.d + exp (-g) ≤ 3*exp (-(2*y))
    by linarith) (show 0 ≤ C*g^4 by positivity)).trans pay
  unfold limitCost at bx ⊢
  rw [div_eq_mul_inv] at bx ⊢
  linarith only [zx,bx,f,poly,halfE y]

lemma climb (big : ∀ y ≥ G, Big C y) (hm : 1 ≤ M)
    (law : Hard R M C (fun _ => 0)) (h : Reach R x (2*exp (-(2*G))))
    {g : ℝ} (hg : 1 ≤ g) :
    Reach R (x + 2*exp (-G) + 16384*(g^6/M)) (exp (-g)) := by
  have gp := (big G le_rfl).one.trans (big G le_rfl).size
  have mp : 0 < M := by linarith
  have final (y : ℝ) (hy : g ≤ y) : 2*exp (-(2*y)) ≤ exp (-g) := by
    exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (show -(2*y) ≤ -(g+1) by linarith)) (by norm_num : (0:ℝ) ≤ 2)) (halfE g)
  by_cases low : g ≤ G
  · exact weaken h (by linarith [exp_pos (-G),show 0 ≤ g^6/M by positivity]) (final G low)
  let n := ⌈g-G⌉₊
  have target : g ≤ G+n := by linarith [show g-G ≤ (n:ℝ) from Nat.le_ceil _]
  have top : G+n ≤ 2*g := by
    have f : (n:ℝ) < g-G+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have a (j : ℕ) : Reach R (limitCost (x+2*exp (-G)) M (G+j)) (2*exp (-(2*(G+j)))) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      apply weaken h _ le_rfl
      unfold limitCost
      linarith [show 0 ≤ 256*G^6/M by positivity]
    | succ j ih =>
      rw [Nat.cast_succ,←add_assoc]
      exact stepHard (big _ (by simp)) hm law ih
  apply weaken (a n) _ (final _ target)
  have b : 256*(G+n)^6/M ≤ 256*(2*g)^6/M := by gcongr
  rw [show 256*(2*g)^6/M = 16384*(g^6/M) by ring] at b
  unfold limitCost
  linarith only [b,exp_pos (-(G+n))]
end

end
end PriceStep
open PriceStep

theorem Conjectures.Bsd.UpperWcSharpLpSharp : (Conjectures.Bsd.UpperWaveCV1.SharpLP.WaveCSharpLPSharp) := by
  intro C hc
  obtain ⟨A,ha,good⟩ := large hc
  have ap : 0 < A := by linarith
  have cp : 0 < C := by linarith
  let D := 16400 + 24*C*A
  refine ⟨D,by unfold D; linarith [show 0 ≤ 24*C*A by positivity],?_⟩
  intro M p hm hp p1 R X K hx hk seed hard soft g hg
  have lg : 1 ≤ 2*log (3/p) := by
    have le : 3 ≤ 3/p := (le_div_iff₀ hp).mpr (by linarith)
    linarith [log_le_log (by norm_num) le,
      one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)]
  let G := A*(2*log (3/p))
  have ag : A ≤ G := le_mul_of_one_le_right ap.le lg
  have big : ∀ y ≥ G, Big C y := fun y hy => good y (ag.trans hy)
  have fee : exp (-G) ≤ p := by
    rw [← le_log_iff_exp_le hp]
    have t : 2*log (3/p) ≤ G := le_mul_of_one_le_left (by linarith) ha
    rw [log_div (by norm_num) hp.ne'] at t
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  have h := climb big hm hard (reduceDeficit big seed hx hk hp fee soft) hg
  apply weaken h _ le_rfl
  have dp : 16384 ≤ D := by unfold D; linarith [show 0 ≤ 24*C*A by positivity]
  have mp : 0 < M := by linarith
  have b := mul_le_mul_of_nonneg_right dp (show 0 ≤ g^6/M by positivity)
  have c := mul_le_mul_of_nonneg_left lg hp.le
  unfold G D at *
  linarith only [c,b,fee,hp]
