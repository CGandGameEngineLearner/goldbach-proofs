import Conjectures.Bsd.ClosureUpperAirBudgetV1

noncomputable section
open Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace AirLaunch
lemma sum_tags (n : ℕ) : (∑ i : Fin n, ((i.val : ℝ) + 1)) = (n : ℝ) * (n+1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma np (d : Recipe) : (0 : ℝ) < d.N := lt_of_lt_of_le zero_lt_one d.casts

lemma tpos (d : Recipe) (j : Run d) : 0 < tag d j := by
  unfold tag
  positivity

lemma weq (d : Recipe) : (∑ j : Run d, load d j ^ 2 / tag d j) = wind d := by
  have h := np d
  calc
    _ = ∑ j : Run d, tag d j / (d.N : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have t := tpos d j
      unfold load
      field_simp
    _ = _ := by
      rw [← Finset.sum_div]
      unfold wind tag Run
      rw [sum_tags]
      field_simp

lemma wlim (d : Recipe) :
    1 / 2 ≤ wind d ∧ wind d ≤ 1 ∧ (2 - 2 / (d.N : ℝ)) * wind d ≤ 1 := by
  have h := np d
  unfold wind
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith [d.casts]
  · field_simp
    nlinarith

lemma lsum (d : Recipe) : (∑ j : Run d, load d j / tag d j) = 1 := by
  have h := np d
  calc
    _ = ∑ _ : Run d, (1 : ℝ) / d.N := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have t := tpos d j
      unfold load
      field_simp
    _ = _ := by simp [Run, ne_of_gt h]

lemma peakle (d : Recipe) : (∑ j : Run d, peak d j ^ 2 / tag d j) ≤
    wind d * (1 + 30 / (d.N : ℝ)) := by
  have h := np d
  calc
    _ ≤ ∑ j : Run d, (load d j ^ 2 / tag d j + 15 / (d.N : ℝ)^2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have t := tpos d j
      have u : 1 ≤ tag d j := by unfold tag; simp
      unfold load peak
      field_simp
      nlinarith
    _ = wind d + 15 / d.N := by
      rw [Finset.sum_add_distrib, weq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      rw [mul_add, mul_one, ← mul_div_assoc]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith [(wlim d).1]) h.le)

lemma logpos (q : Strip) : 0 ≤ log (2 / q.ℓ) :=
  Real.log_nonneg ((one_le_div q.pos).2 (by linarith [q.short]))

lemma logtax (q : Strip) (d : Recipe) : log (2 / q.ℓ) ≤ q.taxLog d := by
  refine Real.log_le_log (div_pos (by norm_num) q.pos) ?_
  have h := d.jitter
  have w := q.pos
  field_simp
  linarith [d.small, d.casts]

lemma weightpos (q : Strip) (d : Recipe) :
    0 ≤ q.diag d ∧ 0 ≤ q.lin d ∧ 0 ≤ d.fee := by
  have hl := q.pos
  have hm := q.weight
  have hb : 0 < q.b := by linarith only [q.bank_one]
  have ht := (logpos q).trans (logtax q d)
  have hn := np d
  refine ⟨?_, ?_, ?_⟩
  · unfold Strip.diag
    positivity
  · unfold Strip.lin Strip.tail
    positivity
  · unfold Recipe.fee
    split <;> positivity

lemma buypos (q : Strip) : 0 ≤ buy q :=
  (mul_pos (mul_pos q.weight q.s_pos) q.pos).le

lemma storage (q : Strip) (d : Recipe) :
    buy q * loss q d = 8 * d.N * q.diag d + q.lin d := by
  have hs := q.s_pos
  have hr := Real.sqrt_pos.2 hs
  have hn := np d
  unfold buy loss store premium Strip.amp Strip.diag Strip.lin
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring

lemma bformula (q : Strip) :
    blemish q = 64 * (q.b * q.m)^2 * (1 - exp (-q.ℓ)) * log (2/q.ℓ) := by
  unfold blemish hor invWidth Strip.amp
  rw [show exp (q.x + q.ℓ) = q.s * exp q.ℓ from Real.exp_add _ _,
    Real.exp_neg]
  have hs := q.s_pos
  have he := Real.exp_pos q.ℓ
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hs.le]
  <;> ring

lemma blot (q : Strip) (d : Recipe) :
    0 ≤ blemish q ∧ blemish q ≤ 64 * q.diag d := by
  rw [bformula]
  have h1 : 0 ≤ 1 - exp (-q.ℓ) := sub_nonneg.2
    (Real.exp_le_one_iff.2 (neg_nonpos.2 q.pos.le))
  have h2 : 1 - exp (-q.ℓ) ≤ q.ℓ := by linarith [Real.add_one_le_exp (-q.ℓ)]
  have h3 := logpos q
  constructor
  · positivity
  · calc
      _ ≤ 64 * (q.b * q.m)^2 * q.ℓ * q.taxLog d :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) (logtax q d)
          h3 (by have := q.pos; positivity)
      _ = _ := by unfold Strip.diag; ring

lemma costed (q : Strip) (d : Recipe) :
    blemish q ≤ 64 * q.cost d ∧ buy q * loss q d + d.fee ≤ 8 * q.cost d := by
  obtain ⟨hd,hl,hf⟩ := weightpos q d
  have nd : q.diag d ≤ d.N * q.diag d := le_mul_of_one_le_left hd d.casts
  unfold Strip.cost
  rw [storage]
  constructor <;> linarith only [hd, hl, hf, nd, (blot q d).2]

variable {I E : Type} [Fintype I] [Fintype E] {L : Layout I E}
  {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
  {G : Gear r} {R : Tracks S θ} {χ : Color} {K : ℝ}
  {scores : I × Bool → Reg L.d → ℝ}

lemma cash (q : Strip) (d : Recipe) :
    0 ≤ buy q * loss q d ∧ 0 ≤ q.cost d := by
  obtain ⟨hd, hl, hf⟩ := weightpos q d
  rw [storage]
  unfold Strip.cost
  constructor <;> positivity

lemma spends (q : Strip) (d : Recipe) :
    16 * d.fee + blemish q + 2 * (buy q * loss q d) ≤ 192 * q.cost d := by
  obtain ⟨b, c⟩ := costed q d
  linarith only [b, c, (cash q d).1]

lemma banked (hk : G.charge ≤ K) (h : LedgerCert L G R χ K scores) (kn : 0 ≤ K)
    (i : I × Bool) :
    -(∑ j : Run L.d, buy (L.slot i) * scores i (some j)) ≤
      K * (192 * (L.slot i).cost L.d) - recipeEdge L.d G * (L.slot i).mass := by
  have b := h.bank i
  dsimp only [rush] at b
  have u := h.net i
  unfold Reg at u
  rw [Fintype.sum_option] at u
  have t := mul_le_mul_of_nonneg_left u (buypos (L.slot i))
  have f := mul_le_mul_of_nonneg_right hk (weightpos (L.slot i) L.d).2.2
  have p := mul_le_mul_of_nonneg_left (spends (L.slot i) L.d) kn
  rw [← Finset.mul_sum]
  linarith only [b,t,f,p]

lemma bankTotal (hk : G.charge ≤ K) (h : LedgerCert L G R χ K scores) (kn : 0 ≤ K) :
    -(∑ j : Run L.d, ∑ i, buy (L.slot i) * scores i (some j)) ≤
      K * (192 * L.cost) - recipeEdge L.d G * L.mass := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => banked hk h kn i)
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at b
  rw [Finset.sum_comm]
  exact b

lemma pulseTotal (h : LedgerCert L G R χ K scores) (hc : 0 ≤ G.charge) :
    (∑ j : Run L.d, ∑ i, buy (L.slot i) * scores i (some j)) ≤
      G.charge * (wind L.d * (1 + 30 / L.d.N)) +
        (1/4 : ℝ) * (K * layoutBlemish L) +
        wind L.d * (L.cover + K * layoutError L θ - L.reward R χ) := by
  let v := L.cover + K * layoutError L θ - L.reward R χ
  have u (j : Run L.d) :
      (∑ i, buy (L.slot i) * scores i (some j)) ≤
        G.charge * (peak L.d j ^ 2 / tag L.d j) +
        (load L.d j / tag L.d j) * ((1/4 : ℝ) * (K * layoutBlemish L)) +
        (load L.d j ^ 2 / tag L.d j) * v := by
    have b := h.pay j
    dsimp only [rush, pulse] at b
    have hp := tpos L.d j
    unfold v
    field_simp
    linarith only [b]
  have u' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => u j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, lsum, one_mul, weq] at u'
  exact u'.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (peakle L.d) hc) le_rfl) le_rfl)


lemma mass0 (L : Layout I E) : 0 ≤ L.mass := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold Strip.mass
  exact MeasureTheory.integral_nonneg (fun _ => mul_nonneg (L.slot i).weight.le (exp_pos _).le)

lemma moment0 (L : Layout I E) (a : ℝ) : 0 ≤ L.moment a := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold Strip.moment
  refine MeasureTheory.integral_nonneg (fun x => ?_)
  have hm := (L.slot i).weight
  have hb : 0 < (L.slot i).b := lt_of_lt_of_le zero_lt_one (L.slot i).bank_one
  unfold Strip.f Strip.bankAt
  positivity

lemma error0 (L : Layout I E) (θ : Nat.Primes → ℝ) : 0 ≤ layoutError L θ := by
  have hv : 0 ≤ L.cover := mul_nonneg (moment0 L _) (moment0 L _)
  refine mul_nonneg ?_ hv
  have hp := L.d.jitter
  unfold Return.error
  rcases L.ret.sign with e | e <;> rw [e] <;> norm_num <;> positivity

lemma debitLim (L : Layout I E) (G : Gear r) :
    wind L.d * L.debit G ≤ recipeEdge L.d G * L.mass := by
  unfold Layout.debit recipeEdge
  split
  · have t := mul_le_mul_of_nonneg_right (wlim L.d).2.2 (mul_nonneg G.hg.le (mass0 L))
    linarith only [t]
  · simp

lemma blemLim (L : Layout I E) : layoutBlemish L ≤ 64 * L.cost := by
  unfold layoutBlemish Layout.cost
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (costed (L.slot i) L.d).1

lemma finalCost (L : Layout I E) (θ : Nat.Primes → ℝ) :
    192 * L.cost + 1 / 4 * layoutBlemish L + wind L.d * layoutError L θ ≤
      wind L.d * 1024 * (L.cost + layoutError L θ) := by
  have h0 : 0 ≤ L.cost := Finset.sum_nonneg (fun i _ => (cash (L.slot i) L.d).2)
  have he := error0 L θ
  have hw := (wlim L.d).1
  linarith only [blemLim L, h0, he,
    mul_le_mul_of_nonneg_right hw h0, mul_le_mul_of_nonneg_right hw he]

lemma ledgerBound (hr : 0 < r) (hk : G.charge ≤ K) (h : LedgerCert L G R χ K scores) :
    L.Bound G R χ (1024 * K) := by
  have hc := G.charge_nonneg hr
  have hK := hc.trans hk
  have fw : 0 < wind L.d := by linarith only [(wlim L.d).1]
  change L.reward R χ - L.cover ≤ G.charge * (1 + 30/L.d.N) - L.debit G +
    1024 * K * (L.cost + layoutError L θ)
  apply le_of_mul_le_mul_left _ fw
  linarith only [bankTotal hk h hK, pulseTotal h hc, debitLim L G,
    mul_le_mul_of_nonneg_left (finalCost L θ) hK]


lemma raised (h : LedgerCert L G R χ K scores) {K' : ℝ} (hk : K ≤ K') :
    LedgerCert L G R χ K' scores := by
  constructor
  · intro i
    apply (h.net i).trans
    apply mul_le_mul_of_nonneg_right hk
    have hp : 0 < buy (L.slot i) := mul_pos (mul_pos (L.slot i).weight
      (L.slot i).s_pos) (L.slot i).pos
    exact nonneg_of_mul_nonneg_right (cash (L.slot i) L.d).1 hp
  · intro i
    apply (h.bank i).trans
    exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk
      (by linarith only [(blot (L.slot i) L.d).1, (cash (L.slot i) L.d).1]))) le_rfl
  · intro j
    have b0 : 0 ≤ layoutBlemish L := Finset.sum_nonneg
      (fun i _ => (blot (L.slot i) L.d).1)
    have u : 0 ≤ pulse L.d (some j) :=
      div_nonneg (div_nonneg (tpos L.d j).le (np L.d).le) (by norm_num)
    apply (h.pay j).trans
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk b0) u))
      (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (error0 L θ))) le_rfl) (sq_nonneg _))

def cap (G : Gear r) (fuel overhead K : ℝ) :=
  max K (max fuel (max G.charge (max (1000 * overhead) 3200)))

lemma launch (G : Gear r) (R : Tracks S θ) (χ : Color) (fuel overhead K : ℝ)
    (hr : 0 < r) (hf : 0 ≤ fuel) (ho : 0 ≤ overhead)
    (issue : ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
      L.Legal S → (L.d.rank = true → χ = clear) →
      ∃ scores, LedgerCert L G R χ K scores) :
    let t := cap G fuel overhead K
    1 ≤ t ∧ ClutchCert G R χ fuel overhead t ∧ Budget G R χ (1024 * t) := by
  let t := cap G fuel overhead K
  have bigger : K ≤ t := le_max_left _ _
  have b1 : fuel ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have b2 : G.charge ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have b3 : max (1000 * overhead) 3200 ≤ t := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have b4 : 3200 ≤ t := (le_max_right _ _).trans b3
  have h : ClutchCert G R χ fuel overhead t := by
    refine ⟨hf, ho, b1, b2, (le_max_left _ _).trans b3, b4, ?_⟩
    intro I E fi fe L hl hd
    obtain ⟨s, hs⟩ := issue L hl hd
    exact ⟨s, raised hs bigger⟩
  refine ⟨(by norm_num : (1:ℝ) ≤ 3200).trans b4, h, ?_⟩
  intro I E fi fe L hl hd
  obtain ⟨s, hs⟩ := h.ledger L hl hd
  exact ledgerBound hr b2 hs

lemma sink (e : Conjectures.Bsd.SeedEc.Env) (h : AirClutchFamily e) :
    Conjectures.Bsd.PatchUpperBalletAirV4.Air.AirBudgetV4 e := by
  intro G
  obtain ⟨R,f,u,k,hf,hu,book⟩ := h.provide G
  have hr : 0 < (e.r : ℝ) := by exact_mod_cast e.r_pos
  obtain ⟨ht, _, cl⟩ := launch G R clear f u k hr hf hu (fun L hl _ => (book L hl).1)
  obtain ⟨_, _, fl⟩ := launch G R e.flip f u k hr hf hu (fun L hl => (book L hl).2)
  exact ⟨R, 1024 * cap G f u k, by linarith only [ht], cl, fl⟩

end AirLaunch
end

open AirLaunch

theorem Conjectures.Bsd.UpperAbCabAirbudgetSink : (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.AbCabAirBudgetSink) := by
  refine ⟨?_, sink, fun providers e => sink e (providers e)⟩
  intro r S θ G R χ f u k hr hf hu book
  exact ⟨cap G f u k, launch G R χ f u k hr hf hu book⟩
