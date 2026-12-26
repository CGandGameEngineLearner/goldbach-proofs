import Conjectures.Goldbach.Ogp06ModelDivisor.Divisor.Tau

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}

lemma tame_omit (hc : 1 ≤ C) : Tame (priced C excludeCoeff) := by
  have hc₀ := zero_le_one.trans hc
  refine ⟨fun p _ => by rw [priced,(exclude_values p).1,pow_zero,mul_one],?_,C,hc,?_⟩
  · intro p hp
    refine ⟨1,one_pos,summable_of_ne_finset_zero (s:=range 2) ?_⟩
    intro j hj
    rw [expSum,priced,(exclude_values p).2.2 j (by rw [mem_range] at hj;omega),zero_mul,abs_zero,
      zero_mul]
  apply Eventually.of_forall
  intro p hp j
  rw [priced,abs_mul,abs_of_nonneg (pow_nonneg hc₀ j)]
  refine mul_le_of_le_one_left (by positivity) ?_
  obtain ⟨h₁,h₂,h₃⟩ := exclude_values p
  rcases j with _|(_|j)
  · rw [h₁,abs_one]
  · rw [h₂,abs_neg,abs_one]
  rw [h₃ _ (by omega),abs_zero]
  exact zero_le_one

lemma density_sub (hw : ∀ n, 0 ≤ W n) (h : m ∣ d) (hx : 0 < X) :
    densityAt W d X ≤ densityAt W m X := by
  refine normSum_mono (fun n _ => ?_) hx.le
  by_cases hd : d ∣ n
  · simp [mask,hd,h.trans hd]
  by_cases hm : m ∣ n <;> simp [mask,hd,hm,hw n]

lemma multiple_all (hw : Weight W) (hb : ∀ X : ℝ, 0 < X → normSum W X ≤ B)
    (hB : 0 ≤ B) (hC : 8 ≤ C) (h : ∀ p : ℕ, (p:ℝ) > C → p.Prime → Good W p)
    (hs : PrimeSet S) : Multiple S W B C := by
  have hc : 1 ≤ C := by linarith
  have hc' := zero_le_one.trans hc
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨hw.pos,hB,hc,fun d hd X hx => ?_⟩
    rw [price,profile,prod_empty,mul_one]
    exact ((linear hw).mask_le _ hx.le).trans (hb _ hx)
  | @insert p S hps ih =>
    have hs' := hs.sub (subset_insert p S)
    have hi := ih hs'
    have hp := hs _ (mem_insert_self _ _)
    have hp' := hp.pos
    refine ⟨hw.pos,hB,hc,fun d hd X hx => ?_⟩
    obtain ⟨m,hm,hm',he⟩ := remove_power hd hp
    conv_lhs => rw [← he]
    conv_rhs => rw [← he]
    rw [price_pow hs' hp hps hm.1 hm']
    have h₁ := price_pos hc' S m
    rcases (d.factorization p).eq_zero_or_pos with h₀|hj
    · rw [h₀,pow_zero,one_mul,rateAt,pow_zero,one_mul]
      exact hi.cost m hm X hx
    rcases le_or_gt (p:ℝ) C with hl|hl
    · refine (density_sub hw.pos (dvd_mul_left _ _) hx).trans ((hi.cost m hm X hx).trans ?_)
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₁ ?_) hB
      exact one_le_pow₀ ((one_le_div (by positivity)).mpr hl)
    have hh := (h p hl hp).divisor hw hm' hj hx (mul_nonneg hB h₁) (hi.cost m hm)
    refine hh.trans (le_trans ?_ (by ring : rateAt C p (d.factorization p) *
      (B*price C S m) = B*(rateAt C p (d.factorization p)*price C S m)).le)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hC (by positivity : 0 ≤ (p:ℝ))) _) (mul_nonneg hB h₁)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


def OmitAP (W : ℕ → ℝ) (H : ℕ) (δ E : ℝ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ baseSet H → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ sizeAt (95/100) H →
    ∀ P : ℕ → Prop, Cycle q P → ∀ y : ℝ, HasMean (mask P (without S W)) y →
    ∀ X ≥ (H:ℝ)^δ, |normSum (mask P (without S W)) X - y| ≤ log H ^ E

lemma horizon_fits (hδ : 0 < δ) :
    Fits horizon (fun H => (H:ℝ)^δ) := by
  intro E
  filter_upwards [centers.eventually_ge_atTop (E/δ),centers.eventually_gt_atTop 0,
    logs.eventually_gt_atTop 0,eventually_gt_atTop 0] with H he hy hl hH
  rw [horizon,Real.log_exp,Real.log_rpow (Nat.cast_pos.mpr hH)]
  rw [div_le_iff₀ hδ] at he
  field_simp
  nlinarith

lemma choose_zoom (hδ : 0 < δ) (k : ℕ) :
    ∃ r, Zoom r ∧ Fits horizon r ∧ ∀ᶠ H : ℕ in atTop,
      sizeAt (95/100) H ≤ r H ∧ cutoff k (r H) ≤ (H:ℝ)^δ := by
  have hk : 0 < height k := by unfold height;omega
  let e := min 1 (δ/(5*height k:ℝ))
  have he : 0 < e := by unfold e;positivity
  refine ⟨fun H => (H:ℝ)^e,⟨(tendsto_rpow_atTop he).comp
    tendsto_natCast_atTop_atTop,?_⟩,horizon_fits he,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with H hH
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast hH) (min_le_left _ _)
  filter_upwards [size_below (by norm_num : (95:ℝ)/100<1) he,eventually_ge_atTop 1]
    with H hh hH
  refine ⟨hh,?_⟩
  rw [cutoff,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH)
  push_cast
  rw [mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

lemma omitAP (h : ∀ S, PrimeSet S → Multiple S W B C)
    (hb : 0 ≤ B) (hc : 1 ≤ C) (hd : 0 ≤ D)
    (g : ∀ᶠ R in atTop, Beyond W D R (cutoff k R)) (hδ : 0 < δ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, OmitAP W H δ E := by
  obtain ⟨r,hr,hf,hs⟩ := choose_zoom hδ k
  obtain ⟨K,hK,h₁⟩ := horizon_zoom.rankin (tame_omit hc) (zero_le_one.trans hc)
  filter_upwards [hs,h₁,horizon_zoom.slope one_pos,hr.grow.eventually g,hr.grow.eventually_ge_atTop 1,
    logs.eventually_ge_atTop 1,hf.beats horizon_zoom hr (show 0 ≤ 2*(B+D) by positivity) K E]
    with H hs h₁ ht hg hR hl hv S hS q hq hq' P hp y hm X hx
  have hS' := (head_primes _).sub hS
  have hu : 0 < r H := zero_lt_one.trans_le hR
  have hl' := zero_lt_one.trans_le hl
  exact ((resolve_without W hS').rate (h S hS') (h₁ S hS) ht.1.le ht.2 (by positivity)
    hd hg hR (cutoff_pos k hu) hq (hq'.trans hs.1) hp hm (hs.2.trans hx)).trans hv

lemma omit_plain (hδ : 0 < δ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, OmitAP plain H δ E :=
  omitAP (fun S _ => plain_multiple S) zero_le_one le_rfl (by norm_num : (0:ℝ)≤3)
    ((eventually_ge_atTop 1).mono (fun _ h => beyond_plain 1 h)) hδ E

lemma omit_form (f : Form N k χ a) (hn : ¬ CM a) (hδ : 0 < δ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, OmitAP (wt k a) H δ E := by
  obtain ⟨B,hB,hb⟩ := (linear f.weights).bd
  obtain ⟨C,hC,g⟩ := beyond_form f hn
  obtain ⟨P,hP⟩ := eventually_atTop.mp (good_eventual f)
  have hc : (8:ℝ) ≤ max 8 (P:ℝ) := le_max_left _ _
  have ha : ∀ p : ℕ, (p:ℝ) > max 8 (P:ℝ) → p.Prime → Good (wt k a) p :=
    fun p hp => hP p (Nat.cast_le (α:=ℝ) |>.mp ((le_max_right _ _).trans hp.le))
  exact omitAP (fun S => multiple_all (S:=S) f.weights hb hB hc ha) hB (by linarith) hC.le g hδ E

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


lemma omit_link (f : Form N k χ a) (hn : ¬ CM a)
    (ht : PrimeSet T) (hs : S ⊆ T) (hq : 0 < q) (hc : q.primeFactors ⊆ S) :
    Linked (without T (wt k a)) (without S plain) q (ratioAt (wt k a) S (T \ S)) := by
  have hS := ht.sub hs
  refine base_linked hq ((regular f hn).without ht) (plain_regular.without hS)
    ((linear f.weights).without _) (plain_linear.without _) (unit_support hq (hc.trans hs) _)
    (unit_support hq hc _) ?_
  have ht' : PrimeSet (T \ S) := ht.sub sdiff_subset
  have hu : S ∪ (T \ S) = T := by ext p;simp only [mem_union,Finset.mem_sdiff];exact
    ⟨fun h => h.elim (@hs p) And.left,fun h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩⟩
  rw [← scalar hS ht' disjoint_sdiff_self_right (regular f hn) f.weights
    (fun _ hp => form_data f hp),hu]

lemma masked_limit (h : Regular W) (hq : 0 < q) (hp : Cycle q P) :
    HasMean (mask P W) (mean (mask P W)) := by
  rw [(h.ev.mask_limit hq hp).id]
  exact h.ev.mask_limit hq hp

lemma omit_shift (f : Form N k χ a) (hn : ¬ CM a)
    (h₁ : OmitAP (wt k a) H δ E) (h₂ : OmitAP plain H δ E)
    (hs : S ⊆ baseSet H) (hq : 0 < q) (hq' : (q:ℝ) ≤ sizeAt (95/100) H)
    (hc : q.primeFactors ⊆ S) (hp : Cycle q P) (he : Cycle q Q)
    (hu : u.Coprime q) (h : ∀ m, P m ↔ Q (m*u))
    (hx : (H:ℝ)^δ ≤ X) (hy : (H:ℝ)^δ ≤ Y) :
    |normSum (mask P (without (baseSet H) (wt k a))) X -
      ratioAt (wt k a) S (baseSet H \ S) * normSum (mask Q (without S plain)) Y| ≤
        log H ^ E + |ratioAt (wt k a) S (baseSet H \ S)| * log H ^ E := by
  obtain ⟨y,hm,hm'⟩ := (omit_link f hn (head_primes _) hs hq hc).law _ hp
  refine ap_sub (h₁ _ (Subset.refl _) q hq hq' P hp _ hm X hx) (h₂ _ hs q hq hq' Q he y ?_ Y hy)
  have hr := plain_regular.without ((head_primes _).sub hs)
  rw [← hm'.id,hr.rotate hq hu hp he h]
  exact masked_limit hr hq he

lemma adj_log (f : Form N k χ a) : ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H,
    |adjust (wt k a) (primes w)| ≤ log H := by
  obtain ⟨B,_,h⟩ := adjustment f
  obtain ⟨D,hd⟩ := eventually_atTop.mp h
  filter_upwards [logs.eventually_ge_atTop B,logs.eventually_ge_atTop D] with H hb hD w hw
  exact (hd w (hD.trans hw)).trans hb

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


def thicken (W : ℕ → ℝ) (I : Finset ℕ) (V : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ I, if d ∣ n then W d * V (n/d) else 0

def tally (W : ℕ → ℝ) (I : Finset ℕ) := ∑ d ∈ I, W d / d

lemma tally_nn (hw : Weight W) (I : Finset ℕ) : 0 ≤ tally W I :=
  sum_nonneg fun _ _ => div_nonneg (hw.pos _) (Nat.cast_nonneg _)

lemma tally_bound (f : Form N k χ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ I : Finset ℕ,
    (∀ n ∈ I, smooth (baseSet H) n) → tally (wt k a) I ≤ log H ^ K := by
  obtain ⟨K,hK,h₁⟩ := horizon_zoom.rankin (tame f).free zero_le_one
  refine ⟨K,hK,?_⟩
  filter_upwards [h₁,horizon_zoom.slope one_pos] with H hh ht I hi
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_))
    ((hh (baseSet H) (Subset.refl _)).le zero_le_one ht.1.le hi)
  unfold atPowers
  rw [price_one (hi n hn),← weight_eq_profile f.weights (head_primes _) (hi n hn),
    abs_of_nonneg (f.weights.pos _),mul_one_div]

lemma thicken_sum (hd : 0 < d) (W V : ℕ → ℝ) (P : ℕ → Prop) (M : ℕ) :
    (∑ n ∈ Icc 1 M, if d ∣ n then W d * mask P (fun k => V (k/d)) n else 0) =
    W d * ∑ n ∈ Icc 1 (M/d), mask (fun m => P (m*d)) V n := by
  rw [← sum_filter,mul_sum]
  symm
  refine sum_bij (fun n _ => n*d) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hm⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hn hd,(Nat.le_div_iff_mul_le hd).mp hm⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hd he
  · intro n hn
    obtain ⟨hn,hd'⟩ := mem_filter.mp hn
    obtain ⟨hp,hm⟩ := mem_Icc.mp hn
    exact ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd') hd,Nat.div_le_div_right hm⟩,
      Nat.div_mul_cancel hd'⟩
  intro n _
  rw [mask,mask,Nat.mul_div_cancel _ hd]

lemma thicken_norm (hi : ∀ d ∈ I, 0 < d) (W V : ℕ → ℝ) (P : ℕ → Prop) (X : ℝ) :
    normSum (mask P (thicken W I V)) X =
    ∑ d ∈ I, W d / d * normSum (mask (fun m => P (m*d)) V) (X/d) := by
  have ht (n : ℕ) : mask P (thicken W I V) n =
      ∑ d ∈ I, if d ∣ n then W d * mask P (fun k => V (k/d)) n else 0 := by
    by_cases hp : P n <;> simp [mask,hp,thicken]
  rw [normSum,sum_congr rfl (fun n _ => ht n),sum_comm,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := hi d hd
  rw [thicken_sum hd',normSum,Nat.floor_div_natCast]
  by_cases hx : X = 0
  · simp [hx]
  field_simp

lemma masked_sub (W V : ℕ → ℝ) (c X : ℝ) (P : ℕ → Prop) :
    normSum (mask P (fun n => W n - c*V n)) X =
    normSum (mask P W) X - c*normSum (mask P V) X := by
  rw [normSum,normSum,normSum,← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases h : P n <;> simp [mask,h]

lemma thicken_bd (hw : Weight W) (hi : ∀ d ∈ I, 0 < d)
    (h : ∀ d ∈ I, |normSum (mask (fun m => P (m*d)) V) (X/d) - t| ≤ E) :
    |normSum (mask P (thicken W I V)) X - tally W I * t| ≤ tally W I * E := by
  rw [thicken_norm hi,tally,sum_mul,sum_mul,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hd' := div_nonneg (hw.pos d) (Nat.cast_nonneg d (α:=ℝ))
  rw [← mul_sub,abs_mul,abs_of_nonneg hd']
  exact mul_le_mul_of_nonneg_left (h d hd) hd'

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

def remains (H : ℕ) (S T : Finset ℕ) := (baseSet H \ S) \ T

def kept (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) :=
  (short S (tenth H)).filter (fun d => W d ≤ log H ^ C)

lemma kept_mem : d ∈ kept W H C S ↔ smooth S d ∧ (d:ℝ) ≤ tenth H ∧ W d ≤ log H ^ C := by
  rw [kept,mem_filter,short_mem (by unfold tenth;positivity),and_assoc]

lemma kept_pos (hd : d ∈ kept W H C S) : 0 < d := (kept_mem.mp hd).1.1

lemma smooth.mono (hd : smooth S d) (h : S ⊆ T) : smooth T d := ⟨hd.1,hd.2.trans h⟩

lemma smooth.outside (hd : smooth S d) (ht : PrimeSet T) (h : Disjoint T S) : avoid T d :=
  fun p hp hu => disjoint_left.mp h hp (hd.2 (Nat.mem_primeFactors.mpr
    ⟨ht p hp,hu,hd.1.ne'⟩))

lemma smooth.pair (hd : smooth S d) (he : smooth T e) (h : Disjoint S T) :
    d.Coprime e := Nat.coprime_of_dvd fun p hp hpd hpe => disjoint_left.mp h
      (hd.2 (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.1.ne'⟩))
      (he.2 (Nat.mem_primeFactors.mpr ⟨hp,hpe,he.1.ne'⟩))

lemma rem_sub (H : ℕ) (S T : Finset ℕ) : remains H S T ⊆ baseSet H :=
  sdiff_subset.trans sdiff_subset

lemma rem_disj (H : ℕ) (S T : Finset ℕ) : Disjoint (remains H S T) S :=
  Disjoint.mono_left sdiff_subset disjoint_sdiff_self_left

def peeled (W : ℕ → ℝ) (H : ℕ) (S J : Finset ℕ) (n : ℕ) :=
  thicken W J (without (baseSet H) W) n -
    (tally W J * ratioAt W S (baseSet H \ S)) * without S plain n

def longRaw (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S T : Finset ℕ) :=
  thicken W (kept W H C S) (peeled W H S (kept W H C (remains H S T)))

lemma split_scale (hH : 0 < H) (hd : 0 < d) (hd' : (d:ℝ) ≤ tenth H)
    (hx : (H:ℝ)^(δ+1/10) ≤ X) : (H:ℝ)^δ ≤ X/d := by
  rw [le_div_iff₀ (by positivity)]
  rw [Real.rpow_add (by positivity)] at hx
  exact (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (H:ℝ)^δ)).trans hx

lemma peeled_bd (f : Form N k χ a) (hn : ¬ CM a) (hH : 0 < H)
    (h₁ : OmitAP (wt k a) H (3/10) E) (h₂ : OmitAP plain H (3/10) E)
    (hs : S ⊆ baseSet H) (hq : 0 < q) (hq' : (q:ℝ) ≤ sizeAt (95/100) H)
    (hc : q.primeFactors ⊆ S) (hp : Cycle q P) (hx : (H:ℝ)^(4/10:ℝ) ≤ X)
    (hj : I ⊆ kept (wt k a) H C (remains H S T)) :
    |normSum (mask P (peeled (wt k a) H S I)) X| ≤ tally (wt k a) I *
        (log H ^ E + |ratioAt (wt k a) S (baseSet H \ S)| * log H ^ E) := by
  unfold peeled
  rw [masked_sub,mul_assoc]
  refine thicken_bd f.weights (fun d hd => kept_pos (hj hd)) ?_
  intro d hd
  obtain ⟨hsd,hd',_⟩ := kept_mem.mp (hj hd)
  refine omit_shift f hn h₁ h₂ hs hq hq' hc (hp.twist d) hp
    (hsd.pair (show smooth S q from ⟨hq,hc⟩) (rem_disj _ _ _)) (fun _ => Iff.rfl)
    (split_scale hH hsd.1 hd' ?_) ?_
  · norm_num;norm_num at hx;exact hx
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH) (by norm_num :
    (3:ℝ)/10 ≤ 4/10)).trans hx

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

def SmallAP (V : ℕ → ℝ) (H : ℕ) (w E : ℝ) :=
  ∀ X : ℝ, (H:ℝ)^(1/2:ℝ) ≤ X → X ≤ H → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ w →
    ∀ P : ℕ → Prop, Cycle q P → |normSum (mask P V) X| ≤ log H ^ E

lemma raw_bound (f : Form N k χ a) (hn : ¬ CM a) (hH : 0 < H)
    (h₁ : OmitAP (wt k a) H (3/10) E) (h₂ : OmitAP plain H (3/10) E)
    (hs : S ⊆ baseSet H) (hq : 0 < q) (hq' : (q:ℝ) ≤ sizeAt (95/100) H)
    (hc : q.primeFactors ⊆ S) (hp : Cycle q P) (hx : (H:ℝ)^(1/2:ℝ) ≤ X)
    (C : ℝ) (T : Finset ℕ) :
    |normSum (mask P (longRaw (wt k a) H C S T)) X| ≤
      tally (wt k a) (kept (wt k a) H C S) *
      (tally (wt k a) (kept (wt k a) H C (remains H S T)) *
        (log H ^ E + |ratioAt (wt k a) S (baseSet H \ S)| * log H ^ E)) := by
  rw [← sub_zero (normSum _ _),← mul_zero (tally (wt k a) (kept (wt k a) H C S))]
  refine thicken_bd f.weights (fun d hd => kept_pos hd) ?_
  intro d hd
  rw [sub_zero]
  refine peeled_bd f hn hH h₁ h₂ hs hq hq' hc (hp.twist d)
    (split_scale hH (kept_pos hd) (kept_mem.mp hd).2.1 ?_) (Subset.refl _)
  norm_num;exact hx

lemma log_absorb (K E : ℝ) : ∀ᶠ H : ℕ in atTop,
    log H ^ K * (log H ^ K *
      (log H ^ (E-2*K-2) + log H * log H ^ (E-2*K-2))) ≤ log H ^ E := by
  filter_upwards [logs.eventually_ge_atTop 1,compare_power 2
    (show E-1 < E by linarith)] with H hl he
  have hl' := zero_lt_one.trans_le hl
  refine le_trans ?_ he
  calc
    _ ≤ log H ^ K * (log H ^ K * (log H * log H ^ (E-2*K-2)
        + log H * log H ^ (E-2*K-2))) := by
      gcongr
      exact le_mul_of_one_le_left (by positivity) hl
    _ = 2 * log H ^ (E-1) := by
      rw [← two_mul,← mul_assoc,← Real.rpow_add hl',mul_left_comm _ (2:ℝ),
        ← mul_assoc _ (log H),← Real.rpow_add_one hl'.ne',← Real.rpow_add hl']
      ring_nf

theorem raw_ap (f : Form N k χ a) (hn : ¬ CM a) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ w ≥ log H, w ≤ sizeAt (95/100) H →
      ∀ (C : ℝ) (T : Finset ℕ), SmallAP (longRaw (wt k a) H C (primes w) T) H w E := by
  obtain ⟨K,hK,h⟩ := tally_bound f
  filter_upwards [h,omit_form f hn (by norm_num : (0:ℝ)<3/10) (E-2*K-2),
    omit_plain (by norm_num : (0:ℝ)<3/10) (E-2*K-2),adj_log f,size_le_horizon
      (by norm_num : (95:ℝ)/100<1),log_absorb K E,logs.eventually_gt_atTop 0,eventually_gt_atTop 0]
    with H ht h₁ h₂ ha hh he hl hH w hw hw' C T X hx _ q hq hq' P hp
  have hs := primes_mono (hw'.trans hh)
  refine (raw_bound f hn hH h₁ h₂ hs hq (hq'.trans hw') (cover hq') hp hx C T).trans
    (le_trans ?_ he)
  have hr := (ratio_abs_le f (primes w) ((head_primes H).sub
    (show baseSet H \ primes w ⊆ baseSet H from sdiff_subset))).trans (ha w hw)
  have ta := tally_nn f.weights (kept (wt k a) H C (remains H (primes w) T))
  gcongr
  · exact ht _ fun _ h => (kept_mem.mp h).1.mono hs
  · exact ht _ fun _ h => (kept_mem.mp h).1.mono (rem_sub _ _ _)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

lemma avoid_unit (hs : PrimeSet S) (hn : 0 < n) (he : small S n = 1) : avoid S n := by
  intro p hp hd
  have hv := val_small hs hp n
  rw [he,Nat.factorization_one,Finsupp.zero_apply] at hv
  have hj : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs p hp,hd,hn.ne'⟩
  rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hj
  exact hj hv.symm

lemma small_quot (hs : PrimeSet S) (hn : 0 < n) :
    0 < n / small S n ∧ avoid S (n/small S n) ∧
    (small S n).Coprime (n/small S n) := by
  have hd := small_dvd hs hn
  have hs' := small_smooth hs n
  have hx := Nat.div_pos (Nat.le_of_dvd hn hd) hs'.1
  have he : small S (n / small S n) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hs'.1
    conv_lhs => lhs;rw [← small_eq hs']
    rw [← small_mul S hs'.1.ne' hx.ne',Nat.mul_div_cancel' hd,mul_one]
  have ha := avoid_unit hs hx he
  exact ⟨hx,ha,Nat.coprime_of_dvd fun p hp h₁ => ha p (hs'.2 (Nat.mem_primeFactors.mpr
    ⟨hp,h₁,hs'.1.ne'⟩))⟩

lemma small_split (hw : Weight W) (hs : PrimeSet S) (hn : 0 < n) :
    W (small S n) * W (n/small S n) = W n := by
  rw [← hw.mul _ _ (small_quot hs hn).2.2,Nat.mul_div_cancel' (small_dvd hs hn)]

lemma thicken_exact (hs : PrimeSet S) (hi : ∀ d ∈ I, smooth S d)
    (hn : 0 < n) (W V : ℕ → ℝ) :
    thicken W I (without S V) n =
    if small S n ∈ I then W (small S n) * V (n/small S n) else 0 := by
  have hy (d : ℕ) (hd : d ∈ I) (hne : d ≠ small S n) :
      (if d ∣ n then W d * without S V (n/d) else 0) = 0 := by
    split
    next h =>
      have ht := hi d hd
      have hn' := Nat.div_pos (Nat.le_of_dvd hn h) ht.1
      have ha : ¬ avoid S (n/d) := by
        intro h'
        apply hne
        exact (by rw [← small_eq ht,← mul_one (small S d),← small_avoid h',
          ← small_mul S ht.1.ne' hn'.ne',Nat.mul_div_cancel' h])
      rw [without,mask,ite_eq_right ha,mul_zero]
    rfl
  unfold thicken
  split
  next he =>
    rw [sum_eq_single_of_mem _ he hy,ite_eq_left (small_dvd hs hn),
      without,mask,ite_eq_left (small_quot hs hn).2.1]
  next he => exact sum_eq_zero fun d hd => hy d hd (fun e => he (e ▸ hd))

lemma smooth_off (hs : PrimeSet S) (ht : PrimeSet T) (hst : Disjoint S T)
    (hn : 0 < n) : avoid T (n / small S n) ↔ avoid T n := by
  have hh := ((small_smooth hs n).outside ht hst.symm)
  have hv := avoid_mul ht (small S n) (n/small S n)
  rw [Nat.mul_div_cancel' (small_dvd hs hn),and_iff_right hh] at hv
  exact hv.symm

lemma smooth_other (hs : PrimeSet S) (ht : PrimeSet T) (hst : Disjoint S T)
    (hn : 0 < n) : small T (n / small S n) = small T n := by
  have hh := ((small_smooth hs n).outside ht hst.symm)
  have hv := small_mul T (small_pos hs n).ne' (small_quot hs hn).1.ne'
  rw [Nat.mul_div_cancel' (small_dvd hs hn),small_avoid hh,one_mul] at hv
  exact hv.symm

lemma thicken_deplete (hw : Weight W) (hs : PrimeSet S) (ht : PrimeSet T)
    (hst : Disjoint S T) (hi : ∀ d ∈ I, smooth S d) (hn : 0 < n) :
    thicken W I (without (S ∪ T) W) n =
      if small S n ∈ I then without T W n else 0 := by
  rw [← without_union,thicken_exact hs hi hn]
  by_cases ha : avoid T n <;>
    simp only [without,mask,smooth_off hs ht hst hn,ha,↓reduceIte,mul_zero,small_split hw hs hn]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

structure Cut (H : ℕ) (S T : Finset ℕ) : Prop where
  head : S ⊆ baseSet H
  body : T ⊆ baseSet H
  sep : Disjoint S T

lemma Cut.left (h : Cut H S T) : PrimeSet S := (head_primes _).sub h.head
lemma Cut.right (h : Cut H S T) : PrimeSet T := (head_primes _).sub h.body

lemma rem_prime (H : ℕ) (S T : Finset ℕ) : PrimeSet (remains H S T) :=
  (head_primes _).sub (rem_sub _ _ _)

lemma rem_sep (H : ℕ) (S T : Finset ℕ) : Disjoint (remains H S T) (S ∪ T) :=
  disjoint_union_right.mpr ⟨rem_disj H S T,disjoint_sdiff_self_left⟩

lemma Cut.all (h : Cut H S T) : remains H S T ∪ (S ∪ T) = baseSet H := by
  ext p
  simp only [remains,mem_union,Finset.mem_sdiff]
  have hs := @h.head p
  have ht := @h.body p
  tauto

lemma Cut.tail (h : Cut H S T) : remains H S T ∪ T = baseSet H \ S := by
  apply sdiff_union_of_subset
  exact fun _ hp => Finset.mem_sdiff.mpr ⟨h.body hp,disjoint_right.mp h.sep hp⟩

def chargeKept (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S T : Finset ℕ) :=
  tally W (kept W H C (remains H S T)) * ratioAt W S (baseSet H \ S)

lemma thicken_congr (hn : 0 < n) (hi : ∀ d ∈ I, 0 < d)
    (h : ∀ m, 0 < m → F m = G m) (W : ℕ → ℝ) :
    thicken W I F n = thicken W I G n := by
  refine sum_congr rfl fun d hd => ?_
  split
  next ht => rw [h _ (Nat.div_pos (Nat.le_of_dvd hn ht) (hi d hd))]
  rfl

lemma peeled_exact (h : Cut H S T) (hw : Weight W) (hn : 0 < n) (C : ℝ) :
    peeled W H S (kept W H C (remains H S T)) n =
      without S (fun m => (if small (remains H S T) m ∈ kept W H C (remains H S T)
        then without T W m else 0) - chargeKept W H C S T) n := by
  have hg : PrimeSet (S ∪ T) := fun p hp => (mem_union.mp hp).elim (h.left p) (h.right p)
  have hx := thicken_deplete (I:=kept W H C (remains H S T)) hw (rem_prime H S T) hg
    (rem_sep _ _ _) (fun d hd => (kept_mem.mp hd).1) hn
  rw [h.all] at hx
  rw [peeled,hx,← without_union,chargeKept]
  by_cases ha : avoid S n <;> simp [without,mask,ha,plain]

lemma raw_exact (h : Cut H S T) (hw : Weight W) (hn : 0 < n) (C : ℝ) :
    longRaw W H C S T n = if small S n ∈ kept W H C S then
      (if small (remains H S T) n ∈ kept W H C (remains H S T) then without T W n else 0)
       - chargeKept W H C S T * model S W n else 0 := by
  rw [longRaw,thicken_congr hn (fun d hd => kept_pos hd) (fun _ hm => peeled_exact h hw hm C),
    thicken_exact h.left (fun _ hd => (kept_mem.mp hd).1) hn]
  split
  · rw [mul_sub,smooth_other h.left (rem_prime H S T) (rem_disj _ _ _).symm hn,
      mul_comm _ (chargeKept _ _ _ _ _),model]
    by_cases ht : avoid T n <;>
      simp only [without,mask,smooth_off h.left h.right h.sep hn,ht,↓reduceIte,
        mul_ite,mul_zero,small_split hw h.left hn]
  rfl

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

lemma tally_tail (f : Form N k χ a) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ I : Finset ℕ, (∀ n ∈ I, smooth (baseSet H) n) →
    (∀ n ∈ I, tenth H ≤ (n:ℝ)) → tally (wt k a) I ≤ log H ^ E := by
  filter_upwards [horizon_fit.rankin_tail horizon_zoom tenth_zoom (tame f).free
    zero_le_one E] with H h I hi ht
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) (h (baseSet H) (Subset.refl _) I hi ht)
  unfold atPowers
  rw [price_one (hi n hn),← weight_eq_profile f.weights (head_primes _) (hi n hn),
    abs_of_nonneg (f.weights.pos _),mul_one_div]

lemma tally_pow (f : Form N k χ a) :
    ∃ u K : ℝ, 0 < u ∧ 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ I : Finset ℕ,
    (∀ n ∈ I, smooth (baseSet H) n) →
      ∑ n ∈ I, (wt k a n * wt k a n ^ u) / n ≤ log H ^ K := by
  obtain ⟨J,hJ,hb⟩ := (tame f).bump
  obtain ⟨K,hK,h₁⟩ := horizon_zoom.rankin hb.free zero_le_one
  refine ⟨(J:ℝ)⁻¹,K,by positivity,hK,?_⟩
  filter_upwards [h₁,horizon_zoom.slope one_pos] with H hh ht I hi
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_))
    ((hh (baseSet H) (Subset.refl _)).le zero_le_one ht.1.le hi)
  have he := prodAt_eq hb.one (head_primes H) (hi n hn).2
  rw [price_one (hi n hn),← he,prodAt_raise,prodAt_wt f.weights (hi n hn).1,
    abs_of_nonneg (f.weights.pos _),mul_one_div,bump,Real.rpow_add_of_nonneg
      (f.weights.pos _) zero_le_one (by positivity),Real.rpow_one]

lemma tally_over (f : Form N k χ a) (E : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ C ≥ K, ∀ I : Finset ℕ,
    (∀ n ∈ I, smooth (baseSet H) n) →
    (∀ n ∈ I, log H ^ C ≤ wt k a n) → tally (wt k a) I ≤ log H ^ E := by
  obtain ⟨u,D,hu,hD,h⟩ := tally_pow f
  let K := (D+|E|+1)/u
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [h,logs.eventually_ge_atTop 1] with H hh hl C hc I hi ht
  have hl' := zero_lt_one.trans_le hl
  apply le_of_mul_le_mul_right _ (show 0 < (log H ^ C)^u by positivity)
  rw [tally,sum_mul]
  refine le_trans (sum_le_sum fun n hn => ?_) ((hh I hi).trans ?_)
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (ht n hn) hu.le) (f.weights.pos _)) (by positivity)
  rw [← Real.rpow_mul hl'.le,← Real.rpow_add hl']
  apply Real.rpow_le_rpow_of_exponent_le hl
  exact (by linarith [neg_le_abs E,(div_le_iff₀ hu).mp hc])

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

lemma tally_limit (f : Form N k χ a) (hs : PrimeSet S) :
    Tendsto (fun m => tally (wt k a) (rectangle S m)) atTop (𝓝 (eulerMass (wt k a) S)) := by
  have he (m : ℕ) : tally (wt k a) (rectangle S m) =
      ∏ p ∈ S, ∑ j ∈ range m, localW p (wt k a) j := by
    refine Eq.trans (sum_congr rfl fun _ hn =>
      (profile_local f.weights hs (rect_smooth hs hn)).symm) ?_
    exact euler hs _ _
  simp_rw [he]
  exact tendsto_finsetProd _ fun p hp => (form_data f (hs p hp)).2.hasSum.tendsto_sum_nat

lemma tally_small (f : Form N k χ a) (hs : PrimeSet S) (hi : ∀ d ∈ I, smooth S d) :
    tally (wt k a) I ≤ eulerMass (wt k a) S := by
  refine le_trans (le_of_eq (sum_congr rfl fun d hd => (profile_local f.weights hs (hi d hd)).symm))
    (euler_bound (W:=fun p => seriesAt p (wt k a)) hs hi
      (fun p hp => (form_data f (hs p hp)).1) ?_)
  intro p hp J
  exact (form_data f (hs p hp)).2.sum_le_tsum _ fun j _ => f.weights.local_pos p j

lemma tally_partial (f : Form N k χ a) (hs : PrimeSet S)
    (h : ∀ T : Finset ℕ, (∀ d ∈ T, smooth S d) → (∀ d ∈ T, d ∉ I) → tally (wt k a) T ≤ E) :
    eulerMass (wt k a) S - tally (wt k a) I ≤ E := by
  apply sub_le_iff_le_add.mpr
  refine le_of_tendsto (tally_limit f hs) (Eventually.of_forall fun m => ?_)
  rw [tally,← sum_sdiff (show rectangle S m ∩ I ⊆ rectangle S m from inter_subset_left),
    show rectangle S m \ (rectangle S m ∩ I) = rectangle S m \ I by ext;simp]
  exact add_le_add (h _ (fun _ hd => rect_smooth hs (Finset.mem_sdiff.mp hd).1)
    (fun _ hd => (Finset.mem_sdiff.mp hd).2)) (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ _ _ => div_nonneg (f.weights.pos _) (by positivity)))

def coverage (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) :=
  tally W (kept W H C S) / eulerMass W S

lemma coverage_bounds (f : Form N k χ a) (hs : PrimeSet S) (H : ℕ) (C : ℝ) :
    0 ≤ coverage (wt k a) H C S ∧ coverage (wt k a) H C S ≤ 1 :=
  ⟨div_nonneg (tally_nn f.weights _) (euler_pos f hs).le,
    (div_le_one (euler_pos f hs)).mpr
      (tally_small f hs (fun _ hd => (kept_mem.mp hd).1))⟩

lemma charge_eq (h : Cut H S T) (W : ℕ → ℝ) (C : ℝ) :
    chargeKept W H C S T = coverage W H C (remains H S T) * ratioAt W S T := by
  rw [chargeKept,coverage,ratio_eq,ratio_eq,← h.tail,eulerMass,
    prod_union (show Disjoint (remains H S T) T from disjoint_sdiff_self_left)]
  simp only [eulerMass]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma charge_le (h : Cut H S T) (f : Form N k χ a) (C : ℝ) :
    |chargeKept (wt k a) H C S T| ≤ |adjust (wt k a) S| := by
  obtain ⟨h₁,h₂⟩ := coverage_bounds f (rem_prime H S T) H C
  rw [charge_eq h,abs_mul,abs_of_nonneg h₁]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans (ratio_abs_le f S h.right)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

theorem coverage_good (f : Form N k χ a) (E : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ C ≥ K, ∀ S : Finset ℕ, S ⊆ baseSet H →
      1 - coverage (wt k a) H C S ≤ log H ^ E := by
  obtain ⟨K,hK,h⟩ := tally_over f (E-1)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,tally_tail f (E-1),compare_power 2 (show E-1 < E by linarith)]
    with H hh ht h₂ C hc S hs
  have hS := (head_primes _).sub hs
  have he := euler_pos f hS
  rw [coverage,← div_self he.ne',← sub_div]
  refine (div_le_self (sub_nonneg.mpr (tally_small f hS
    (fun _ hd => (kept_mem.mp hd).1))) (euler_one f hS)).trans ?_
  apply tally_partial f hS
  intro I hi hm
  have hg (n : ℕ) (hn : n ∈ I) := (hi n hn).mono hs
  let P : ℕ → Prop := fun n => tenth H ≤ (n:ℝ)
  rw [tally,← sum_filter_add_sum_filter_not I P]
  rw [two_mul] at h₂
  refine (add_le_add (ht _ (fun _ h => hg _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)) (hh C hc _ (fun _ h => hg _ (mem_filter.mp h).1) ?_)).trans h₂
  intro n hn
  obtain ⟨hn,hx⟩ := mem_filter.mp hn
  exact le_of_not_gt fun he => hm n hn (kept_mem.mpr ⟨hi _ hn,(lt_of_not_ge hx).le,he.le⟩)

theorem charge_good (f : Form N k χ a) (E : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ C ≥ K, ∀ w ≥ log H, ∀ T : Finset ℕ,
      Cut H (primes w) T →
      |chargeKept (wt k a) H C (primes w) T - ratioAt (wt k a) (primes w) T| ≤ log H ^ E := by
  obtain ⟨K,hK,h⟩ := coverage_good f (E-1)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,adj_log f,logs.eventually_gt_atTop 0] with H hh ha hl C hc w hw T ht
  obtain ⟨_,h₁⟩ := coverage_bounds f (rem_prime H (primes w) T) H C
  rw [charge_eq ht,abs_sub_comm,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
  refine (mul_le_mul (hh C hc _ (rem_sub _ _ _))
    ((ratio_abs_le f _ ht.right).trans (ha _ hw)) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add_one hl.ne',sub_add_cancel]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {I Y₀ Z₀ : Finset ℕ}


variable {I₀ I₁ : Finset ℕ}

lemma profile_union {α : Type*} [CommMonoid α] (h : Disjoint S T) (A : ℕ → ℕ → α) (n : ℕ) :
    profile (S ∪ T) A n = profile S A n * profile T A n := prod_union h

lemma profile_model (hw : Weight W) (hs : PrimeSet S) (n : ℕ) :
    profile S (atPowers W) n = W (small S n) := (model_eq hw hs n).symm

lemma head_split (h : Cut H S T) (hw : Weight W) (ha : avoid T n) :
    profile (baseSet H) (atPowers W) n = W (small (remains H S T) n) * W (small S n) := by
  conv_lhs => rw [← h.all]
  rw [profile_union (rem_sep _ _ _),profile_union h.sep,
    profile_model hw (rem_prime _ _ _),profile_model hw h.left,profile_model hw h.right,
    small_avoid ha,hw.one,mul_one]

lemma kept_bd (h : Cut H S T) (hw : Weight W) (hn : n ∈ Icc 1 H)
    (hz : horizon H ≤ H) (hs : small S n ∈ kept W H C S)
    (hy : small (remains H S T) n ∈ kept W H C (remains H S T)) (hl' : 0 < log H) :
    |without T W n| ≤ log H ^ (C+C) * profile (outer H) (major W 0) n := by
  have hl := log_nn H
  have hu := powers_under hw 0
  rw [without,mask]
  split
  next ht =>
    rw [abs_of_nonneg (hw.pos _),← prodAt_wt hw (mem_Icc.mp hn).1,
      split_profile (mem_Icc.mp hn).2 hu.one hz,head_split h hw ht]
    have hr : log H ^ (C+C) = log H ^ C * log H ^ C :=
      Real.rpow_add hl' _ _
    rw [hr]
    exact mul_le_mul (mul_le_mul (kept_mem.mp hy).2.2 (kept_mem.mp hs).2.2 (hw.pos _)
      (by positivity)) (hu.bound (outer_primes _) _) (hu.pos (outer_primes _) _) (by positivity)
  rw [abs_zero]
  exact mul_nonneg (by positivity) ((hu.pos (outer_primes _) _).trans (hu.bound (outer_primes _) _))

lemma raw_size (h : Cut H S T) (f : Form N k χ a) (hn : n ∈ Icc 1 H)
    (hz : horizon H ≤ H) (hl : 2 ≤ log H) (hc : 1 ≤ C)
    (hb : |adjust (wt k a) S| ≤ log H) :
    |longRaw (wt k a) H C S T n| ≤ log H ^ (C+C+1) * profile (outer H) (major (wt k a) 0) n := by
  have hl' : 1 ≤ log H := by linarith
  have hl₀ := zero_lt_one.trans_le hl'
  have hu := (major_tame f 0).profile_ge (outer_primes H) n
  have hu' := zero_lt_one.trans_le hu
  rw [raw_exact h f.weights (mem_Icc.mp hn).1]
  split
  next hs =>
    let B := log H ^ (C+C) * profile (outer H) (major (wt k a) 0) n
    refine (abs_sub _ _).trans (le_trans (b:=B+B) (add_le_add ?_ ?_) ?_)
    · split
      next hy => exact kept_bd h f.weights hn hz hs hy hl₀
      rw [abs_zero]
      unfold B
      positivity
    · rw [abs_mul,model,abs_of_nonneg (f.weights.pos _)]
      refine (mul_le_mul ((charge_le h f C).trans hb) (kept_mem.mp hs).2.2
        (f.weights.pos _) hl₀.le).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hu)
      rw [Real.rpow_add hl₀]
      exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hl' hc) (by positivity)
    rw [← two_mul,Real.rpow_add_one hl₀.ne']
    exact (mul_le_mul_of_nonneg_right hl (by unfold B; positivity)).trans_eq (by unfold B;ring)
  rw [abs_zero]
  positivity

end OGP.Model
end
end
