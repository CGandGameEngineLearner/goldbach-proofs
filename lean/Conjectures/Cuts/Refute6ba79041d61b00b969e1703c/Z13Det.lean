import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z12Force
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Moment
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Chaos
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z01Events

section PartDet
noncomputable section
namespace Shape
open Finset Quarter Filter
open scoped Classical
variable {K k r : ℕ} {Y R V x : ℝ}

def ds : ℝ := (0.249999:ℝ)

lemma ds_pos : 0 < ds := by norm_num [ds]

private lemma from_mid (hY : 0 < Y) (hr : 1 ≤ R)
    (hv : R^100000 = V) (hy : Y ≤ V * R^3) :
    Y/R ≤ (Y^4)^ds / Real.sqrt R := by
  have hp : 0 < R := by linarith
  have vp := vpos_aux hp hv
  have he : Real.log V = 100000 * Real.log R := by rw [←hv,Real.log_pow];norm_num
  have h := Real.log_le_log hY hy
  rw [Real.log_mul vp.ne' (by positivity),Real.log_pow,he] at h
  rw [←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_div hY.ne' hp.ne',Real.log_div (by positivity) (by positivity),Real.log_sqrt hp.le,
    Real.log_rpow (by positivity),Real.log_pow,ds]
  norm_num at h ⊢
  linarith [Real.log_nonneg hr]

lemma rem_det (hRH : RiemannHypothesis) (hf : Raw K k) (hr : 1 ≤ r) (hx : 0 ≤ x) :
    |rem K k r x| ≤ x^ds / Real.sqrt (grow K ^ r) := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    simp [rem,remainder,Quarter.saw,Real.zero_rpow ds_pos.ne']
  let Y := x^(((4:ℕ):ℝ)⁻¹)
  have hY : 0 < Y := by unfold Y;positivity
  have he : Y^4 = x := Real.rpow_inv_natCast_pow hx.le (by decide)
  let R := grow K ^ r
  let V := (K:ℝ) ^ r
  have hr' : 9 ≤ R := (show 9 ≤ grow K by linarith [hf.hw]).trans
      (le_self_pow₀ (by linarith [hf.hw]) (by omega))
  have hR : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hV : R^100000 = V := by
    unfold R V
    rw [←pow_mul,mul_comm r,pow_mul,grow_pow]
  have hv := vpos_aux hp hV
  rw [←he]
  rcases le_total Y (V*R^3) with hy|hy
  · have h := hf.mid hRH hr hY hy
    rw [div_pow,one_pow,←div_eq_mul_one_div] at h
    exact h.trans (from_mid hY hR hV hy)
  apply (rem_trivial hf.hK hf.hq r (by positivity)).trans
  calc
    _ ≤ R*V := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [hf.hw] : 3 ≤ grow K) _)
        (pow_le_pow_left₀ (by positivity) hf.hM _) (by positivity) (pow_nonneg (by linarith [hf.hw]) _)
    _ ≤ V*R^3/R := by
      rw [le_div_iff₀ hp,show R*V*R = V*R^2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) hv.le
    _ ≤ ((V*R^3)^4)^ds / Real.sqrt R := from_mid (by positivity) hR hV le_rfl
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) hy _) ds_pos.le)
      (by positivity)

theorem deterministic (hRH : RiemannHypothesis) (k : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ x : ℝ, 0 ≤ x →
      |∑ n ∈ ps K r, pw K k r n * ((⌊x/n⌋₊:ℝ) - x/n)| ≤
       x^((0.249999:ℝ)) / Real.sqrt (grow K ^ r) := by
  filter_upwards [raw_event hRH k] with K hK
  exact fun r hr x hx => rem_det hRH hK hr hx

end Shape
end
end PartDet

section PartLadder
/- Weighted exposure of a tuple of sets. The letters already exposed cost
nothing. Fresh letters cost one factor of a prescribed weight. -/
noncomputable section
namespace Shape
open Finset
open scoped Classical

variable {E : Type} [Fintype E] [DecidableEq E] {P : Finset (Finset E)} {k : ℕ}
variable {b : E → ℝ} {c : Finset E → ℝ} {A : ℝ}

def touched {t : ℕ} (f : Fin t → ↥P) : Finset E :=
  univ.biUnion fun i => (f i).val

lemma touched_cons {t : ℕ} (e : ↥P) (f : Fin t → ↥P) :
    touched (P:=P) (Fin.cons e f) = e.val ∪ touched f := by
  ext x
  simp only [touched,mem_biUnion,mem_univ,true_and,mem_union]
  exact (Fin.exists_fin_succ ..).trans (by simp)

def expose (b : E → ℝ) (c : Finset E → ℝ) (P : Finset (Finset E)) (S : Finset E) :=
  ∑ J ∈ P, |c J| * ∏ e ∈ J \ S, b e

lemma tuple_bound (k : ℕ) (hb : ∀ i, 0 ≤ b i)
    (hk : ∀ e ∈ P, e.card ≤ k)
    (t : ℕ) (S : Finset E) (hA : 0 ≤ A)
    (he : ∀ T : Finset E, T.card ≤ S.card + t*k → expose b c P T ≤ A) :
    ∑ f : Fin t → ↥P, (∏ i, |c (f i).val|) * (∏ e ∈ touched f \ S, b e) ≤ A^t := by
  induction t generalizing S with
  | zero => simp [touched]
  | succ t ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => ↥P)),Fintype.sum_prod_type,pow_succ']
    have hE := he S (by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_right hE (pow_nonneg hA t))
    rw [expose,sum_subtype P (fun _ => Iff.rfl) (fun J => |c J| * ∏ i ∈ J \ S, b i),sum_mul]
    refine sum_le_sum fun e _ => ?_
    let T := S ∪ e.val
    have hT : T.card ≤ S.card + k := (card_union_le ..).trans (by gcongr;exact hk e.val e.prop)
    have hE' : ∀ U : Finset E, U.card ≤ T.card + t*k → expose b c P U ≤ A := by
      intro U hU
      apply he
      rw [Nat.succ_mul]
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih T hE')
      (mul_nonneg (abs_nonneg _) (prod_nonneg fun i _ => hb i)))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun f _ => ?_)
    have eq : (e.val ∪ touched f) \ S = (e.val \ S) ∪ (touched f \ T) := by
      ext i; simp [T]; tauto
    have dis : Disjoint (e.val \ S) (touched f \ T) := by
      rw [disjoint_left]
      exact fun i hi hj => (mem_sdiff.mp hj).2 (mem_union_right _ (mem_sdiff.mp hi).1)
    change (∏ i, |c ((Fin.cons e f : Fin (t+1) → ↥P) i).val|) * (∏ i ∈ touched (P:=P) (Fin.cons e f) \ S, b i) = _
    rw [touched_cons,eq,prod_union dis,Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ];ring

end Shape
end
end PartLadder

section PartSparseTail
/- The moment expansion and the cardinality argument are adapted from
BH04.Moment by @kyndexx (be9ab8b43). The exposure bound allows a sparse
family of coefficients, including products in a short interval. -/
noncomputable section
namespace Shape
open Finset BH04 Quarter
open scoped Classical

variable {E : Type} [Fintype E] [DecidableEq E] {q b : E → ℝ} {k m : ℕ} {A S : ℝ}

def chaos (q : E → ℝ) (k : ℕ) (c : Finset E → ℝ) (ω : E → Bool) :=
  ∑ J ∈ univ.powersetCard k, c J * ∏ e ∈ J, etaE q e ω

theorem sparse_moment (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hS : 1 ≤ S) (hf : ∀ e, q e ≤ S^2 * b e)
    (c : Finset E → ℝ) (hA : 0 ≤ A)
    (he : ∀ T : Finset E, T.card ≤ 2*m*k → expose b c (univ.powersetCard k) T ≤ A) :
    probE q (fun ω => (chaos q k c ω) ^ (2*m)) ≤ (S^k * A) ^ (2*m) := by
  unfold chaos
  let P := (Finset.univ : Finset E).powersetCard k
  have hexpand : ∀ ω, (∑ J ∈ P, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m) =
      ∑ tuple : Fin (2 * m) → P,
        (∏ i : Fin (2 * m), c (tuple i).val) *
        (∏ e : E, etaE q e ω ^ ((Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card)) := by
    intro ω
    rw [Finset.sum_pow']
    have hbij : ∑ tuple ∈ (Finset.univ : Finset (Fin (2 * m) → Finset E)).filter
          (fun t => ∀ i, t i ∈ P), ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) =
        ∑ tuple : Fin (2 * m) → P,
          ∏ i : Fin (2 * m), (c (tuple i).val * ∏ e ∈ (tuple i).val, etaE q e ω) := by
      refine Finset.sum_bij (fun t ht i => ⟨t i, (Finset.mem_filter.mp ht).2 i⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
        (fun t _ => ⟨fun i => (t i).val, by simp [(fun i => (t i).prop)], by funext i; rfl⟩)
        (fun _ _ => rfl)
    rw [show ∑ tuple ∈ Fintype.piFinset (fun _ : Fin (2 * m) => P),
        ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) =
        ∑ tuple ∈ (Finset.univ : Finset (Fin (2 * m) → Finset E)).filter
          (fun t => ∀ i, t i ∈ P), ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) by
      congr 1; ext t; simp [Fintype.mem_piFinset]]
    rw [hbij]
    refine Finset.sum_congr rfl fun tuple _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    trans ∏ i : Fin (2 * m), ∏ e : E, if e ∈ (tuple i).val then etaE q e ω else 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter]
      congr 1; ext e; simp
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [show probE q (fun ω => (∑ J ∈ P, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m)) =
      ∑ tuple : Fin (2 * m) → P,
        (∏ i : Fin (2 * m), c (tuple i).val) *
        probE q (fun ω => ∏ e : E, etaE q e ω ^
          ((Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card)) by
    simp only [hexpand, probE_sum, probE_const_mul]]
  let mult (tuple : Fin (2 * m) → P) (e : E) : ℕ :=
    (Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card
  let supp (tuple : Fin (2 * m) → P) : Finset E :=
    Finset.univ.filter fun e => 2 ≤ mult tuple e

  have hpos := zero_le_one.trans hS
  have ht := tuple_bound (P:=P) k hb (fun _ h => (mem_powersetCard.mp h).2.le)
    (2*m) ∅ hA (by simpa using he)
  simp only [sdiff_empty] at ht
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun tuple _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul,abs_prod,mul_left_comm ((S^k)^(2*m))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (probE_eta_pow_bound hq (mult tuple)).trans ?_
  split
  · exact mul_nonneg (by positivity) (prod_nonneg (fun e _ => hb e))
  · rename_i hno1
    have hsum_mult : ∑ e : E, mult tuple e = 2 * m * k := by
      have : ∑ e : E, mult tuple e = ∑ i : Fin (2 * m), (tuple i).val.card := by
        simp only [mult, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext e; simp
      rw [this]
      have hcardJ : ∀ i : Fin (2 * m), (tuple i).val.card = k :=
        fun i => (Finset.mem_powersetCard.mp (tuple i).prop).2
      simp [hcardJ]
    have hhigh : (supp tuple).card ≤ m * k := by
      have h2le : 2 * (supp tuple).card ≤ ∑ e ∈ supp tuple, mult tuple e := by
        calc 2 * (supp tuple).card = ∑ _e ∈ supp tuple, 2 := by simp [mul_comm]
          _ ≤ ∑ e ∈ supp tuple, mult tuple e :=
            Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
      have hle_tot : ∑ e ∈ supp tuple, mult tuple e ≤ ∑ e : E, mult tuple e :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2mk : 2 * m * k = 2 * (m * k) := by ring
      omega

    have hu : supp tuple = touched tuple := by
      ext e
      simp only [touched,supp,mem_biUnion,mem_filter,mem_univ,true_and]
      have hmem : 0 < mult tuple e ↔ ∃ i, e ∈ (tuple i).val := by
        simp [mult,card_pos,Finset.Nonempty]
      rw [←hmem]
      have hn : mult tuple e ≠ 1 := fun h => hno1 ⟨e,h⟩
      omega
    rw [←hu]
    apply (prod_le_prod₀ (s:=supp tuple) (fun i _ => (hq i).1) (fun i _ => hf i)).trans
    rw [prod_mul_distrib,prod_const]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hb i)
    rw [←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ hS (by nlinarith)

theorem sparse_tail (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hS : 1 ≤ S) (hf : ∀ e, q e ≤ S^2 * b e)
    (c : Finset E → ℝ) (hA : 0 ≤ A)
    (he : ∀ T : Finset E, T.card ≤ 2*m*k → expose b c (univ.powersetCard k) T ≤ A)
    {t : ℝ} (ht : 0 < t) :
    probE q (fun ω => if t ≤ |chaos q k c ω| then 1 else 0) ≤ (S^k*A/t)^(2*m) :=
  even_tail hq ht m (sparse_moment hq hb hS hf c hA he)

end Shape
end
end PartSparseTail

section PartCluster
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical

variable {K k l m : ℕ} {R δ B : ℝ} {c : Finset (BlkIdx K) → ℝ}
def subprod {K : ℕ} (T J : Finset (BlkIdx K)) := raw K (J \ T)
def active (c : Finset (BlkIdx K) → ℝ) (l : ℕ) :=
  (univ.powersetCard l).filter fun J => c J ≠ 0

def Cluster (c : Finset (BlkIdx K) → ℝ) (l : ℕ) (δ : ℝ) : Prop :=
  ∀ i ∈ active c l, ∀ j ∈ active c l,
    (raw K i:ℝ) - raw K j ≤ δ * raw K i

def cell (c : Finset (BlkIdx K) → ℝ) (l : ℕ) (T U : Finset (BlkIdx K)) :=
  (active c l).filter fun J => T ∩ J = U

lemma raw_pos (hK : minK ≤ (K:ℝ)) (i : Finset (BlkIdx K)) : (0:ℝ) < raw K i := by
  rw [raw,Nat.cast_prod]
  exact prod_pos fun e _ => by exact_mod_cast mpos_nat hK e
where
  mpos_nat (hK : minK ≤ (K:ℝ)) (e : BlkIdx K) : 0 < mBlk K e :=
    lt_of_lt_of_le (lt_of_lt_of_le (by decide) (N_ge hK)) (m_range e).1

lemma raw_hi (i : Finset (BlkIdx K)) :
    (raw K i:ℝ) ≤ (9*((K^2:ℕ):ℝ))^i.card := by
  rw [raw,Nat.cast_prod,←prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun e _ => by exact_mod_cast (m_range e).2

lemma cell_aux {T U i : Finset (BlkIdx K)} (hi : i ∈ cell c l T U) :
    (i \ T).card = l-U.card ∧ i = (i \ T) ∪ U ∧
    (raw K i:ℝ) = subprod T i * (raw K U:ℝ) := by
  obtain ⟨ha,he⟩ := mem_filter.mp hi
  have hc := (mem_powersetCard.mp (mem_filter.mp ha).1).2
  have hd : Disjoint (i \ T) U := by
    rw [←he,disjoint_left]; exact fun i hi hi' => (mem_sdiff.mp hi).2 (mem_inter.mp hi').1
  have hu : i = (i \ T) ∪ U := by rw [←he]; ext e; simp;tauto
  exact ⟨by rw [card_sdiff,hc,he],hu,by
    unfold subprod raw
    rw [←Nat.cast_mul,←prod_union hd,←hu]⟩

lemma cell_card (hK : minK ≤ (K:ℝ)) (hδ : 0 ≤ δ) (hc : Cluster c l δ)
    (T U : Finset (BlkIdx K)) :
    ((cell c l T U).card:ℝ) ≤ 1 + δ * (9*((K^2:ℕ):ℝ))^(l-U.card) := by
  refine card_span (m:=subprod T) ?_ (by positivity) ?_
  · intro i hi j hj he
    exact (cell_aux hi).2.1.trans ((congrArg (· ∪ U) (prod_inj hK he)).trans
      (cell_aux hj).2.1.symm)
  · intro i hi j hj
    have hh := hc i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    rw [(cell_aux hi).2.2,(cell_aux hj).2.2,←sub_mul,←mul_assoc] at hh
    apply (le_of_mul_le_mul_right hh (raw_pos hK U)).trans
    exact mul_le_mul_of_nonneg_left ((raw_hi _).trans_eq (by rw [(cell_aux hi).1])) hδ

private lemma cell_scale (hR : 1 ≤ R) {N : ℝ} (hn : R ≤ N) (hd : 0 ≤ δ)
    (he : δ * R^l ≤ 1) {d : ℕ} (h : d ≤ l) :
    (1 + δ * N^d) * (R/N)^d ≤ 2 := by
  have hp : 0 < N := by linarith
  have hr : 0 < R := by linarith
  rw [add_mul,one_mul,mul_assoc,←mul_pow,mul_div_cancel₀ _ hp.ne']
  have h1 : (R/N)^d ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hp).mpr hn)
  have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR h) hd).trans he
  linarith

lemma cell_cost (hK : minK ≤ (K:ℝ)) (hδ : 0 ≤ δ) (hc : Cluster c l δ)
    (hR : 1 ≤ R) (hN : R ≤ 9*((K^2:ℕ):ℝ)) (he : δ * R^l ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i ∈ active c l, |c i| ≤ B) (T U : Finset (BlkIdx K)) :
    (∑ J ∈ cell c l T U, |c J| * ∏ _i ∈ J \ T, R/(9*((K^2:ℕ):ℝ))) ≤ 2*B := by
  have hr : 0 ≤ R := by linarith
  calc
    _ ≤ ∑ _J ∈ cell c l T U, B * (R/(9*((K^2:ℕ):ℝ)))^(l-U.card) := by
      refine sum_le_sum fun J hJ => ?_
      rw [prod_const,(cell_aux hJ).1]
      exact mul_le_mul_of_nonneg_right (hb _ (mem_filter.mp hJ).1) (by positivity)
    _ = ((cell c l T U).card:ℝ) * (R/(9*((K^2:ℕ):ℝ)))^(l-U.card) * B := by
      rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (cell_card hK hδ hc T U) (by positivity)).trans
      (cell_scale hR hN hδ he (Nat.sub_le l _))) hB

lemma expose_cluster (hK : minK ≤ (K:ℝ)) (hδ : 0 ≤ δ) (hc : Cluster c l δ)
    (hR : 1 ≤ R) (hN : R ≤ 9*((K^2:ℕ):ℝ)) (he : δ * R^l ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i ∈ active c l, |c i| ≤ B)
    (T : Finset (BlkIdx K)) (ht : T.card ≤ 2*m*l) :
    expose (fun _ => R/(9*((K^2:ℕ):ℝ))) c (univ.powersetCard l) T ≤ 2^(2*m*l)*(2*B) := by
  have hh : ∀ i ∈ active c l, T ∩ i ∈ T.powerset :=
    fun _ _ => mem_powerset.mpr (inter_subset_left ..)
  rw [expose,←sum_filter_of_ne (p:=fun J => c J ≠ 0)
    (fun J _ h => fun hj => h (by rw [hj,abs_zero,zero_mul]))]
  change (∑ J ∈ active c l, _) ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=fun i => T ∩ i) hh]
  refine (sum_le_sum (s:=T.powerset) (fun U _ => cell_cost hK hδ hc hR hN he hB hb T U)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (by positivity)

end Shape
end
end PartCluster

section PartBudget
noncomputable section
namespace Shape
open Finset Quarter BH04 Filter
open scoped Classical
variable {K k m l r : ℕ} {V : ℝ}

abbrev base (K : ℕ) := ((K^2:ℕ):ℝ)
def cap (K : ℕ) := 9*K^2
abbrev cost (K l : ℕ) := (1 / (cap K:ℝ)^8)^l

lemma cap_cast (K : ℕ) : (cap K:ℝ) = 9 * base K := by
  rw [cap,Nat.cast_mul,Nat.cast_ofNat]
lemma cap_lb (hK : minK ≤ (K:ℝ)) : 100 ≤ (cap K:ℝ) := by
  rw [cap_cast]
  have h : 100 ≤ base K := by exact_mod_cast N_ge hK
  linarith

structure Budget (K k m : ℕ) (V : ℝ) : Prop extends Raw K k where
  hm : 1 ≤ m
  hv : 2 ≤ V
  huge : (cap K:ℝ)^8 ≤ V^(2*m)
  h1 : 2^(2*m+1) * Real.sqrt (72*((k+1:ℕ):ℝ)) ≤ V
  h2 : Real.sqrt (6 * Real.exp 1 * (Real.exp 1 * (m:ℝ))^2 * 3) ≤ V

lemma sample_budget (hRH : RiemannHypothesis) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, ∀ᶠ K : ℕ in atTop, Budget K k m ((base K)^η) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (8/η)
  have hp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hN : Tendsto base atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hv : Tendsto (fun K => (base K)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hN
  refine ⟨m,?_⟩
  filter_upwards [raw_event hRH k,hv.eventually (eventually_ge_atTop 2),
    hv.eventually (eventually_ge_atTop (2^(2*m+1) * Real.sqrt (72*((k+1:ℕ):ℝ)))),
    hv.eventually (eventually_ge_atTop (Real.sqrt (6*Real.exp 1*(Real.exp 1 * (m:ℝ))^2*3)))]
    with K hK he h1 h2
  have hn : 100 ≤ base K := by exact_mod_cast N_ge hK.hK
  refine ⟨hK, by exact_mod_cast hp, he,?_,h1,h2⟩
  calc
    _ = (9 * base K)^8 := by rw [cap_cast]
    _ ≤ (base K * base K)^8 := by gcongr;linarith
    _ = base K ^ (16:ℝ) := by
      rw [←sq,←pow_mul,show (16:ℝ) = ((2*8:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    _ ≤ _ := by
      rw [←Real.rpow_natCast _ (2*m),←Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith [(div_lt_iff₀ hη).mp hm]

lemma Budget.vpos (h : Budget K k m V) : 0 < V := by linarith [h.hv]
lemma Budget.big (h : Budget K k m V) : 100 ≤ (cap K:ℝ) := cap_lb h.hK

lemma Budget.buy (h : Budget K k m V) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (l : ℕ) (he : s * V^l ≤ t) :
    (s/t)^(2*m) ≤ cost K l := by
  have hp := h.vpos
  have hx : (0:ℝ) < cap K := by linarith [h.big]
  calc
    _ ≤ (1/V^l)^(2*m) := pow_le_pow_left₀ (by positivity)
      ((div_le_div_iff₀ ht (by positivity)).mpr (by rw [one_mul];exact he)) _
    _ = (1/V^(2*m))^l := by rw [div_pow,div_pow,one_pow,one_pow,←pow_mul,←pow_mul,mul_comm l]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_one (by positivity) h.huge) _

lemma grid_cost {s : ℕ} (hK : minK ≤ (K:ℝ)) (hl : 1 ≤ l)
    (hs : (s:ℝ) ≤ 4 * ((cap K:ℝ)^4)^l) : (s:ℝ) * cost K l ≤ (1/100:ℝ)^l := by
  have hh := cap_lb hK
  have hp : (0:ℝ) < cap K := by linarith
  have h' : (s:ℝ) ≤ (4*(cap K:ℝ)^4)^l := by
    rw [mul_pow]; exact hs.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by omega)) (by positivity))
  apply (mul_le_mul_of_nonneg_right h' (show 0 ≤ cost K l by unfold cost; positivity)).trans
  rw [cost,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have he : 400 ≤ (cap K:ℝ)^4 := calc
    _ ≤ 100^4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hh _
  rw [show (8:ℕ)=4+4 by decide,pow_add]
  field_simp;linarith

end Shape
end
end PartBudget
