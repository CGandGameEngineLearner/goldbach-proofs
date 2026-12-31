import Conjectures.TriangleLogSaving.Gr06.Match
import Conjectures.TriangleLogSaving.Gr06.Avoid
import Conjectures.TriangleLogSaving.Gr05.Defs

-- Uses our GR05 root scale.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open EngineV Crown

def stepFee (i : Fin 7) (e : Bool) : ℕ :=
  if i.val < 4 then (if e then 14 else 6) else 39
def taxRate (a r : ℝ) (i : Fin 7) (e : Bool) := a^2/r^(stepFee i e)

private lemma roomPair (P K : ℝ) (hp : 0 < P) (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ root N ∧
     4*(1000*sqrt N)*root N^674*P < K*N := by
  have hl : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_rpow_atTop (337:ℕ) (by norm_num : (0:ℝ)<1/2)).bound
    (by positivity : (0:ℝ) < K/(8000*P))
  filter_upwards [hl.eventually_ge_atTop 1, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually h] with N hL hN hb
  have hn : 0 < (N:ℝ) := by positivity
  have hlog : 1 ≤ log N := hL
  have hsq : root N^2 = log N := sq_sqrt (by linarith)
  refine ⟨Real.le_sqrt_of_sq_le (by simpa using hL),?_⟩
  rw [rpow_natCast, ← sqrt_eq_rpow,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hlog) _),
    Real.norm_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hb
  rw [show 674 = 2*337 by decide,pow_mul,hsq]
  have hh := mul_le_mul_of_nonneg_right hb (sqrt_nonneg (N:ℝ))
  rw [mul_assoc K, Real.mul_self_sqrt hn.le] at hh
  generalize (log (N:ℝ))^337 = w at hh ⊢
  linarith only [hh,mul_pos hk hn]

private lemma huge (a R P L H : ℝ) (i j : ℕ) (hr : 1 ≤ R) (hp : 0 < P)
    (h : H*R^(i+j*7*2)*P < a/2*((a^2/32)^7)^2*(P*L)) :
    H < (a/R^i)/2 * L * ((a^2/R^j/32)^7)^2 := by
  have rp : 0 < R := zero_lt_one.trans_le hr
  rw [pow_add,pow_mul,pow_mul] at h
  have hb : 0 < R^i := by positivity
  have hc : 0 < R^j := by positivity
  generalize R^i = b at hb h ⊢
  generalize R^j = c at hc h ⊢
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (b*(c^7)^2)*P by positivity)
  rw [← mul_assoc]
  refine h.trans_eq ?_
  field_simp

private lemma recover (a R L : ℝ) (hr : 0 < R) (i : Fin 7) :
    a^4/(32*32*16)*L =
    taxRate a R i false /32 * (taxRate a R i true /32 * L) /16 *
      R^(if i.val < 4 then 20 else 78) := by
  have he : (if i.val < 4 then 20 else 78) = stepFee i false + stepFee i true := by
    unfold stepFee
    split <;> rfl
  rw [he,pow_add]
  unfold taxRate
  field_simp

theorem pairing (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M) (a : ℝ) (hp : 0 < a) (ha1 : a ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    let R := root N
    ∀ (S : Finset ℕ) (F : Fin 7 → ℕ → Finset ℕ) (B : Fin 7 → Finset ℕ) (D : Finset ℤ),
    S ⊆ cells T M → (a/R^128)/2 * (cells T M).card ≤ (S.card:ℝ) →
    D.card ≤ 8 → (∀ t ∈ D, |t| ≤ N) →
    (∀ i, ∀ x ∈ S, F i x ⊆ B i) →
    (∀ i, ∀ x ∈ S, taxRate a R i false /32 * (B i).card ≤ ((F i x).card:ℝ) ∧
      taxRate a R i true /32 * (cells T M).card ≤ ((F i x).card:ℝ)) →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (∀ t ∈ D, ∀ u ∈ D, ((y:ℤ)-x) ∣ t-u → t=u) ∧
    ∀ i : Fin 7, c*N ≤ ((F i x ∩ F i y).card:ℝ) * R^(if i.val < 4 then 20 else 78) := by
  let P : ℝ := A*(2*M:ℝ)
  let K := a/2*((a^2/32)^7)^2
  have pP : 0 < P := by unfold P; positivity
  have pK : 0 < K := by unfold K; positivity
  refine ⟨a^4/(32*32*16)/P, by positivity, ?_⟩
  have ht : Tendsto (fun t : ℕ => A*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t ha) tendsto_id
  filter_upwards [ht.eventually (roomPair P K pP pK), eventually_ge_atTop M] with T h hT
  intro N R S F B D hs
  change 1 ≤ R ∧ 4*(1000*sqrt N)*R^674*P < K*N at h
  clear_value R
  rw [show 674 = 128+39*7*2 by decide] at h
  generalize (128:ℕ) = j at h ⊢
  generalize hlower : (39:ℕ) = l at h
  obtain ⟨hr,hh0⟩ := h
  intro hsize hd hu hsub hpair
  have rp : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨hc,_,htm⟩ := cells_size T M hm hT
  let L : ℝ := (cells T M).card
  have pl : 0 < L := by unfold L; exact_mod_cast hc
  have hn : (N:ℝ) ≤ P*L := by
    unfold N P L
    rw [mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast htm) (by positivity)
  let d := fun i => taxRate a R i false /32
  let q := fun i => taxRate a R i true /32 * L
  have pd (i) : 0 < d i ∧ d i ≤ 1 := by
    unfold d taxRate
    refine ⟨by positivity, ?_⟩
    have h1 := div_le_self (sq_nonneg a) (one_le_pow₀ (n := stepFee i false) hr)
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 32)).trans
      (h1.trans (pow_le_one₀ hp.le ha1))
  have pq (i) : 0 < q i := mul_pos (div_pos (div_pos (pow_pos hp 2) (pow_pos rp _)) (by norm_num)) pl
  have ps : 0 < (S.card:ℝ) := by
    have aux (r l : ℝ) (j : ℕ) (pr : 0 < r) (pel : 0 < l) : 0 < (a/r^j)/2*l := by positivity
    exact lt_of_lt_of_le (aux R L j rp pl) hsize
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast ps)
  have pb (i) : 0 < (B i).card := by
    have hwi : 0 < ((F i w).card:ℝ) := (pq i).trans_le (hpair i w hw).2
    exact lt_of_lt_of_le (by exact_mod_cast hwi) (card_le_card (hsub i w hw))
  have prod : (a^2/R^39/32)^7 ≤ ∏ i, d i := by
    have hh (i : Fin 7) : a^2/R^39/32 ≤ d i := by
      have hf : stepFee i false ≤ 39 := by unfold stepFee; split <;> decide
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_right₀ hr hf))
        (by norm_num)
    simpa only [prod_const,card_univ,Fintype.card_fin] using Finset.prod_le_prod₀ (s := (univ : Finset (Fin 7))) (f := fun _ => a^2/R^39/32)
      (fun _ _ => by positivity) (fun i _ => hh i)
  have hD : 4*(1000*sqrt N) < S.card * (∏ i, d i)^2 := by
    rw [hlower] at prod
    have hh := hh0.trans_le (mul_le_mul_of_nonneg_left hn pK.le)
    have h0 := huge a R P L (4*(1000*sqrt N)) j l hr pP
      hh
    exact h0.trans_le (mul_le_mul hsize (pow_le_pow_left₀ (by positivity) prod 2)
      (sq_nonneg _) ps.le)
  let bad := fun x y : ℕ => x = y ∨ ∃ t ∈ D, ∃ u ∈ D, t ≠ u ∧ ((y:ℤ)-x) ∣ t-u
  have hTN : T ≤ N := Nat.le_mul_of_pos_left T ha
  obtain ⟨x,hx,y,hy,hb,hxy⟩ := match_many S F B d q bad _ pd pq pb hsub hpair
    (fun x _ => avoid_bound hTN (hm.trans (hT.trans hTN)) D hd hu S hs x) ps hD
  refine ⟨x,hx,y,hy,fun e => hb (.inl e),?_,?_⟩
  · intro t ht u hu hdiv
    exact by_contra fun hne => hb (.inr ⟨t,ht,u,hu,hne,hdiv⟩)
  intro i
  calc
    _ ≤ a^4/(32*32*16)/P*(P*L) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = a^4/(32*32*16)*L := by field_simp
    _ = _ := recover a R L rp i
    _ ≤ _ := mul_le_mul_of_nonneg_right (hxy i) (by positivity)

end PairV
