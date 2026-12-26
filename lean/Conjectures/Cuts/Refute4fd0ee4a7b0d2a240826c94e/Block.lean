import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Prime

/- The indexing conventions and the initial elementary large-parameter bounds
are adapted from BH04.RHBlock by @kyndexx (be9ab8b43). Here every added
integer carries a distinguishable prime marker, even in arbitrary products. -/

noncomputable section
namespace Quarter
open Complex Finset
open scoped Classical

def minK : ℝ := max (Real.exp 20000) (10 * pConst)

def L1Blk (K : ℕ) := 3 * K^2
def U1Blk (K : ℕ) := 2 * L1Blk K
def QaSet (_K : ℕ) : Finset ℕ := {3}
def QbSet (K : ℕ) := band (K^2)
def Q1Set (K : ℕ) := band (L1Blk K)

/-- Index type for a single balanced RH block. -/
abbrev BlkIdx (K : ℕ) : Type := ↥(QaSet K ×ˢ QbSet K) ⊕ ↥(Q1Set K)

/-- Element integer `m e`: `a * b` for added semiprimes, `p` for removed primes. -/
def mBlk (K : ℕ) : BlkIdx K → ℕ
  | Sum.inl ab => ab.1.1 * ab.1.2
  | Sum.inr p => p.1

/-- Element sign `sgn e`: `+1` for added semiprimes, `-1` for removed primes. -/
def sgnBlk (K : ℕ) : BlkIdx K → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

/-- Target count `M = ⌊(k + 1) * N^(1/2) / log N⌋₊`. -/
def MBlk (K k : ℕ) : ℕ :=
  ⌊((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/2) / Real.log ((K ^ 2 : ℕ) : ℝ)⌋₊

def pick (M n p : ℕ) : ℝ := (M:ℝ) / n * pweight n p

def qBlk (K k : ℕ) : BlkIdx K → ℝ
  | Sum.inl ab => pick (MBlk K k) (K^2) ab.1.2
  | Sum.inr p => pick (MBlk K k) (L1Blk K) p.1

/-- Linear expectation of `∑_e sgn_e m_e^{-s}` over the block. -/
def E1Sum (K k : ℕ) (s : ℂ) : ℂ :=
  ∑ e : BlkIdx K, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)

private lemma ten_pow_four_le_exp_ten : (10 : ℝ) ^ 4 ≤ Real.exp 10 := by
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (10 : ℝ) ^ 4 ≤ (2.7 : ℝ) ^ 10 := by norm_num
    _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h27 10
    _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num

private lemma ten_pow_80_le_exp_20000 : (10 : ℝ) ^ 80 ≤ Real.exp 20000 := by
  calc (10 : ℝ) ^ 80 = ((10 : ℝ) ^ 4) ^ 20 := by rw [← pow_mul]
    _ ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by positivity) ten_pow_four_le_exp_ten 20
    _ = Real.exp 200 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp 20000 := Real.exp_le_exp.mpr (by norm_num)

lemma log_pow_le_rpow {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    (Real.log x) ^ k ≤ ((k : ℝ) / α) ^ k * x ^ α := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x = ((k : ℝ) / α) * Real.log (x ^ (α / (k : ℝ))) := by
    rw [Real.log_rpow hx0]; field_simp
  have h2 : Real.log (x ^ (α / (k : ℝ))) ≤ x ^ (α / (k : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (α / (k : ℝ)))]
  have h3 : Real.log x ≤ ((k : ℝ) / α) * x ^ (α / (k : ℝ)) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc (Real.log x) ^ k ≤ (((k : ℝ) / α) * x ^ (α / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg hx) h3 k
    _ = ((k : ℝ) / α) ^ k * (x ^ (α / (k : ℝ))) ^ k := mul_pow _ _ _
    _ = ((k : ℝ) / α) ^ k * x ^ α := by
        congr 1; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hx0.le]; congr 1; field_simp

structure ABoxProps (K : ℕ) : Prop where
  hK_ge : (10000 : ℝ) ≤ (K : ℝ)
  hK_pos : (0 : ℝ) < (K : ℝ)
  hK_80 : 10 ^ 80 ≤ K
  hK_10k : 10000 ≤ K
  hN_exp : Real.exp 40000 ≤ ((K ^ 2 : ℕ) : ℝ)
  hN_pos : (0 : ℝ) < ((K ^ 2 : ℕ) : ℝ)
  hN_ge1 : (1 : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ)
  hN_eq : ((K ^ 2 : ℕ) : ℝ) = (K : ℝ) ^ 2
  hlogN : (40000 : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ)
  hL1_ge_N : ((K ^ 2 : ℕ) : ℝ) ≤ (L1Blk K : ℝ)
  hU1_hi : (U1Blk K : ℝ) ≤ 9 * ((K ^ 2 : ℕ) : ℝ)
  hC : 10*pConst ≤ (K:ℝ)

lemma aBox_bounds {K : ℕ} (hK0 : minK ≤ (K : ℝ)) : ABoxProps K := by
  obtain ⟨hK,hC⟩ := max_le_iff.mp hK0
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hK
  have hK_80R : (10 : ℝ) ^ 80 ≤ (K : ℝ) := ten_pow_80_le_exp_20000.trans hK
  have hK_80 : 10 ^ 80 ≤ K := by exact_mod_cast hK_80R
  have hK_ge : (10000 : ℝ) ≤ (K : ℝ) := (by linarith [Real.add_one_le_exp (20000 : ℝ)] : (10000:ℝ) ≤ Real.exp 20000).trans hK
  have hK_10k : 10000 ≤ K := by exact_mod_cast hK_ge
  have hN_eq : N = (K : ℝ) ^ 2 := by dsimp only [N]; push_cast; ring
  have hN_exp : Real.exp 40000 ≤ N := by
    rw [hN_eq]
    calc Real.exp 40000 = (Real.exp 20000) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hK 2
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN_exp
  have hN_ge1 : 1 ≤ N := by linarith [hN_exp, Real.add_one_le_exp (40000 : ℝ)]
  have hlogN : 40000 ≤ Real.log N :=
    (show (40000 : ℝ) = Real.log (Real.exp 40000) from (Real.log_exp 40000).symm).trans_le
      (Real.log_le_log (Real.exp_pos _) hN_exp)
  refine ⟨hK_ge,hK_pos,hK_80,hK_10k,hN_exp,hN_pos,hN_ge1,hN_eq,hlogN,?_,?_,hC⟩ <;>
    simp only [U1Blk,L1Blk,Nat.cast_mul,Nat.cast_ofNat] <;> linarith

variable {K : ℕ}

lemma N_ge (hK : minK ≤ (K:ℝ)) : 100 ≤ K^2 := by
  nlinarith [(aBox_bounds hK).hK_10k]

lemma N_half (K : ℕ) : ((K^2:ℕ):ℝ)^((1:ℝ)/2) = K := by
  rw [←Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq (by positivity)]

lemma three (ab : ↥(QaSet K ×ˢ QbSet K)) : ab.val.1 = 3 :=
  mem_singleton.mp (mem_product.mp ab.2).1

def mark (K : ℕ) : BlkIdx K → ℕ
  | Sum.inl ab => ab.val.2
  | Sum.inr p => p.val

lemma mark_prime (e : BlkIdx K) : (mark K e).Prime := by
  cases e with
  | inl ab => exact (mem_filter.mp (mem_product.mp ab.2).2).2
  | inr p => exact (mem_filter.mp p.2).2

lemma mark_lo (e : BlkIdx K) : K^2 ≤ mark K e := by
  cases e with
  | inl ab => exact (mem_Ico.mp (mem_filter.mp (mem_product.mp ab.2).2).1).1
  | inr p =>
    exact le_trans (show K^2 ≤ 3*K^2 by omega) (mem_Ico.mp (mem_filter.mp p.2).1).1

lemma mark_inj : Function.Injective (mark K) := by
  rintro (a|p) (b|q) h
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext ((three a).trans (three b).symm) h))
  · have ha := (mem_Ico.mp (mem_filter.mp (mem_product.mp a.2).2).1).2
    have hq : 3*K^2 ≤ q.val := (mem_Ico.mp (mem_filter.mp q.2).1).1
    change a.val.2 = q.val at h
    omega
  · have hb := (mem_Ico.mp (mem_filter.mp (mem_product.mp b.2).2).1).2
    have hp : 3*K^2 ≤ p.val := (mem_Ico.mp (mem_filter.mp p.2).1).1
    change p.val = b.val.2 at h
    omega
  · exact congrArg Sum.inr (Subtype.ext h)

lemma mark_dvd (hK : minK ≤ (K:ℝ)) (e f : BlkIdx K) :
    mark K e ∣ mBlk K f ↔ e = f := by
  have h : mark K e ∣ mark K f ↔ e = f := by
    refine ⟨fun hd => mark_inj (((mark_prime f).eq_one_or_self_of_dvd _ hd).resolve_left
      (mark_prime e).ne_one),by rintro rfl; exact dvd_refl _⟩
  cases f with
  | inl ab =>
    have hn : ¬ mark K e ∣ 3 :=
      Nat.not_dvd_of_pos_of_lt (by norm_num) (lt_of_lt_of_le (by norm_num : 3 < 100)
        ((N_ge hK).trans (mark_lo e)))
    rw [mBlk, three, (mark_prime e).dvd_mul,or_iff_right hn]
    exact h
  | inr => exact h

lemma m_range (e : BlkIdx K) : K^2 ≤ mBlk K e ∧ mBlk K e ≤ 9*K^2 := by
  cases e with
  | inl ab =>
    have ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp (mem_product.mp ab.2).2).1
    rw [mBlk, three]
    omega
  | inr p =>
    have h : 3*K^2 ≤ p.val ∧ p.val < 2*(3*K^2) := mem_Ico.mp (mem_filter.mp p.2).1
    rw [mBlk]; omega

lemma blk_basic_bounds {K : ℕ} (hK : minK ≤ (K : ℝ)) :
    (∀ e : BlkIdx K, ((K ^ 2 : ℕ) : ℝ) ≤ (mBlk K e : ℝ) ∧ (mBlk K e : ℝ) ≤ 9 * ((K ^ 2 : ℕ) : ℝ)) ∧
    (∀ e : BlkIdx K, |sgnBlk K e| = 1) ∧
    Function.Injective (mBlk K) := by
  refine ⟨fun e => by exact_mod_cast m_range e, fun e => ?_, ?_⟩
  · cases e <;> simp [sgnBlk]
  · intro e f h
    exact (mark_dvd hK e f).mp (h ▸ (mark_dvd hK e e).mpr rfl)

lemma prod_inj (hK : minK ≤ (K:ℝ)) :
    Function.Injective (fun J : Finset (BlkIdx K) => ∏ e ∈ J, mBlk K e) := by
  have h (e : BlkIdx K) (J : Finset (BlkIdx K)) :
      mark K e ∣ ∏ f ∈ J, mBlk K f ↔ e ∈ J := by
    simp [(mark_prime e).prime.dvd_finsetProd_iff, mark_dvd hK]
  intro J I he
  ext e
  rw [←h,←h]
  exact Iff.of_eq (congrArg (fun x => mark K e ∣ x) he)

lemma sumAB {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ ab : ↥(QaSet K ×ˢ QbSet K), f ab.val.2) = ∑ p ∈ band (K^2), f p := by
  rw [←sum_subtype _ (fun x => Iff.rfl) (fun x : ℕ × ℕ => f x.2), sum_product]
  simp [QaSet, QbSet]

lemma sumC {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ p : ↥(Q1Set K), f p.val) = ∑ p ∈ band (L1Blk K), f p :=
  (sum_subtype _ (fun _ => Iff.rfl) f).symm
end Quarter
