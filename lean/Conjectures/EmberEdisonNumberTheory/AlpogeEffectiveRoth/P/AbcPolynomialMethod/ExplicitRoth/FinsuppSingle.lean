import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ToAffinePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero

noncomputable section
namespace ExplicitBounds.RothTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def elimInr_59 : Fin n ⊕ Fin (n - 1) → elimInr (arithmeticRoth_2 n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def elimInr_47 (hn : 1 ≤ n) : elimInr (arithmeticRoth_2 n) := ⟨(1, 0), hn⟩

theorem injectiveElimInr_8 : Function.Injective (elimInr_59 (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : elimInr (arithmeticRoth_2 n) => v.1.2) h))
  · exact absurd (congrArg (fun v : elimInr (arithmeticRoth_2 n) => v.1.1) h) (by simp [elimInr_59])
  · exact absurd (congrArg (fun v : elimInr (arithmeticRoth_2 n) => v.1.1) h) (by simp [elimInr_59])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : elimInr (arithmeticRoth_2 n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem elimInrDistinct (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : elimInr_59 s ≠ elimInr_47 hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : elimInr (arithmeticRoth_2 n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : elimInr (arithmeticRoth_2 n) => v.1.2) h
    omega

theorem elimInrEqV_2 (hn : 1 ≤ n) (v : elimInr (arithmeticRoth_2 n)) (hvImpl : v ≠ elimInr_47 hn) : ∃ s,
    elimInr_59 s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl hvImpl
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sumEqSuccPos (hn : 1 ≤ n) (f : elimInr (arithmeticRoth_2 n) → ℝ) :
    ∑ v, f v = f (elimInr_47 hn) + ∑ s, f (elimInr_59 s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (elimInr_47 hn))]
  congr 1
  have h : Finset.univ.erase (elimInr_47 hn) = Finset.univ.image elimInr_59 := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨elimInrEqV_2 hn v, by rintro ⟨s, rfl⟩; exact elimInrDistinct hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => injectiveElimInr_8 hab]

theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype a (fun i (c : ℕ) => c • w i) (fun i => zero_smul ℕ (w i))]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem elimInrIdentity_11 (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) :
    asIdealEqP p ω a = a (elimInr_47 hn) * (ω 1 * natDegreeBound p (elimInr_47 hn)) +
      ∑ s, (a (elimInr_59 s) : ℝ) * (ω (elimInr_59 s).1.1 * natDegreeBound p (elimInr_59 s)) := by
  unfold asIdealEqP
  rw [finsuppEqInl, sumEqSuccPos hn]
  rfl

theorem valueEqZero_526 : arithmeticRoth_32 1 = 0 := by simp [arithmeticRoth_32]

omit [Fact p.Prime] in
theorem elimInrEqPow_4 (hn : 1 ≤ n) : natDegreeBound p (elimInr_47 hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def lamElimInr (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * arithmeticRoth_32 (elimInr_59 s).1.1) * natDegreeBound p (elimInr_59 s)

theorem lamPos_5 {lam : ℝ} (hlam : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < lamElimInr p n lam s := by
  have hx : 0 ≤ arithmeticRoth_32 (elimInr_59 s).1.1 := by unfold arithmeticRoth_32; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (valuePos_16 (p := p) _)

def finsuppEquivFunOnFinite_12 (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (elimInr_59 s)

theorem elimInrIdentity_14 (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) (s : Fin n ⊕ Fin (n - 1)) :
    finsuppEquivFunOnFinite_12 a s = a (elimInr_59 s) := rfl

omit [Fact p.Prime] in
theorem finsuppEqElimInr_3 (hn : 1 ≤ n) (lam : ℝ) (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) :
    Finsupp.weight (lamElimInr p n lam) (finsuppEquivFunOnFinite_12 a) =
      asIdealEqP p 1 a - a (elimInr_47 hn) * natDegreeBound p (elimInr_47 hn) + lam * asIdealEqP p arithmeticRoth_32 a := by
  rw [finsuppEqInl, elimInrIdentity_11 hn 1 a, elimInrIdentity_11 hn arithmeticRoth_32 a]
  simp only
      [elimInrIdentity_14, lamElimInr, Pi.one_apply, one_mul, valueEqZero_526, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (elimInr_59 s) : ℝ) *
      ((1 + lam * arithmeticRoth_32 (elimInr_59 s).1.1) * natDegreeBound p (elimInr_59 s)) =
      a (elimInr_59 s) * natDegreeBound p (elimInr_59 s) +
        lam * (a (elimInr_59 s) * (arithmeticRoth_32 (elimInr_59 s).1.1 * natDegreeBound p (elimInr_59 s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem lamIdentity_43 (lam : ℝ) :
    ∏ s, lamElimInr p n lam s = (1 + lam) ^ n * ∏ s, natDegreeBound p (elimInr_59 (n := n) s) := by
  simp only [lamElimInr, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [elimInr_59, arithmeticRoth_32]

theorem cardEqMul (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem rangeLePow_7 {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem lamBound_50 (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ s, lamElimInr p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact rangeLePow_7 hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [rangeLePow_7 hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, lamElimInr p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [lamElimInr, elimInr_59, arithmeticRoth_32, natDegreeBound]
  have eB : ∑ j : Fin (n - 1), lamElimInr p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [lamElimInr, elimInr_59, arithmeticRoth_32, natDegreeBound]
  rw [eA, eB]
  nlinarith


theorem aEqB_61 (hn : 1 ≤ n) {a b : ProjectiveVarietiesCondition (arithmeticRoth_2 n)} {γ : ℝ} (ha : asIdealEqP p 1 a = γ)
    (hb : asIdealEqP p 1 b = γ) (h : finsuppEquivFunOnFinite_12 a = finsuppEquivFunOnFinite_12 b) : a = b := by
  have hs : ∀ s, a (elimInr_59 s) = b (elimInr_59 s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases hvImpl : v = elimInr_47 hn
  · subst hvImpl
    have e1 := elimInrIdentity_11 (p := p) hn 1 a
    have e2 := elimInrIdentity_11 (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := valuePos_16 (p := p) (elimInr_47 hn)
    have h' : (a (elimInr_47 hn) : ℝ) * natDegreeBound p (elimInr_47 hn) = b (elimInr_47 hn) * natDegreeBound p (elimInr_47 hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := elimInrEqV_2 hn v hvImpl
    exact hs s

theorem ncardLeLam_2 (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) (e ν : ℕ) :
    ((arithmeticRoth_74 p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, natDegreeBound p (elimInr_59 (n := n) s))) := by
  have hw := lamPos_5 (p := p) (n := n) hlam
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (arithmeticRoth_74 p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (lamElimInr p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn finsuppEquivFunOnFinite_12 ?_ ?_ (finsuppBound_2 hw _)
    · rintro a ⟨ha1Impl, ha2Impl⟩
      change Finsupp.weight (lamElimInr p n lam) (finsuppEquivFunOnFinite_12 a) ≤ (e : ℝ) + lam * ν
      rw [finsuppEqElimInr_3 hn, ha1Impl]
      have h0 : 0 ≤ (a (elimInr_47 hn) : ℝ) * natDegreeBound p (elimInr_47 hn) :=
        mul_nonneg (Nat.cast_nonneg _) (valuePos_16 (p := p) _).le
      have h2 : lam * asIdealEqP p arithmeticRoth_32 a ≤ lam * ν := mul_le_mul_of_nonneg_left ha2Impl.le hlam
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact aEqB_61 hn ha hb hab
  have h2 := finsuppLeCard hw hT
  rw [cardEqMul hn, lamIdentity_43] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, lamElimInr p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have hl1Impl : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, natDegreeBound p (elimInr_59 (n := n) s) := Finset.prod_pos fun s _ => valuePos_16 (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [lamBound_50 (p := p) hn hlam]) _

def finsuppSingle_27 (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : ProjectiveVarietiesCondition (arithmeticRoth_2 n) :=
  Finsupp.single (elimInr_47 hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (elimInr_59 s).1.2)
      + Finsupp.mapDomain elimInr_59 b

omit [Fact p.Prime] in
theorem finsuppSingleIdentity_8 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : finsuppSingle_27 p hn e b (elimInr_59 s) = b s := by
  rw [finsuppSingle_27, Finsupp.add_apply, Finsupp.single_eq_of_ne (elimInrDistinct hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective injectiveElimInr_8 b s

omit [Fact p.Prime] in
theorem finsuppSingleEqElimInr (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    finsuppSingle_27 p hn e b (elimInr_47 hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (elimInr_59 s).1.2 := by
  rw [finsuppSingle_27, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact elimInrDistinct hn s hs),
        add_zero]

theorem finsuppSingleEqE (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => natDegreeBound p (elimInr_59 s)) b < e) : asIdealEqP p 1
        (finsuppSingle_27 p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * natDegreeBound p (elimInr_59 s) =
      p * ((∑ s, b s * p ^ (elimInr_59 s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((elimInr_59 s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [finsuppEqInl, key] at hb
  have hM : ∑ s, b s * p ^ (elimInr_59 s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (elimInr_59 s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [elimInrIdentity_11 hn 1, finsuppSingleEqElimInr]
  simp only [finsuppSingleIdentity_8, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, elimInrEqPow_4, hpn]
  push_cast
  field_simp
  ring

theorem factorialElimInr (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, natDegreeBound p (elimInr_59 (n := n) s)) ≤
      (arithmeticRoth_36 p n e).ncard := by
  have hw : ∀ s, 0 < natDegreeBound p (elimInr_59 (n := n) s) := fun s => valuePos_16 (p := p) _
  have h1 := cardLeFinsupp hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [cardEqMul hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (finsuppSingle_27 p hn e) (fun b hb => finsuppSingleEqE hn e b hb) ?_
    ((depBound_4 (p := p) (dep := arithmeticRoth_2 n) (e : ℝ)).subset fun a (ha : asIdealEqP p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← finsuppSingleIdentity_8 (p := p) hn e b s, h, finsuppSingleIdentity_8]

theorem ncardStrictBound (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (hlam : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (arithmeticRoth_74 p n e ν).ncard < (arithmeticRoth_36 p n e).ncard := by
  have hupImpl := ncardLeLam_2 (p := p) hn hlam e ν
  have hlowImpl := factorialElimInr (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h hupImpl
  have heImpl : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := heImpl.trans_le heE
  have hl1Impl : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos hl1Impl n).le (pow_nonneg heImpl.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, natDegreeBound p (elimInr_59 (n := n) s) := Finset.prod_pos fun s _ => valuePos_16 (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, natDegreeBound p (elimInr_59 (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, natDegreeBound p (elimInr_59 (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (arithmeticRoth_74 p n e ν).ncard : ℕ) : ℝ) < (arithmeticRoth_36 p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hupImpl (Nat.cast_nonneg d)).trans_lt (hmid.trans_le hlowImpl)
  exact_mod_cast hfin

end Count

theorem lamInProof_56 : LamCondition_27 := by
  intro n d e ν lam hn he hlam h
  exact hprimInProof_2 n d e ν fun p _ => ncardStrictBound (p := p) hn he hlam h

end ExplicitBounds.RothTheorem

end
