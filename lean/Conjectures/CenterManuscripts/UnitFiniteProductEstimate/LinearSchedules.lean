import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.MixedInterpolation
import Mathlib.Analysis.Complex.ExponentialBounds

-- MixedParameters

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B W : ℝ}

structure MixedParameters (v : FinitePlace K) (u : Fin (s-1) → K) (B W : ℝ) (p r : ℕ) where
  L : Fin (s-1) → ℕ
  J : ℕ
  positive : 0 < J
  capacity : Capacity v u L J
  F : ℝ
  degree_one : 1 ≤ F
  degree_bound : ∀ i, (L i : ℝ) ≤ F
  D : ℕ
  H : ℕ
  hH : 1 ≤ H
  C : ℕ
  coeff_one : 1 ≤ C
  k : ℕ
  steps : ℕ
  N : ℕ → ℕ
  m : ℕ → ℕ
  start : m 0 = k+1
  count : let A := costAt (p^r) u L 0 (J*(D+1)) (C*limit H D (N 0) k:ℕ) B F k (N 0)
          2 * (log 5 + 2*A) * (N 0 * Nat.choose (k+(s-1)) (s-1) : ℕ) <
            log (C+1:ℝ) * (J*(D+1):ℕ)
  cost : ∀ i < steps, ∀ n < N (i+1), ∀ l < m (i+1),
      let A := costAt (p^r) u L 0 (J*(D+1)) (C*limit H D (N (i+1)) (m (i+1)-1):ℕ) B F l n +
        D * loss v p
      A + D * (gain v) < (N i * (m i-l):ℕ) * (gain v) ∧
      A + errorCost v p (N i) (m i-l) ≤ W
  X : ℕ → ℕ
  Y : ℕ → ℕ
  finish : MixedSchedule L D X Y (N steps) (m steps)

theorem LocalForm.mixed_bound (h : LocalForm (s := s) v u t B p r)
    (hsmall : ‖form v p r u t‖ < exp (-W)) (P : MixedParameters (s := s) v u B W p r) :
    MixedBound t P.L P.D P.X P.Y := by
  obtain ⟨j,hj,hprop⟩ := h.mixed_propagate hsmall
  obtain ⟨a,o,ha,hL,ho,hv⟩ := capacity_slice v h.nonzero P.positive P.capacity
  have : Nonempty (Fin P.J) := ⟨⟨0,P.positive⟩⟩
  have : Nonempty (Fin (s-1)) := ⟨j⟩
  let I := Fin P.J × Fin (P.D+1)
  let E := fun i ↦ (o i:ℤ)
  let e := fun z : I ↦ castExp a z.1 - E
  have hb (z : I) (i) : -(o i:ℤ) ≤ e z i ∧ e z i ≤ ((P.L-o) i:ℤ) := by
    have := hL z.1 i
    have := ho i
    simp only [e,E,Pi.sub_apply,castExp]
    omega
  have hF (z : I) (i) : |(e z i:ℝ)| ≤ P.F := by
    have h1 := (Nat.cast_le (α := ℝ) |>.mpr (hL z.1 i)).trans (P.degree_bound i)
    have h2 := (Nat.cast_le (α := ℝ) |>.mpr (ho i)).trans (P.degree_bound i)
    simp only [e,E,Pi.sub_apply,castExp,Int.cast_sub,Int.cast_natCast,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (a z.1 i) (α := ℝ),Nat.cast_nonneg (o i) (α := ℝ)]
  have he : boxCost u (P.L-o) o = boxCost u P.L 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [Nat.cast_sub (ho i)]
  have hB := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans h.large.le
  have hfamily := family_cleared (κ := Fin P.J) P.hH P.D
  obtain ⟨c,hne,hc,hinit⟩ := mixed_initial (N := P.N 0) (k := P.k) (p^r) h.nonzero
    (P.L-o) o hb P.degree_one hF hB h.coeff j hfamily P.coeff_one (limit_pos P.H P.D (P.N 0) P.k)
    (fun _ hn _ hi ↦ rows_bound P.hH hn hi) (by
      simp only [I,costAt,Fintype.card_prod,Fintype.card_fin,he]
      exact P.count)
  have hj' : t j ≠ 0 := by intro ht; simp [ht] at hj
  have hp := h.prime.pos
  have hstep (z : I) : Step v p r (p^r) (normQ v-1) (∏ i, u i ^ e z i) :=
    Step.reduced h.config h.norm (hv z.1)
  have hdeg (z : I) : (twist c (family P.H P.D) z).natDegree ≤ P.D :=
    (Polynomial.natDegree_smul_le _ _).trans
      ((block_degree P.H (Nat.le_of_lt_succ z.2.isLt)).le.trans (Nat.le_of_lt_succ z.2.isLt))
  refine mixed_obstruction h.nonzero h.indep (M := p^r) (by positivity) hj' ha hL hdeg
    (family_ne P.H hne) P.finish E ?_
  suffices ∀ i ≤ P.steps, ∀ n < P.N i, Mixed u univ (twist c (family P.H P.D)) e t j
      (p^r) n (P.m i) from this _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [P.start]
    exact hinit
  | succ i ih =>
    intro hi n hn
    let Q := limit P.H P.D (P.N (i+1)) (P.m (i+1)-1)
    have hQ : 1 ≤ Q := limit_pos _ _ _ _
    refine hprop univ _ e _ _ _ (P.L-o) o (P.C*Q:ℕ) P.F (P.D*loss v p)
      (p^r) (normQ v-1) (P.N i) (P.m i) n (P.m (i+1)) P.D univ_nonempty
      (hstep (Classical.arbitrary I)).coprime (fun b _ ↦ hstep b) (fun b _ ↦ hb b)
      P.degree_one (fun b _ ↦ hF b) (hfamily.twist c) (local_cost h.config _) hdeg
      (by exact_mod_cast Nat.mul_pos P.coeff_one hQ) ?_ (ih (by omega)) ?_
    · intro e he b _
      rw [twistRow,Int.cast_mul,abs_mul,Nat.cast_mul]
      exact mul_le_mul (hc b) (rows_bound P.hH hn (by omega : e ≤ P.m (i+1)-1) b)
        (abs_nonneg _) (Nat.cast_nonneg _)
    · simp only [I,costAt,card_univ,Fintype.card_prod,Fintype.card_fin,he]
      exact P.cost i hi n hn
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MixedRanks

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Finset Matveev
variable {ι : Type} [Fintype ι] {t : ι → ℤ} {L : ι → ℕ} {X Y : ℕ → ℕ} {D : ℕ}

def MixedInterior (t : ι → ℤ) (L : ι → ℕ) (D : ℕ) (X Y : ℕ → ℕ) : Prop :=
  Interior t L X Y ∨
    ∃ (ν : ℕ) (l : Fin ν → ι → ℤ), 2 ≤ ν ∧ ν < Fintype.card ι ∧
    LinearIndependent ℤ l ∧ t ∈ Submodule.span ℤ (Set.range l) ∧
    ∀ J : Fin ν ↪ ι,
      (X ν + 1) * (Y ν + ν).choose ν *
        (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤
        (ν+1).factorial * (D * ∏ k, L (J k))

theorem MixedBound.interior [DecidableEq ι] {N m : ℕ}
    (h : MixedBound t L D X Y) (ht : Primitive t) (hs : MixedSchedule L D X Y N m)
    (hwide : ∃ i, L i < (X 0 + 1) * (t i).natAbs ∧
      2 * (D * L i) < (X 1 + 1) * (Y 1 + 1) * (t i).natAbs)
    (hfull : (Fintype.card ι).factorial * ∏ i, L i < fullCost (Fintype.card ι) X Y) :
    MixedInterior t L D X Y := by
  classical
  obtain ⟨ν,e,l,hν,hn,hl,hspan,hm⟩ := h
  by_cases he : e
  swap
  · left
    refine LatticeBound.interior ⟨ν,l,hν,hn,hl,hspan,fun J ↦ ?_⟩ ht
      (hwide.imp fun _ hi ↦ hi.1) hfull
    simpa only [Zero.codim,ite_eq_right he,add_zero,one_mul] using hm J
  right
  simp only [Zero.codim,ite_eq_left he,Nat.add_sub_cancel] at hm
  have h1 : ν ≠ 1 := by
    rintro rfl
    obtain ⟨i,_,hi⟩ := hwide
    let F := fun _ : ℕ ↦ (X 1 + 1) * (Y 1 + 1) - 1
    have hp : 0 < (X 1 + 1) * (Y 1 + 1) := by positivity
    have hm' : minors l (fun j ↦ 2 * (D * L j)) F (fun _ ↦ 0) := by
      intro J
      simpa [F,Nat.sub_add_cancel hp,Fin.prod_univ_one,Nat.factorial] using hm J
    have hb := ht.rank_one hspan hm' i
    rw [show F 0 + 1 = _ from Nat.sub_add_cancel hp] at hb
    exact hi.not_ge hb
  have h2 : ν ≠ Fintype.card ι := by
    rintro rfl
    obtain ⟨J,hJ⟩ := Zero.exists_minor l hl
    have hb := (Fintype.bijective_iff_injective_and_card J).mpr ⟨J.injective,Fintype.card_fin _⟩
    have he' : ∏ k, L (J k) = ∏ i, L i := (Equiv.ofBijective J hb).prod_comp L
    have hv := hs.transverse _ le_rfl univ (by simp)
    rw [Fintype.prod_option] at hv
    simp only [extDeg,ite_true,Nat.add_sub_cancel] at hv
    have hh := (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hJ)).trans (hm J)
    rw [he'] at hh
    exact hv.not_ge hh
  exact ⟨ν,l,by omega,by omega,hl,hspan,hm⟩

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- LinearCost

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman
open NumberField Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {a J L H D N n m k : ℕ} {B F R : ℝ}

def rate (M : ℕ) (u : ι → K) (L : ι → ℕ) (J H D Z m N : ℕ) (R : ℝ) :=
  Module.finrank ℚ K * (log (J*(D+1):ℕ) + 1 +
    (Z * log 2 + (1 + arch H D N + m * (6*H)) + m * (R))) +
      (M * N : ℕ) * boxCost u L 0

lemma support_growth (ha : 0 < a) (hJ : 0 < J) (D : ℕ) :
    log (J*(D*a+1):ℕ) ≤ a * (log (J*(D+1):ℕ) + 1) := by
  have hj : 0 < (↑(J*(D+1):ℕ):ℝ) := by positivity
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hx : (↑(J*(D*a+1):ℕ):ℝ) ≤ (↑(J*(D+1):ℕ):ℝ)*a := by
    exact_mod_cast (show J*(D*a+1) ≤ J*(D+1)*a by
      rw [mul_assoc,add_mul,one_mul];gcongr;omega)
  refine (log_le_log (by positivity) hx).trans ?_
  rw [log_mul hj.ne' (by positivity)]
  linarith only [log_le_sub_one_of_pos (show (0:ℝ) < a by positivity),
    mul_le_mul_of_nonneg_right ha' (log_natCast_nonneg (J*(D+1)))]

theorem cost_scaled (ha : 0 < a) (hJ : 0 < J) (M : ℕ) (u : ι → K) (L : ι → ℕ)
    (Z : ℕ) (hB : 1 ≤ B) (hlog : log (2*B*F) ≤ a*R) (hF : 1 ≤ F) (hn : n ≤ N*a) (hk : k ≤ m) :
    costAt M u L 0 (J*(D*a+1)) (2^(Z*a)*limit (H*a) (D*a) (N*a) m:ℕ) B F k n ≤
      a * rate M u L J H D Z m N R := by
  have h3 : (k:ℝ)*log (2*B*F) ≤ m*(a*(R)) :=
    mul_le_mul (Nat.cast_le.mpr hk) hlog (log_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hF))
      (by positivity)
  have h4 := log_limit_scaled H D N m a ha
  have hQ := limit_pos (H*a) (D*a) (N*a) m
  have h5 : log (↑(2^(Z*a)*limit (H*a) (D*a) (N*a) m:ℕ):ℝ) ≤
      a * (Z * log 2 + (1 + arch H D N + m * (6*H))) := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,
      Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h4]
  have h6 := support_growth ha hJ D
  have h7 : (↑(M*n:ℕ):ℝ) ≤ (↑(M*N:ℕ):ℝ)*a := by
    exact_mod_cast (show M*n ≤ M*N*a by rw [mul_assoc];gcongr)
  unfold costAt weightCost rate
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h6 (add_le_add h5 h3))
    (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))
  linarith only [h8,mul_le_mul_of_nonneg_right h7 (boxCost_nonneg u L 0)]

lemma count_scaled {A : ℝ} {Z T : ℕ} (ha : 0 < a) (h : A ≤ a*R)
    (hc : 2 * (log 5 + 2*R) * (N*T:ℕ) < (Z:ℝ)*log 2 * (J*D:ℕ)) :
    2 * (log 5 + 2*A) * (N*a*T:ℕ) <
    log (↑(2^(Z*a):ℕ)+1:ℝ) * (J*(D*a+1):ℕ) := by
  have h1 : log 5 + 2*A ≤ a*(log 5 + 2*R) := by
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    linarith [mul_le_mul_of_nonneg_right ha' (log_nonneg (by norm_num : (1:ℝ) ≤ 5))]
  have h2 : (Z:ℝ)*a*log 2 ≤ log (↑(2^(Z*a):ℕ)+1:ℝ) := by
    have h' := log_le_log (by positivity : (0:ℝ) < ↑(2^(Z*a):ℕ))
      (le_add_of_nonneg_right zero_le_one)
    rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat] at h'
    simpa using h'
  have h3 : (↑(J*D:ℕ):ℝ)*a ≤ (↑(J*(D*a+1):ℕ):ℝ) := by
    exact_mod_cast (show J*D*a ≤ J*(D*a+1) by rw [mul_assoc];gcongr;omega)
  have h4 := mul_le_mul h2 h3 (by positivity) ((by positivity : 0 ≤ (Z:ℝ)*a*log 2).trans h2)
  have h5 := mul_lt_mul_of_pos_right hc (by positivity : (0:ℝ) < a^2)
  have h6 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ ↑(N*a*T:ℕ))
  simp only [Nat.cast_mul] at h4 h5 h6 ⊢
  linarith only [h4,h5,h6]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Feldman

-- LinearSchedule

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Finset
variable {ι : Type} [Fintype ι] {L : ι → ℕ} {X Y : ℕ → ℕ} {N m D a : ℕ}

structure LinearSchedule (L : ι → ℕ) (D : ℕ) (X Y : ℕ → ℕ) (N m : ℕ) : Prop where
  xmono : ∀ i < Fintype.card ι, X (i + 1) ≤ X i
  ymono : ∀ i < Fintype.card ι, Y (i + 1) ≤ Y i
  xsum : ∑ i ∈ range (Fintype.card ι + 1), X i < N
  ysum : ∑ i ∈ range (Fintype.card ι + 1), Y i < m
  transverse : ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, extDeg L D i <
        X ν * (Y ν + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
          (ν + 1 - (if ν = Fintype.card ι then 1 else 0))

lemma prod_ext_le (L : ι → ℕ) (ha : 0 < a) (D : ℕ) (S : Finset (Option ι)) :
    ∏ i ∈ S, extDeg L (D*a) i ≤ (∏ i ∈ S, extDeg L D i) * a := by
  classical
  have he : ∀ i : Option ι, extDeg L (D*a) i = extDeg L D i * if i = none then a else 1 := by
    rintro (_|i) <;> simp [extDeg]
  simp_rw [he,prod_mul_distrib]
  rw [prod_ite_eq' _ none]
  split <;> exact Nat.mul_le_mul_left _ (by omega)

theorem LinearSchedule.scale (hs : LinearSchedule L D X Y N m) (ha : 0 < a) :
    MixedSchedule L (D*a) (fun i ↦ X i*a) Y (N*a) m := by
  refine ⟨fun i hi ↦ Nat.mul_le_mul_right _ (hs.xmono i hi),hs.ymono,?_,hs.ysum,?_⟩
  · rw [← sum_mul]
    exact Nat.mul_lt_mul_of_pos_right hs.xsum ha
  intro ν hν S hS
  have ht := Nat.mul_lt_mul_of_pos_right (hs.transverse ν hν S hS) ha
  rw [mul_assoc,mul_right_comm (X ν)] at ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (prod_ext_le L ha D S))
    (ht.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _)))


end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- LinearPlan

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B W : ℝ}

/-- All entries are independent of the size of the exponent vector. -/
structure LinearPlan (v : FinitePlace K) (u : Fin (s-1) → K) (W : ℝ) (p r : ℕ) where
  L : Fin (s-1) → ℕ
  J : ℕ
  positive : 0 < J
  capacity : Capacity v u L J
  F : ℝ
  degree_one : 1 ≤ F
  degree_bound : ∀ i, (L i : ℝ) ≤ F
  D : ℕ
  H : ℕ
  hH : 1 ≤ H
  stride : ℝ
  stride_pos : 0 < stride
  Z : ℕ
  k : ℕ
  steps : ℕ
  N : ℕ → ℕ
  m : ℕ → ℕ
  start : m 0 = k+1
  count : let A := rate (p^r) u L J H D Z k (N 0) stride
          2 * (log 5 + 2*A) * (N 0 * Nat.choose (k+(s-1)) (s-1) : ℕ) <
            Z * log 2 * (J*D:ℕ)
  cost : ∀ i < steps,
      let A := rate (p^r) u L J H D Z (m (i+1)-1) (N (i+1)) stride + D * loss v p
      A + D * (gain v) < (N i * (m i-(m (i+1)-1)):ℕ) * (gain v) ∧
      A + errorCost v p (N i) (m i) ≤ W
  X : ℕ → ℕ
  Y : ℕ → ℕ
  finish : LinearSchedule L D X Y (N steps) (m steps)
  full : (s-1).factorial * ∏ i, L i ≤ X (s-2) * (Y (s-2)+(s-2)).choose (s-2)

def LinearPlan.scale (P : LinearPlan (s := s) v u W p r)
    (h : LocalForm (s := s) v u t B p r) (a : ℕ) (ha : 0 < a) (hl : log (2*B*P.F) ≤ a*P.stride) :
    MixedParameters (s := s) v u B (a*W) p r := by
  have hB := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans h.large.le
  refine ⟨P.L,P.J,P.positive,P.capacity,P.F,P.degree_one,P.degree_bound,P.D*a,P.H*a,
    Nat.mul_pos P.hH ha,2^(P.Z*a),by exact Nat.one_le_pow _ _ (by decide),
    P.k,P.steps,(fun i ↦ P.N i*a),P.m,P.start,?_,?_,(fun i ↦ P.X i*a),P.Y,P.finish.scale ha⟩
  · exact count_scaled ha (cost_scaled ha P.positive _ u P.L _ hB hl P.degree_one le_rfl le_rfl)
      P.count
  intro i hi n hn l hli
  have hll : l ≤ P.m (i+1)-1 := by omega
  have hc := cost_scaled (D := P.D) (H := P.H) ha P.positive (p^r) u P.L P.Z hB hl
    P.degree_one hn.le hll
  obtain ⟨h1,h2⟩ := P.cost i hi
  have h3 := mul_lt_mul_of_pos_left h1 (by positivity : (0:ℝ) < a)
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a (α := ℝ))
  have hp := h.config.loss_pos
  have h5 : errorCost v p (P.N i*a) (P.m i-l) ≤ (a:ℝ)*errorCost v p (P.N i) (P.m i) := by
    have hmi : (↑(P.m i-l:ℕ):ℝ) ≤ P.m i := Nat.cast_le.mpr (Nat.sub_le _ _)
    unfold errorCost
    rw [Nat.cast_mul,← mul_assoc (a:ℝ) _ (loss v p)]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    linarith only [ha',mul_le_mul_of_nonneg_left hmi (by positivity : 0 ≤ (P.N i:ℝ)*a)]
  have h6 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hll (P.m i)) :
    (↑(P.m i-(P.m (i+1)-1):ℕ):ℝ) ≤ (↑(P.m i-l:ℕ):ℝ))
      (show 0 ≤ (a:ℝ)*P.N i*(gain v) by have := gain_pos v; positivity)
  dsimp only
  simp only [Nat.cast_mul] at hc h3 h4 ⊢
  constructor
  · linarith only [hc,h3,h6]
  · linarith only [hc,h4,h5]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- LinearBound

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Height Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B W : ℝ}

theorem LocalForm.linear_interior (h : LocalForm (s := s) v u t B p r)
    (P : LinearPlan (s := s) v u W p r) (hW : 0 ≤ W)
    (hwide : ∃ i, P.L i < P.X 0 * (t i).natAbs ∧
      2 * (P.D * P.L i) < P.X 1 * (P.Y 1 + 1) * (t i).natAbs)
    (hsmall : ‖form v p r u t‖ < exp (-((1 + log (2*B*P.F) / P.stride)*W))) :
    let a := ⌈log (2*B*P.F) / P.stride⌉₊
    MixedInterior t P.L (P.D*a) (fun i ↦ P.X i*a) P.Y := by
  let a := ⌈log (2*B*P.F) / P.stride⌉₊
  have hB := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans_lt h.large
  have hp := div_pos (log_pos (show 1 < 2*B*P.F from
    lt_of_lt_of_le (by linarith) (le_mul_of_one_le_right (by linarith) P.degree_one))) P.stride_pos
  have ha : 0 < a := Nat.ceil_pos.mpr hp
  have hl : log (2*B*P.F) ≤ a*P.stride := (div_le_iff₀ P.stride_pos).mp (Nat.le_ceil _)
  have he : (a:ℝ) ≤ 1 + log (2*B*P.F) / P.stride := by simpa [add_comm] using (Nat.ceil_lt_add_one hp.le).le
  have hsa := hsmall.trans_le (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right he hW)))
  let Q := P.scale h a ha hl
  apply (h.mixed_bound hsa Q).interior h.primitive Q.finish
  · obtain ⟨i,hi,hj⟩ := hwide
    refine ⟨i,?_,?_⟩
    · exact hi.trans_le (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right (P.X 0) ha).trans
        (Nat.le_succ _)))
    · change 2 * (P.D*a*P.L i) < (P.X 1*a+1)*(P.Y 1+1)*(t i).natAbs
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.le_succ (P.X 1*a))))
      simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_lt_mul_of_pos_right hj ha
  · change (Fintype.card (Fin (s-1))).factorial * ∏ i, P.L i <
      fullCost (Fintype.card (Fin (s-1))) (fun i ↦ P.X i*a) P.Y
    rw [Fintype.card_fin,fullCost,show s-1-1 = s-2 by omega]
    exact P.full.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ ha)) (Nat.choose_pos (by omega)))

theorem LocalForm.linear_pair (h : LocalForm (s := s) v u t B p r) (hs : s = 3)
    (P : LinearPlan (s := s) v u W p r) (hW : 0 ≤ W)
    (hwide : ∃ i, P.L i < P.X 0 * (t i).natAbs ∧
      2 * (P.D * P.L i) < P.X 1 * (P.Y 1 + 1) * (t i).natAbs) :
    exp (-((1 + log (2*B*P.F) / P.stride)*W)) ≤ ‖form v p r u t‖ := by
  by_contra! he
  rcases h.linear_interior P hW hwide he with ⟨ν,_,h1,h2,_⟩ | ⟨ν,_,h1,h2,_⟩ <;>
    rw [Fintype.card_fin] at h2 <;> omega

theorem Exceptional.linear (h : Exceptional (s := s) v u t B p r)
    (P : LinearPlan (s := s) v u W p r) (hW : 0 ≤ W)
    (hwide : ∃ i, P.L i < P.X 0 * (t i).natAbs ∧
      2 * (P.D * P.L i) < P.X 1 * (P.Y 1 + 1) * (t i).natAbs)
    (hw : (1 + log (2*B*P.F) / P.stride) * W ≤ T s (Module.finrank ℚ K) (normQ v)
      (∏ i, logHeight₁ (u i)) B) :
    let a := ⌈log (2*B*P.F) / P.stride⌉₊
    MixedInterior t P.L (P.D*a) (fun i ↦ P.X i*a) P.Y := by
  exact h.toLocalForm.linear_interior P hW hwide
    (h.small.trans_le (exp_le_exp.mpr (neg_le_neg hw)))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- FiveSchedule

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

def nodes : ℕ → ℕ
  | 0 => 1100
  | 1 => 7700
  | 2 => 53900
  | 3 => 377300
  | 4 => 2641100
  | _ => 73950800

def mult : ℕ → ℕ
  | 0 => 900
  | 1 => 530
  | 2 => 450
  | 3 => 415
  | 4 => 385
  | _ => 275

lemma choose_upper (P : ℕ) (hp : 0 < P) :
    2 * (900*P+2).choose 2 ≤ (902*P)^2 := by
  have h1 : (900*P+2).choose 2 * 2 * (900*P+2-2).factorial = (900*P+2).factorial := by
    simpa [Nat.factorial] using Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ 900*P+2)
  simp only [Nat.add_sub_cancel] at h1
  rw [Nat.factorial_succ,Nat.factorial_succ (900*P),← mul_assoc] at h1
  have he := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h1
  rw [mul_comm,he,sq]
  gcongr <;> omega

lemma choose_lower (n : ℕ) : n^2 ≤ 2 * (n+2).choose 2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ n+2)
  rw [Nat.add_sub_cancel,Nat.factorial_succ (n+1),Nat.factorial_succ n,← mul_assoc (n+1+1)] at h
  have he := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h
  norm_num [Nat.factorial] at he
  nlinarith

lemma schedule (hp : 0 < P) (hl : ∀ i, 1 ≤ L i)
    (hf : ∀ i, L i ≤ 1500*P) (hv : ∏ i, L i = 2250000*P) :
    LinearSchedule L (7000*P) (fun _ ↦ 24600000) (fun _ ↦ 91*P) (nodes 5) (mult 5*P+1) := by
  refine ⟨fun _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,?_,?_,?_⟩
  · norm_num [nodes]
  · simp [mult];omega
  intro ν hν S hS
  have hg (i : Option (Fin 2)) : 1 ≤ extDeg L (7000*P) i := by
    cases i <;> simp [extDeg,hl] <;> omega
  have hprod := (prod_le_prod_of_subset_of_one_le (subset_univ S) (fun i _ _ ↦ hg i))
  rw [Fintype.prod_option, show (∏ i, extDeg L (7000*P) (some i)) = 2250000*P from hv] at hprod
  have hbig : 6 * (7000*P*(2250000*P)) < 24600000 * (91*P+2).choose 2 := by
    nlinarith only [choose_lower (91*P),show 0 < P^2 by positivity]
  rw [Fintype.card_fin] at hν ⊢
  interval_cases ν
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hS
    have ht : extDeg L (7000*P) i ≤ 7000*P := by
      cases i with
      | none => exact le_rfl
      | some i => exact (hf i).trans (by omega)
    norm_num [Nat.factorial]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 7000*P*(2250000*P) at hprod
    rw [add_assoc, show (1:ℕ)+1 = 2 by rfl]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 7000*P*(2250000*P) at hprod
    omega

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five

-- FiveCost

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

lemma log5 : 1.58 ≤ log 5 ∧ log 5 ≤ 1.64 := by
  rw [show (5:ℝ) = 2 * 2 * (5/4) by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4),
    one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)]

lemma log_num (x n : ℕ) (h : (x:ℝ) ≤ 2.71^n) (hx : 0 < x) :
    log (x:ℝ) ≤ n := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

lemma support (hp : 0 < P) : log (562500*P*(7000*P+1):ℕ) ≤ 30*P := by
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 := log_num 3938062500 23 (by norm_num) (by decide)
  have h2 : (↑(562500*P*(7000*P+1):ℕ):ℝ) ≤ (↑(3938062500:ℕ):ℝ)*(P:ℝ)^2 := by
    push_cast
    nlinarith
  apply (log_le_log (by positivity) h2).trans
  rw [log_mul (by positivity) (by positivity),log_pow]
  push_cast at *
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < P by positivity)]

def size (m N l : ℕ) : ℝ :=
  34 + 220000 * 0.694 + 7000 * (1+(l:ℝ)) + m*121 + N*3

lemma rate_le (hp : 0 < P) (hd : Module.finrank ℚ K = 1)
    (hb : boxCost u L 0 ≤ 3*P) {N l : ℕ} (hn : (↑(N+1:ℕ):ℝ) ≤ 2.71^l) (m : ℕ) :
    rate 1 u L (562500*P) 1 (7000*P) (220000*P) (m*P) N 115 ≤ size m N l * P := by
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h2 : log (1 + (N:ℝ)) ≤ l := by
    simpa [add_comm] using log_num (N+1) l hn (by omega)
  have h3 := support hp
  rw [rate,hd,arch]
  simp only [Nat.cast_one,one_mul,div_one]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h3 ⊢
  unfold size
  linarith only [hP,h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg P (α := ℝ)),
    mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg P (α := ℝ)),mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N (α := ℝ))]

lemma count (hp : 0 < P) (hd : Module.finrank ℚ K = 1) (hb : boxCost u L 0 ≤ 3*P) :
    let A := rate 1 u L (562500*P) 1 (7000*P) (220000*P) (900*P) 1100 115
    2 * (log 5 + 2*A) * (1100 * (900*P + 2).choose 2:ℕ) <
      (↑(220000*P:ℕ):ℝ) * log 2 * (562500*P*(7000*P):ℕ) := by
  intro A
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 : log 5 + 2*A ≤ 660000 * P := by
    have hx := rate_le hp hd hb (N := 1100) (l := 8) (by norm_num) 900
    norm_num [size] at hx
    change A ≤ _ at hx
    linarith [log5.2]
  have h2 : (↑(1100 * (900*P+2).choose 2:ℕ):ℝ) ≤ 550*(902*(P:ℝ))^2 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (choose_upper P hp)
    push_cast at *
    linarith only [h']
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    h2 (by positivity) (by positivity)) ?_
  push_cast
  have h3 := mul_le_mul_of_nonneg_right
    (show 0.693 ≤ log 2 by linarith [log_two_gt_d9]) (by positivity : (0:ℝ) ≤ (P:ℝ)^3)
  linarith only [h3,show 0 < (P:ℝ)^3 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five

-- SmallSchedule

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

def nodes : ℕ → ℕ
  | 0 => 300
  | 1 => 3000
  | 2 => 30000
  | 3 => 300000
  | 4 => 600000
  | _ => 18600000

def mult : ℕ → ℕ
  | 0 => 6120
  | 1 => 3026
  | 2 => 2493
  | 3 => 2219
  | 4 => 2167
  | _ => 1408

lemma choose_upper (P : ℕ) (hp : 0 < P) :
    2 * (6120*P+2).choose 2 ≤ (6122*P)^2 := by
  have h1 : (6120*P+2).choose 2 * 2 * (6120*P+2-2).factorial = (6120*P+2).factorial := by
    simpa [Nat.factorial] using Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ 6120*P+2)
  simp only [Nat.add_sub_cancel] at h1
  rw [Nat.factorial_succ,Nat.factorial_succ (6120*P),← mul_assoc] at h1
  have he := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h1
  rw [mul_comm,he,sq]
  gcongr <;> omega

lemma choose_lower (n : ℕ) : n^2 ≤ 2 * (n+2).choose 2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ n+2)
  rw [Nat.add_sub_cancel,Nat.factorial_succ (n+1),Nat.factorial_succ n,← mul_assoc (n+1+1)] at h
  have he := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h
  norm_num [Nat.factorial] at he
  nlinarith

lemma schedule (hp : 0 < P) (hl : ∀ i, 1 ≤ L i)
    (hf : ∀ i, L i ≤ 1974*P) (hv : ∏ i, L i = 3896676*P) :
    LinearSchedule L (29000*P) (fun _ ↦ 6199999) (fun _ ↦ 468*P) (nodes 5) (mult 5*P+1) := by
  refine ⟨fun _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,?_,?_,?_⟩
  · norm_num [nodes]
  · simp [mult];omega
  intro ν hν S hS
  have hg (i : Option (Fin 2)) : 1 ≤ extDeg L (29000*P) i := by
    cases i <;> simp [extDeg,hl] <;> omega
  have hprod := (prod_le_prod_of_subset_of_one_le (subset_univ S) (fun i _ _ ↦ hg i))
  rw [Fintype.prod_option, show (∏ i, extDeg L (29000*P) (some i)) = 3896676*P from hv] at hprod
  have hbig : 6 * (29000*P*(3896676*P)) < 6199999 * (468*P+2).choose 2 := by
    nlinarith only [choose_lower (468*P),show 0 < P^2 by positivity]
  rw [Fintype.card_fin] at hν ⊢
  interval_cases ν
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hS
    have ht : extDeg L (29000*P) i ≤ 29000*P := by
      cases i with
      | none => exact le_rfl
      | some i => exact (hf i).trans (by omega)
    norm_num [Nat.factorial]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 29000*P*(3896676*P) at hprod
    rw [add_assoc, show (1:ℕ)+1 = 2 by rfl]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 29000*P*(3896676*P) at hprod
    omega

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair

-- SmallCost

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

open Five
lemma support (hp : 0 < P) : log (1948338*P*(29000*P+1):ℕ) ≤ 40*P := by
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 := log_num 56503750338 26 (by norm_num) (by decide)
  have h2 : (↑(1948338*P*(29000*P+1):ℕ):ℝ) ≤ (↑(56503750338:ℕ):ℝ)*(P:ℝ)^2 := by
    push_cast
    nlinarith
  apply (log_le_log (by positivity) h2).trans
  rw [log_mul (by positivity) (by positivity),log_pow]
  push_cast at *
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < P by positivity)]

def size (m N l : ℕ) : ℝ :=
  45 + 716600 * 0.694 + 29000 * (1+(l:ℝ)) + m*86 + N*31.6

lemma rate_le (hpr : p^r ≤ 4) (hp : 0 < P) (hd : Module.finrank ℚ K = 1)
    (hb : boxCost u L 0 ≤ 7.9*P) {N l : ℕ} (hn : (↑(N+1:ℕ):ℝ) ≤ 2.71^l) (m : ℕ) :
    rate (p^r) u L (1948338*P) 1 (29000*P) (716600*P) (m*P) N 80 ≤ size m N l * P := by
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h2 : log (1 + (N:ℝ)) ≤ l := by
    simpa [add_comm] using log_num (N+1) l hn (by omega)
  have h3 := support hp
  rw [rate,hd,arch]
  simp only [Nat.cast_one,one_mul,div_one]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h3 ⊢
  have hbox : (↑(p^r:ℕ):ℝ) * boxCost u L 0 ≤ 31.6*P := by
    have hx := mul_le_mul (show (↑(p^r:ℕ):ℝ) ≤ 4 by exact_mod_cast hpr)
      hb (boxCost_nonneg u L 0) (by norm_num)
    linarith only [hx]
  unfold size
  linarith only [hP,h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg P (α := ℝ)),
    mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg P (α := ℝ)),mul_le_mul_of_nonneg_left hbox (Nat.cast_nonneg N (α := ℝ))]

lemma count (hpr : p^r ≤ 4) (hp : 0 < P) (hd : Module.finrank ℚ K = 1) (hb : boxCost u L 0 ≤ 7.9*P) :
    let A := rate (p^r) u L (1948338*P) 1 (29000*P) (716600*P) (6120*P) 300 80
    2 * (log 5 + 2*A) * (300 * (6120*P + 2).choose 2:ℕ) <
      (↑(716600*P:ℕ):ℝ) * log 2 * (1948338*P*(29000*P):ℕ) := by
  intro A
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 : log 5 + 2*A ≤ 2473000 * P := by
    have hx := rate_le hpr hp hd hb (N := 300) (l := 6) (by norm_num) 6120
    norm_num [size] at hx
    change A ≤ _ at hx
    linarith [log5.2]
  have h2 : (↑(300 * (6120*P+2).choose 2:ℕ):ℝ) ≤ 150*(6122*(P:ℝ))^2 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (SmallPair.choose_upper P hp)
    push_cast at *
    linarith only [h']
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    h2 (by positivity) (by positivity)) ?_
  push_cast
  have h3 := mul_le_mul_of_nonneg_right
    (show 0.693 ≤ log 2 by linarith [log_two_gt_d9]) (by positivity : (0:ℝ) ≤ (P:ℝ)^3)
  linarith only [h3,show 0 < (P:ℝ)^3 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair

-- SmallSteps

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

def logCeil : ℕ → ℕ
  | 0 => 9
  | 1 => 11
  | 2 => 13
  | 3 => 14
  | _ => 17

lemma limits (i : ℕ) (hi : i < 5) :
    let S := size (mult (i+1)) (nodes (i+1)) (logCeil i)
    (↑(nodes (i+1)+1:ℕ):ℝ) ≤ 2.71^(logCeil i) ∧
    S + 29000 * 0.7 + 29000 * 1.3 < nodes i * ((mult i:ℝ) - mult (i+1)) * 1.3 ∧
    S + 29000 * 0.7 + (1 + 2 * nodes i * ((mult i:ℝ)+1)) * 0.7 ≤ 2500000000 := by
  interval_cases i <;> norm_num [size,mult,nodes,logCeil]

lemma step (hpr : p^r ≤ 4) (hp : 0 < P) (hd : Module.finrank ℚ K = 1)
    (hb : boxCost u L 0 ≤ 7.9*P) (hq : gain v = 1.3)
    (hl : loss v p ≤ 0.7) (i : ℕ) (hi : i < 5) :
    let A := rate (p^r) u L (1948338*P) 1 (29000*P) (716600*P) (mult (i+1)*P)
      (nodes (i+1)) 80 + (↑(29000*P:ℕ):ℝ) * loss v p
    A + (↑(29000*P:ℕ):ℝ) * (gain v) <
      (nodes i * (mult i*P+1-mult (i+1)*P):ℕ) * (gain v) ∧
    A + errorCost v p (nodes i) (mult i*P+1) ≤ 2500000000 * P := by
  intro A
  obtain ⟨h0,h1,h2⟩ := limits i hi
  have hr := rate_le hpr hp hd hb h0 (mult (i+1))
  have ha : A ≤ (size (mult (i+1)) (nodes (i+1)) (logCeil i) + 29000 * 0.7)*P := by
    unfold A
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hr,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg P (α := ℝ))]
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  constructor
  · have hh : (↑(mult i*P:ℕ):ℝ) ≤ (↑(mult i*P+1-mult (i+1)*P:ℕ):ℝ) +
        (↑(mult (i+1)*P:ℕ):ℝ) := by
      exact_mod_cast (show mult i*P ≤ mult i*P+1-mult (i+1)*P+mult (i+1)*P by omega)
    rw [hq]
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
    linarith only [ha,mul_lt_mul_of_pos_right h1 (by positivity : (0:ℝ) < P),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (nodes i) (α := ℝ))]
  · have he : errorCost v p (nodes i) (mult i*P+1) ≤
        (1+2*(nodes i:ℝ)*(mult i+1:ℝ))*0.7*P := by
      unfold errorCost
      refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
      push_cast
      linarith only [hP,mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (nodes i) (α := ℝ))]
    linarith only [ha,he,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg P (α := ℝ))]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair

-- SmallPlan

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

theorem lower (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v ≤ 3)
    (hp : 0 < P) (hl : ∀ i, 1 ≤ L i) (hf : ∀ i, L i ≤ 1974*P)
    (hv : ∏ i, L i = 3896676*P) (hb : boxCost u L 0 ≤ 7.9*P)
    (hw : ∃ i, L i < (t i).natAbs) :
    exp (-((1 + log (2*B*(1974*P)) / 80)*(2500000000*P))) ≤ ‖form v p r u t‖ := by
  have hr : p^r ≤ 4 := by simpa [hd] using h.depth_le
  have hlo := (small_data h hd hq).2
  have hg : gain v = 1.3 := by simp [gain,hd,hq]
  have ho (i) : ord v (u i) = 0 := by
    have he := neg_log_eq v (h.nonzero i)
    rw [h.pair rfl i, log_one,neg_zero] at he
    exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (logQ_pos v).ne'
  have hc : (1948338*P-1)*((orderWidth v u L + 1)*(normQ v-1)) < ∏ i, (L i+1) := by
    refine lt_of_lt_of_le ?_ (prod_le_prod (f := L) (g := fun i ↦ L i+1)
      (s := univ) (fun _ _ ↦ Nat.le_succ _))
    rw [hv]
    simp [orderWidth,ho]
    have he := Nat.mul_le_mul_left (1948338*P-1) (show normQ v-1 ≤ 2 by omega)
    omega
  have hfull : (2:ℕ).factorial * ∏ i, L i ≤ 6199999 * (468*P+1).choose 1 := by
    rw [hv,Nat.choose_one_right]
    norm_num [Nat.factorial]
    omega
  let Q : LinearPlan (s := 3) v u (2500000000*P) p r :=
    ⟨L,1948338*P,by positivity,Or.inl hc,1974*P,by exact_mod_cast
      (show 1 ≤ 1974*P by omega),fun i ↦ by exact_mod_cast hf i,
      29000*P,1,le_rfl,80,by norm_num,716600*P,6120*P,5,nodes,
      fun i ↦ mult i*P+1,rfl,by exact count hr hp hd hb,
      fun i hi ↦ by
        rw [Nat.add_sub_cancel]
        exact step hr hp hd hb hg hlo i hi,fun _ ↦ 6199999,fun _ ↦ 468*P,
      schedule hp hl hf hv,hfull⟩
  refine h.linear_pair rfl Q (by positivity) ?_
  obtain ⟨i,hi⟩ := hw
  refine ⟨i,hi.trans_le (Nat.le_mul_of_pos_left _ (show 0 < 6199999 by decide)),?_⟩
  change 2 * (29000*P*L i) < 6199999 * (468*P+1) * (t i).natAbs
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2*(29000*P))).trans_le
    (Nat.mul_le_mul_right _ (by omega))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair

-- SmallBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

lemma weight (h : LocalForm (s := 3) v u t B p r) (hd : Module.finrank ℚ K = 1) (i : Fin 2) :
    let H := logHeight₁ (u i)
    let a := ⌈500*H⌉₊
    0 < a ∧ 500*H ≤ a ∧ (a:ℝ) ≤ 536*H := by
  have hh := height_floor _ (h.nonzero i) (h.indep.not_root i)
  rw [hd,Nat.cast_one] at hh
  have hp : 0 < 500 * logHeight₁ (u i) := by linarith
  exact ⟨Nat.ceil_pos.mpr hp,Nat.le_ceil _,by
    linarith [Nat.ceil_lt_add_one hp.le]⟩

lemma wide (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hp : 0 < P)
    (hb : boxCost u L 0 ≤ 7.9*P)
    (hP : (P:ℝ) ≤ 300000 * ∏ i, logHeight₁ (u i)) :
    ∃ i, L i < (t i).natAbs := by
  by_contra! hn
  have hu : logHeight₁ (∏ i, u i ^ t i) ≤ boxCost u L 0 := by
    refine (logHeight₁_prod_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    simp only [logHeight₁_zpow,Pi.zero_apply,Nat.cast_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (zero_le_logHeight₁ _)
  have h1 := h.height
  rw [hd] at h1
  norm_num [scale,window,N,UnitFiniteProductEstimate.P] at h1
  have h2 : (1:ℝ) ≤ P := by exact_mod_cast hp
  linarith only [hP,h1,h2,hb,hu]

theorem local_lower (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v ≤ 3) :
    ∃ P : ℕ, 0 < P ∧ (P:ℝ) ≤ 300000 * ∏ i, logHeight₁ (u i) ∧
    exp (-((1 + log (2*B*(1974*P)) / 80)*(2500000000*P))) ≤ ‖form v p r u t‖ := by
  let a := fun i ↦ ⌈500 * logHeight₁ (u i)⌉₊
  let L : Fin 2 → ℕ := ![1974*a 1,1974*a 0]
  let P := a 0 * a 1
  have hW (i) : 0 < a i ∧ 500 * logHeight₁ (u i) ≤ a i ∧
      (a i:ℝ) ≤ 536 * logHeight₁ (u i) := weight h hd i
  have hp : 0 < P := Nat.mul_pos (hW _).1 (hW _).1
  have hP : (P:ℝ) ≤ 300000 * ∏ i, logHeight₁ (u i) := by
    unfold P
    rw [Nat.cast_mul,Fin.prod_univ_two]
    have hx := mul_le_mul (hW 0).2.2 (hW 1).2.2 (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (hW 0).2.2)
    linarith only [hx,mul_nonneg (zero_le_logHeight₁ (u 0)) (zero_le_logHeight₁ (u 1))]
  have hl (i) : 1 ≤ L i := by
    have h0 := (hW 0).1
    have h1 := (hW 1).1
    fin_cases i <;> simp [L] <;> omega
  have hf (i) : L i ≤ 1974*P := by
    fin_cases i
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (hW 0).1)
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (hW 1).1)
  have hv : ∏ i, L i = 3896676*P := by
    simp [Fin.prod_univ_two,L,P]
    ring
  have hb : boxCost u L 0 ≤ 7.9*P := by
    simp [boxCost,Fin.sum_univ_two,L,P]
    linarith only [show 0 ≤ (a 0:ℝ)*(a 1:ℝ) by positivity,mul_le_mul_of_nonneg_left (hW 0).2.1 (Nat.cast_nonneg (a 1) (α := ℝ)),
      mul_le_mul_of_nonneg_left (hW 1).2.1 (Nat.cast_nonneg (a 0) (α := ℝ))]
  exact ⟨P,hp,hP,lower h hd hq hp hl hf hv hb (wide h hd hp hb hP)⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair

-- UnitSchedule

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

def nodes : ℕ → ℕ
  | 0 => 1100
  | 1 => 7700
  | 2 => 53900
  | 3 => 377300
  | 4 => 700000
  | _ => 18600000

def mult : ℕ → ℕ
  | 0 => 900
  | 1 => 530
  | 2 => 450
  | 3 => 415
  | 4 => 385
  | _ => 275

lemma schedule (hp : 0 < P) (hl : ∀ i, 1 ≤ L i)
    (hf : ∀ i, L i ≤ 750*P) (hv : ∏ i, L i = 562500*P) :
    LinearSchedule L (7000*P) (fun _ ↦ 6160000) (fun _ ↦ 91*P) (nodes 5) (mult 5*P+1) := by
  refine ⟨fun _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,?_,?_,?_⟩
  · norm_num [nodes]
  · simp [mult];omega
  intro ν hν S hS
  have hg (i : Option (Fin 2)) : 1 ≤ extDeg L (7000*P) i := by
    cases i <;> simp [extDeg,hl] <;> omega
  have hprod := (prod_le_prod_of_subset_of_one_le (subset_univ S) (fun i _ _ ↦ hg i))
  rw [Fintype.prod_option, show (∏ i, extDeg L (7000*P) (some i)) = 562500*P from hv] at hprod
  have hbig : 6 * (7000*P*(562500*P)) < 6160000 * (91*P+2).choose 2 := by
    nlinarith only [Five.choose_lower (91*P),show 0 < P^2 by positivity]
  rw [Fintype.card_fin] at hν ⊢
  interval_cases ν
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hS
    have ht : extDeg L (7000*P) i ≤ 7000*P := by
      cases i with
      | none => exact le_rfl
      | some i => exact (hf i).trans (by omega)
    norm_num [Nat.factorial]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 7000*P*(562500*P) at hprod
    rw [add_assoc, show (1:ℕ)+1 = 2 by rfl]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 7000*P*(562500*P) at hprod
    omega

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- UnitCost

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

def size (m N l : ℕ) : ℝ :=
  35 + 220001 * 0.694 + 7000 * (1+(l:ℝ)) + m*121 + N*3

lemma rate_le (hp : 0 < P) (hd : Module.finrank ℚ K = 1)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 220001*ρ*P)
    (hb : boxCost u L 0 ≤ 3*ρ*P) {N l : ℕ} (hn : (↑(N+1:ℕ):ℝ) ≤ 2.71^l) (m : ℕ) :
    rate 1 u L (562500*P) 1 (7000*P) Z (m*P) N (115*ρ) ≤ size m N l * (ρ*P) := by
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hP' := le_mul_of_one_le_left (Nat.cast_nonneg P) hρ
  have h2 : log (1 + (N:ℝ)) ≤ l := by
    simpa [add_comm] using Five.log_num (N+1) l hn (by omega)
  have h3 := Five.support hp
  rw [rate,hd,arch]
  simp only [Nat.cast_one,one_mul,div_one]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h3 ⊢
  unfold size
  linarith only [hP,hP',h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg P (α := ℝ)),
    mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg Z (α := ℝ)),hz,
    mul_le_mul_of_nonneg_left hP' (Nat.cast_nonneg m (α := ℝ)),
    mul_le_mul_of_nonneg_left hP' (Nat.cast_nonneg l (α := ℝ)),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N (α := ℝ))]

lemma count (hp : 0 < P) (hd : Module.finrank ℚ K = 1)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 220001*ρ*P) (hz' : 220000*ρ*P ≤ (Z:ℝ))
    (hb : boxCost u L 0 ≤ 3*ρ*P) :
    let A := rate 1 u L (562500*P) 1 (7000*P) Z (900*P) 1100 (115*ρ)
    2 * (log 5 + 2*A) * (1100 * (900*P + 2).choose 2:ℕ) <
      (Z:ℝ) * log 2 * (562500*P*(7000*P):ℕ) := by
  intro A
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 : log 5 + 2*A ≤ 660000 * (ρ*P) := by
    have hx := rate_le hp hd hρ hz hb (N := 1100) (l := 8) (by norm_num) 900
    norm_num [size] at hx
    change A ≤ _ at hx
    linarith only [hx,Five.log5.2,one_le_mul_of_one_le_of_one_le hρ hP]
  have h2 : (↑(1100 * (900*P+2).choose 2:ℕ):ℝ) ≤ 550*(902*(P:ℝ))^2 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (Five.choose_upper P hp)
    push_cast at *
    linarith only [h']
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    h2 (by positivity) (by positivity)) ?_
  have h3 := mul_le_mul hz' (show 0.693 ≤ log 2 by linarith [log_two_gt_d9])
    (by norm_num) (Nat.cast_nonneg Z)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (P:ℝ)),show 0 < ρ*(P:ℝ)^3 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- UnitSteps

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

def logCeil : ℕ → ℕ
  | 0 => 9
  | 1 => 11
  | 2 => 13
  | 3 => 15
  | _ => 19

lemma limits (i : ℕ) (hi : i < 5) :
    let S := size (mult (i+1)) (nodes (i+1)) (logCeil i)
    (↑(nodes (i+1)+1:ℕ):ℝ) ≤ 2.71^(logCeil i) ∧
    S + 7000 * 0.41 + 7000 * 0.82 < nodes i * ((mult i:ℝ) - mult (i+1)) * 0.79 ∧
    S + 7000 * 0.41 + (1 + 2 * nodes i * ((mult i:ℝ)+1)) * 0.41 ≤ 280000000 := by
  interval_cases i <;> norm_num [size,mult,nodes,logCeil]

lemma step (hp : 0 < P) (hd : Module.finrank ℚ K = 1)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 220001*ρ*P)
    (hb : boxCost u L 0 ≤ 3*ρ*P) (hq : log (normQ v) = 1.58*ρ)
    (hl : loss v p ≤ 0.41*ρ) (i : ℕ) (hi : i < 5) :
    let A := rate 1 u L (562500*P) 1 (7000*P) Z (mult (i+1)*P)
      (nodes (i+1)) (115*ρ) + (↑(7000*P:ℕ):ℝ) * loss v p
    A + (↑(7000*P:ℕ):ℝ) * (log (normQ v)/2) <
      (nodes i * (mult i*P+1-mult (i+1)*P):ℕ) * (log (normQ v)/2) ∧
    A + errorCost v p (nodes i) (mult i*P+1) ≤ 280000000 * (ρ*P) := by
  intro A
  obtain ⟨h0,h1,h2⟩ := limits i hi
  have hr := rate_le hp hd hρ hz hb h0 (mult (i+1))
  have ha : A ≤ (size (mult (i+1)) (nodes (i+1)) (logCeil i) + 7000 * 0.41)*(ρ*P) := by
    unfold A
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hr,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg P (α := ℝ))]
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  constructor
  · have hh : (↑(mult i*P:ℕ):ℝ) ≤ (↑(mult i*P+1-mult (i+1)*P):ℕ) +
        (↑(mult (i+1)*P:ℕ):ℝ) := by
      exact_mod_cast (show mult i*P ≤ mult i*P+1-mult (i+1)*P+mult (i+1)*P by omega)
    rw [hq]
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
    linarith only [ha,mul_lt_mul_of_pos_right h1 (by positivity : (0:ℝ) < ρ*P),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (nodes i:ℝ)*ρ by positivity),
      show 0 ≤ ρ*P by positivity]
  · have he : errorCost v p (nodes i) (mult i*P+1) ≤
        (1+2*(nodes i:ℝ)*(mult i+1:ℝ))*0.41*(ρ*P) := by
      unfold errorCost
      refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ),
        mul_le_mul_of_nonneg_left hP (show 0 ≤ (nodes i:ℝ)*ρ by positivity)]
    linarith only [ha,he,mul_le_mul_of_nonneg_right h2 (show 0 ≤ ρ*P by positivity)]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- FiveSteps

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

def logCeil : ℕ → ℕ
  | 0 => 9
  | 1 => 11
  | 2 => 13
  | 3 => 15
  | _ => 19

lemma limits (i : ℕ) (hi : i < 5) :
    let S := size (mult (i+1)) (nodes (i+1)) (logCeil i)
    (↑(nodes (i+1)+1:ℕ):ℝ) ≤ 2.71^(logCeil i) ∧
    S + 7000 * 0.41 + 7000 * 0.82 < nodes i * ((mult i:ℝ) - mult (i+1)) * 0.79 ∧
    S + 7000 * 0.41 + (1 + 2 * nodes i * ((mult i:ℝ)+1)) * 0.41 ≤ 1100000000 := by
  interval_cases i <;> norm_num [size,mult,nodes,logCeil]

lemma step (hp : 0 < P) (hd : Module.finrank ℚ K = 1)
    (hb : boxCost u L 0 ≤ 3*P) (hq : normQ v = 5)
    (hl : loss v p ≤ 0.41) (i : ℕ) (hi : i < 5) :
    let A := rate 1 u L (562500*P) 1 (7000*P) (220000*P) (mult (i+1)*P)
      (nodes (i+1)) 115 + (↑(7000*P:ℕ):ℝ) * loss v p
    A + (↑(7000*P:ℕ):ℝ) * (log (normQ v)/2) <
      (nodes i * (mult i*P+1-mult (i+1)*P):ℕ) * (log (normQ v)/2) ∧
    A + errorCost v p (nodes i) (mult i*P+1) ≤ 1100000000 * P := by
  intro A
  obtain ⟨h0,h1,h2⟩ := limits i hi
  have hr := rate_le hp hd hb h0 (mult (i+1))
  have ha : A ≤ (size (mult (i+1)) (nodes (i+1)) (logCeil i) + 7000 * 0.41)*P := by
    unfold A
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hr,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg P (α := ℝ))]
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  constructor
  · have hh : (↑(mult i*P:ℕ):ℝ) ≤ (↑(mult i*P+1-mult (i+1)*P:ℕ):ℝ) +
        (↑(mult (i+1)*P:ℕ):ℝ) := by
      exact_mod_cast (show mult i*P ≤ mult i*P+1-mult (i+1)*P+mult (i+1)*P by omega)
    rw [hq,Nat.cast_ofNat]
    have hu := mul_le_mul_of_nonneg_right (show log 5 / 2 ≤ 0.82 by linarith [log5.2])
      (Nat.cast_nonneg P (α := ℝ))
    have hb' := mul_le_mul_of_nonneg_left (show 0.79 ≤ log 5 / 2 by linarith [log5.1])
      (Nat.cast_nonneg (nodes i * (mult i*P+1-mult (i+1)*P)) (α := ℝ))
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hh hb' ⊢
    linarith only [ha,hu,hb',mul_lt_mul_of_pos_right h1 (by positivity : (0:ℝ) < P),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (nodes i) (α := ℝ))]
  · have he : errorCost v p (nodes i) (mult i*P+1) ≤
        (1+2*(nodes i:ℝ)*(mult i+1:ℝ))*0.41*P := by
      unfold errorCost
      refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
      push_cast
      linarith only [hP,mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (nodes i) (α := ℝ))]
    linarith only [ha,he,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg P (α := ℝ))]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five

-- FivePlan

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}

theorem field_data (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v = 5) :
    p^r = 1 ∧ loss v p ≤ 0.41 := by
  obtain ⟨f,hf,he⟩ := h.norm
  have hp : p = 5 := by
    have h5 : Nat.Prime 5 := by decide
    have hh : p ∣ 5 := hq ▸ he.symm ▸ (dvd_pow_self p hf.ne')
    exact (Nat.dvd_prime h5).mp hh |>.resolve_left h.prime.ne_one
  subst p
  have hr := h.depth_le
  rw [hd] at hr
  have hr' : r = 0 := by
    by_contra! he
    have := Nat.le_self_pow he 5
    omega
  have he := nat_local v (by decide : (5:ℕ) ≠ 0)
  rw [hd,Nat.cast_one,one_mul,Nat.cast_ofNat] at he
  refine ⟨by rw [hr',pow_zero],?_⟩
  norm_num [loss] at he ⊢
  linarith [log5.2]

theorem lower (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : normQ v = 5)
    (hp : 0 < P) (hl : ∀ i, 1 ≤ L i) (hf : ∀ i, L i ≤ 1500*P)
    (hv : ∏ i, L i = 2250000*P) (hb : boxCost u L 0 ≤ 3*P)
    (hw : ∃ i, L i < (t i).natAbs) :
    exp (-((1 + log (2*B*(1500*P)) / 115)*(1100000000*P))) ≤ ‖form v p r u t‖ := by
  obtain ⟨hr,hlo⟩ := field_data h hd hq
  have ho (i) : ord v (u i) = 0 := by
    have he := neg_log_eq v (h.nonzero i)
    rw [h.pair rfl i, log_one,neg_zero] at he
    exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (logQ_pos v).ne'
  have hc : (562500*P-1)*((orderWidth v u L + 1)*(normQ v-1)) < ∏ i, (L i+1) := by
    refine lt_of_lt_of_le ?_ (prod_le_prod (f := L) (g := fun i ↦ L i+1)
      (s := univ) (fun _ _ ↦ Nat.le_succ _))
    rw [hv,hq]
    simp [orderWidth,ho]
    omega
  have hfull : (2:ℕ).factorial * ∏ i, L i ≤ 24600000 * (91*P+1).choose 1 := by
    rw [hv,Nat.choose_one_right]
    norm_num [Nat.factorial]
    omega
  let Q : LinearPlan (s := 3) v u (1100000000*P) p r :=
    ⟨L,562500*P,by positivity,Or.inl hc,1500*P,by exact_mod_cast
      (show 1 ≤ 1500*P by omega),fun i ↦ by exact_mod_cast hf i,
      7000*P,1,le_rfl,115,by norm_num,220000*P,900*P,5,nodes,
      fun i ↦ mult i*P+1,rfl,by rw [hr]; exact count hp hd hb,
      fun i hi ↦ by
        rw [hr,Nat.add_sub_cancel,gain_large (v := v) (by omega) (Or.inl hd)]
        exact step hp hd hb hq hlo i hi,fun _ ↦ 24600000,fun _ ↦ 91*P,
      schedule hp hl hf hv,hfull⟩
  refine h.linear_pair rfl Q (by positivity) ?_
  obtain ⟨i,hi⟩ := hw
  refine ⟨i,hi.trans_le (Nat.le_mul_of_pos_left _ (show 0 < 24600000 by decide)),?_⟩
  change 2 * (7000*P*L i) < 24600000 * (91*P+1) * (t i).natAbs
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2*(7000*P))).trans_le
    (Nat.mul_le_mul_right _ (by omega))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Five

-- UnitPlan

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma residue_eq (hd : Module.finrank ℚ K = 1) (hp : p.Prime) (hvp : v (p:K) < 1)
    (hpq : p ≤ normQ v) : normQ v = p := by
  have hn := (discrete v (Nat.cast_ne_zero.mpr hp.ne_zero) hvp).trans (nat_local v hp.ne_zero)
  rw [hd,Nat.cast_one,one_mul] at hn
  have hq : 0 < normQ v := lt_trans Nat.zero_lt_one (normQ_gt v)
  exact le_antisymm (Nat.cast_le (α := ℝ) |>.mp
    ((log_le_log_iff (by positivity) (by have := hp.pos; positivity)).mp hn)) hpq

lemma field_data (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v) (he : log (normQ v) = 1.58*ρ) :
    p^r = 1 ∧ loss v p ≤ 0.41*ρ := by
  have he' := residue_eq hd h.prime h.prime_lt h.config.le
  rw [he'] at hq he
  have hr := h.depth_le
  rw [hd] at hr
  have hr' : r = 0 := by
    by_contra! he
    have := Nat.le_self_pow he p
    omega
  have h1 := nat_local v h.prime.ne_zero
  rw [hd,Nat.cast_one,one_mul,he] at h1
  refine ⟨by rw [hr',pow_zero],?_⟩
  have hp : (4:ℝ) ≤ ↑(p-1:ℕ) := by exact_mod_cast (show 4 ≤ p-1 by omega)
  have hρ := logQ_pos v
  rw [he',he] at hρ
  rw [loss,div_le_iff₀ (by linarith)]
  nlinarith

theorem lower (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v) (hv : ∀ i, v (1-u i) < 1)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ)
    (hp : 0 < P) (hl : ∀ i, 1 ≤ L i) (hf : ∀ i, L i ≤ 750*P)
    (hvol : ∏ i, L i = 562500*P) (hb : boxCost u L 0 ≤ 3*ρ*P)
    (hw : ∃ i, L i < (t i).natAbs) :
    exp (-((1 + log (2*B*(750*P)) / (115*ρ))*(280000000*(ρ*P)))) ≤ ‖form v p r u t‖ := by
  obtain ⟨hr,hlo⟩ := field_data h hd hq he
  let Z := ⌈220000*ρ*P⌉₊
  have hz' : 220000*ρ*P ≤ (Z:ℝ) := Nat.le_ceil _
  have hz : (Z:ℝ) ≤ 220001*ρ*P := by
    have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 220000*ρ*P by positivity),
      one_le_mul_of_one_le_of_one_le hρ hP]
  have hc : Capacity v u L (562500*P) := Or.inr ⟨hv,hvol ▸
    prod_le_prod (s := univ) (fun i _ ↦ Nat.le_succ (L i))⟩
  have hfull : (2:ℕ).factorial * ∏ i, L i ≤ 6160000 * (91*P+1).choose 1 := by
    rw [hvol,Nat.choose_one_right]
    norm_num [Nat.factorial]
    omega
  let Q : LinearPlan (s := 3) v u (280000000*(ρ*P)) p r :=
    ⟨L,562500*P,by positivity,hc,750*P,by exact_mod_cast
      (show 1 ≤ 750*P by omega),fun i ↦ by exact_mod_cast hf i,
      7000*P,1,le_rfl,115*ρ,by positivity,Z,900*P,5,nodes,
      fun i ↦ mult i*P+1,rfl,by rw [hr]; exact count hp hd hρ hz hz' hb,
      fun i hi ↦ by
        rw [hr,Nat.add_sub_cancel,gain_large (v := v) (by omega) (Or.inl hd)]
        exact step hp hd hρ hz hb he hlo i hi,fun _ ↦ 6160000,fun _ ↦ 91*P,
      schedule hp hl hf hvol,hfull⟩
  refine h.linear_pair rfl Q (by positivity) ?_
  obtain ⟨i,hi⟩ := hw
  refine ⟨i,hi.trans_le (Nat.le_mul_of_pos_left _ (show 0 < 6160000 by decide)),?_⟩
  change 2 * (7000*P*L i) < 6160000 * (91*P+1) * (t i).natAbs
  rw [← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2*(7000*P))).trans_le
    (Nat.mul_le_mul_right _ (by omega))
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- UnitBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma weight (h : LocalForm (s := 3) v u t B p r) (hd : Module.finrank ℚ K = 1)
    (hv : ∀ i, v (1-u i) < 1) (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ) (i : Fin 2) :
    let H := logHeight₁ (u i)
    let a := ⌈500*H/ρ⌉₊
    0 < a ∧ 500*H ≤ ρ*a ∧ ρ*a ≤ 502*H := by
  intro H a
  have hn : 1-u i ≠ 0 := sub_ne_zero.mpr (by simpa using
    (h.indep.not_root i 1 (by decide)).symm)
  have hh := (discrete v hn (hv i)).trans ((liouville v hn).trans (logHeight₁_sub_le _ _))
  rw [he,totalWeight_eq_finrank,hd,logHeight₁_one,Nat.cast_one] at hh
  have hf : ρ ≤ 2 * H := by unfold H; linarith [log_two_lt_d9]
  have h0 : 0 < ρ := by linarith
  have hp : 0 < 500*H/ρ := div_pos (by linarith) h0
  refine ⟨Nat.ceil_pos.mpr hp,?_,?_⟩
  · rw [mul_comm ρ];exact (div_le_iff₀ h0).mp (Nat.le_ceil _)
  · have h1 := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hp.le) h0
    rw [mul_add,mul_div_cancel₀ _ h0.ne'] at h1
    unfold a
    linarith only [h1,hf]

theorem local_lower (h : LocalForm (s := 3) v u t B p r)
    (hd : Module.finrank ℚ K = 1) (hq : 5 ≤ normQ v) (hv : ∀ i, v (1-u i) < 1)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ) :
    ∃ P : ℕ, 0 < P ∧ ρ^2*P ≤ 260000 * ∏ i, logHeight₁ (u i) ∧
    exp (-((1 + log (2*B*(750*P)) / (115*ρ))*(280000000*(ρ*P)))) ≤ ‖form v p r u t‖ := by
  let a := fun i ↦ ⌈500 * logHeight₁ (u i)/ρ⌉₊
  let L : Fin 2 → ℕ := ![750*a 1,750*a 0]
  let P := a 0 * a 1
  have hW (i) : 0 < a i ∧ 500 * logHeight₁ (u i) ≤ ρ*a i ∧
      ρ*a i ≤ 502 * logHeight₁ (u i) := weight h hd hv hρ he i
  have hp : 0 < P := Nat.mul_pos (hW _).1 (hW _).1
  have hP : ρ^2*P ≤ 260000 * ∏ i, logHeight₁ (u i) := by
    unfold P
    rw [Nat.cast_mul,Fin.prod_univ_two]
    have hx := mul_le_mul (hW 0).2.2 (hW 1).2.2 (by positivity) (by have := zero_le_logHeight₁ (u 0); positivity)
    linarith only [hx,mul_nonneg (zero_le_logHeight₁ (u 0)) (zero_le_logHeight₁ (u 1))]
  have hl (i) : 1 ≤ L i := by
    have h0 := (hW 0).1
    have h1 := (hW 1).1
    fin_cases i <;> simp [L] <;> omega
  have hf (i) : L i ≤ 750*P := by
    fin_cases i
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (hW 0).1)
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (hW 1).1)
  have hvol : ∏ i, L i = 562500*P := by
    simp [Fin.prod_univ_two,L,P]
    ring
  have hb : boxCost u L 0 ≤ 3*ρ*P := by
    simp [boxCost,Fin.sum_univ_two,L,P]
    linarith only [mul_le_mul_of_nonneg_left (hW 0).2.1 (Nat.cast_nonneg (a 1) (α := ℝ)),
      mul_le_mul_of_nonneg_left (hW 1).2.1 (Nat.cast_nonneg (a 0) (α := ℝ))]
  have hw : ∃ i, L i < (t i).natAbs := by
    by_contra! hn
    have hu : logHeight₁ (∏ i, u i ^ t i) ≤ boxCost u L 0 := by
      refine (logHeight₁_prod_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      simp only [logHeight₁_zpow,Pi.zero_apply,Nat.cast_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (zero_le_logHeight₁ _)
    have h1 := h.height
    rw [hd] at h1
    norm_num [scale,window,N,UnitFiniteProductEstimate.P] at h1
    have h2 : (1:ℝ) ≤ P := by exact_mod_cast hp
    linarith only [hP,h1,one_le_mul_of_one_le_of_one_le hρ h2,hb,hu,
      mul_le_mul_of_nonneg_right (le_self_pow₀ hρ (by decide : (2:ℕ) ≠ 0)) (Nat.cast_nonneg P)]
  exact ⟨P,hp,hP,lower h hd hq hv hρ he hp hl hf hvol hb hw⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- UnitConstants

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open Real
variable {q : ℕ} {B V R δ ρ : ℝ}

lemma A_three : 55000000000000 ≤ A 3 1 := by
  have he : 43 ≤ 16 * exp 1 := by linarith [exp_one_gt_d9]
  have hs : 1.6 ≤ sqrt 3 := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
  have hl : 1.6 ≤ log 6 := by
    rw [show (6:ℝ) = 2*2*(3/2) by norm_num,log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have h2 : 0.69 ≤ log 2 := by linarith [log_two_gt_d9]
  have hh : (43:ℝ)^8 * 3 * 1.6 * 1.6 * 0.69 ≤
      (16 * exp 1)^8 * 3 * sqrt 3 * log 6 * log 2 := by gcongr
  norm_num [A]
  linarith only [hh]

lemma M_three (hq : 5 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hV : 0 < V)
    (hR : R = 2000000*q*V) :
    76 + log R + log q ≤ log (M 3 1 q * P 3 1 V / δ) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hr : 0 < R := by rw [hR];positivity
  have he : exp 92 * R * q / 2000000 ≤ M 3 1 q * P 3 1 V / δ := by
    rw [le_div_iff₀ hδ,hR]
    norm_num [M,P]
    have hh : 1/2*((q:ℝ)^2) ≤ log 2 * (q:ℝ)^4 :=
      mul_le_mul half_log_two (pow_le_pow_right₀ hq' (by decide)) (by positivity) (by linarith [half_log_two])
    linarith only [mul_le_mul_of_nonneg_left hδ' (show 0 ≤ exp 92 * (q:ℝ)^2 * V by positivity),
      mul_le_mul_of_nonneg_right hh (mul_pos (exp_pos 92) hV).le,
      show 0 ≤ exp 92 * (q:ℝ)^2 * V by positivity]
  apply le_trans _ (log_le_log (by positivity) he)
  rw [log_div (by positivity) (by norm_num),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hr.ne',log_exp]
  have hh := Five.log_num 2000000 16 (by norm_num) (by decide)
  push_cast at hh
  linarith

lemma CP_three (hq : 5 ≤ q) (hV : 0 < V) (hR : R = 2000000*q*V)
    (hρ : 1 ≤ ρ) (he : log q = 1.58*ρ) :
    16000000 * (R/ρ) ≤ C 3 1 q * P 3 1 V := by
  norm_num [P,C]
  rw [he,hR]
  field_simp
  linarith [A_three]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair

-- SmallBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair
open Real
variable {B L V δ : ℝ} {R : ℕ}

variable {q : ℕ}
open Five

lemma constant (hq : 1 < q) : 55000000000000 ≤ C 3 1 q := by
  have hp : (1:ℝ) < q := by exact_mod_cast hq
  refine PrincipalPair.A_three.trans ?_
  unfold C
  rw [Nat.cast_one,one_pow,mul_one,le_div_iff₀ (log_pos hp)]
  exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    (A_pos (by decide) (by decide)).le

lemma main_log (hq : 1 < q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hr : 0 < R) (hv : (R:ℝ) ≤ 300000 * V) :
    76 + log R ≤ log (M 3 1 q * P 3 1 V / δ) := by
  have hr' : (0:ℝ) < R := by positivity
  have hV : 0 < V := by linarith
  have h1 : exp 92 * (R:ℝ) / 300000 ≤ M 3 1 q * P 3 1 V / δ := by
    rw [le_div_iff₀ hδ]
    norm_num [M,P]
    have hp : (1:ℝ) ≤ q := by exact_mod_cast hq.le
    have hx : 1/2 ≤ log 2 * (q:ℝ)^4 :=
      half_log_two.trans (le_mul_of_one_le_right (by linarith [half_log_two]) (one_le_pow₀ hp))
    linarith only [mul_le_mul_of_nonneg_left hδ' (mul_pos (exp_pos 92) hr').le,
      mul_le_mul_of_nonneg_left hv (exp_pos 92).le,mul_le_mul_of_nonneg_left hx
        (mul_pos (exp_pos 92) hV).le,mul_pos (exp_pos 92) hV]
  refine le_trans ?_ (log_le_log (by positivity) h1)
  rw [log_div (by positivity) (by norm_num),log_mul (by positivity) hr'.ne',log_exp]
  have hh := log_num 300000 16 (by norm_num) (by decide)
  push_cast at hh
  linarith only [hh]

lemma budget (hq : 1 < q) (hB : 1 ≤ B) (hL : 1 ≤ L) (hl : L ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hr : 0 < R) (hv : (R:ℝ) ≤ 300000 * V) :
    (1 + log (2*L*(1974*R)) / 80)*(2500000000*R) + log B ≤ U 3 1 q V B δ := by
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hV : 0 < V := by linarith
  have hc : 175000000 * (R:ℝ) ≤ C 3 1 q * P 3 1 V := by
    norm_num [P]
    linarith only [hv,mul_le_mul_of_nonneg_right (constant hq) hV.le,hV]
  have hp : 0 < P 3 1 V := by norm_num [P]; exact hV
  have hlog := logB_le (s := 3) (d := 1) (q := q) (by decide) (by decide)
    hq hB hδ hp
  have hm : C 3 1 q * P 3 1 V * (76+log R) ≤ U 3 1 q V B δ := by
    rw [U,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((main_log hq hδ hδ' hr hv).trans (le_max_right _ _)) hp.le).trans
      (le_max_left _ _)) (C_pos (by decide) (by decide) hq).le
  have hx := log_nonneg hB
  have hy := log_nonneg hr'
  have hz : log (2*L*(1974*R)) ≤ 9 + log B + log R := by
    have hh := log_num 3948 9 (by norm_num) (by decide)
    push_cast at hh
    rw [show 2*L*(1974*R) = 3948*L*R by ring,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by positivity) hl]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 + log B),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 76 + log R),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg R (α := ℝ)),hr',hm,hlog,hx,
    mul_le_mul_of_nonneg_right hr' hx,mul_nonneg hy (Nat.cast_nonneg R (α := ℝ))]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SmallPair

-- UnitBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
open Real
variable {q : ℕ} {B V R δ ρ : ℝ}

theorem budget (hq : 5 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hB : 1 ≤ B) (hV : 0 < V)
    (hR : R = 2000000*q*V) (hρ : 1 ≤ ρ) (he : log q = 1.58*ρ) (hR' : 1 ≤ R/ρ) :
    100000*R + (1 + (8 + log B + 2*log R)/115)*(280000000*(R/ρ)) + log (B*R)
      ≤ U 3 1 q V B δ := by
  have hp : 0 < P 3 1 V := by norm_num [P];exact hV
  have hq' : 1 < q := by omega
  have hρ' : 0 < ρ := by linarith
  have hr : 1 ≤ R := by linarith [(le_div_iff₀ hρ').mp hR']
  have hb := logB_le (by decide : 2 ≤ 3) (by decide : 0 < 1) hq' hB hδ hp
  have hm : C 3 1 q * P 3 1 V * (76+log R+log q) ≤ U 3 1 q V B δ := by
    rw [U,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((M_three hq hδ hδ' hV hR).trans (le_max_right _ _)) hp.le).trans
      (le_max_left _ _)) (C_pos (by decide) (by decide) hq').le
  have hc := CP_three hq hV hR hρ he
  have hb₀ := log_nonneg hB
  have hr₀ := log_nonneg hr
  have hq₀ := log_natCast_nonneg q
  have h1 := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 + log B)).trans hb
  have h2 := (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 76 + log R + log q)).trans hm
  have h3 : R/ρ * log q = 1.58*R := by rw [he];field_simp
  rw [log_mul (by positivity) (by positivity)]
  have hl := log_nonneg hB
  have hl' := log_nonneg hr
  linarith only [h1,h2,h3,hl,hl',hR',hr,
    mul_le_mul_of_nonneg_right hR' hl,mul_le_mul_of_nonneg_right hR' hl']

lemma plan_cost {L : ℝ} {P : ℕ} (hP : 0 < P)
    (hρ : 1 ≤ ρ) (hR : ρ^2*P ≤ R) (hL : 1 ≤ L) (hb : L ≤ B*R) :
    (1 + log (2*L*(750*P))/(115*ρ))*(280000000*(ρ*P)) ≤
      (1 + (8 + log B + 2*log R)/115)*(280000000*(R/ρ)) := by
  have h1 : ρ*P ≤ R/ρ := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 : (P:ℝ) ≤ R := (le_mul_of_one_le_left (Nat.cast_nonneg P) (one_le_pow₀ hρ)).trans hR
  have hr : 0 < R := lt_of_lt_of_le (by positivity) h2
  have hB : 0 < B := pos_of_mul_pos_left (hL.trans_lt' one_pos |>.trans_le hb) hr.le
  have h3 : 0 ≤ log (2*L*(750*P)) := log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith)
      (by have hh : (1:ℝ) ≤ P := by exact_mod_cast hP
          linarith))
  have hh : log (2*L*(750*P)) ≤ 8 + log B + 2*log R := by
    have hv := Five.log_num 1500 8 (by norm_num) (by decide)
    push_cast at hv
    rw [show 2*L*(750*(P:ℝ))=1500*L*P by ring,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity)]
    have hx := log_le_log (by positivity) hb
    rw [log_mul hB.ne' hr.ne'] at hx
    linarith [log_le_log (by positivity) h2]
  exact mul_le_mul (add_le_add le_rfl (div_le_div₀ (h3.trans hh) hh (by norm_num) (by linarith)))
    (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    (by have := h3.trans hh; positivity)

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.PrincipalPair
