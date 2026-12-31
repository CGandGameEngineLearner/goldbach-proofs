import Mathlib
import Conjectures.ArxivProblems.PowerDifferenceRigidity
import Conjectures.ArxivProblems.PaleyCliqueGap.Charts

/-!
# A spectral window for power-preserving maps
The obstruction combines the public rigidity theorem with projective interpolation.
The reduction from cliques does not require all the binomial entries to be units.
-/

namespace PrimePowerCliques

open Polynomial Finset

variable {E : Type*} [Field E] [Fintype E] {p : ℕ} [Fact p.Prime] [CharP E p]

/- Root extraction criterion in a cyclic multiplicative group. -/
omit [Fact p.Prime] [CharP E p] in
lemma extract {m t : ℕ} (ht : 0 < t)
    (hcard : Fintype.card E - 1 = m * t) {x : E} (hx : x ≠ 0) (he : x ^ t = 1) :
    ∃ z : E, x = z ^ m := by
  let u : Eˣ := Units.mk0 x hx
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  obtain ⟨n, hn⟩ : u ∈ Submonoid.powers g := by rw [mem_powers_iff_mem_zpowers]; exact hg u
  change g ^ n = u at hn
  have hu : u ^ t = 1 := by
    apply Units.ext
    simpa [u] using he
  have hd : m * t ∣ n * t := by
    rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_units,
      ← orderOf_eq_card_of_forall_mem_zpowers hg]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [pow_mul, hn, hu]
  obtain ⟨r, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right ht hd
  refine ⟨(g : E) ^ r, ?_⟩
  rw [← pow_mul, mul_comm r m]
  simpa [u] using congrArg Units.val hn.symm

end PrimePowerCliques

namespace PowerDifferences

open Polynomial Finset Lagrange PairedCharts

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {x y : ι → K} {d : ℕ}

noncomputable def residual (s : Finset ι) (x : ι → K) (d : ℕ) (c : K) (P : K[X]) : K[X] :=
  act s x (fun i => nodalWeight s x i * P.eval (x i)) d - C c * P

lemma residual_linear (P Q : K[X]) (a c : K) :
    residual s x d c (P - C a * Q) = residual s x d c P - C a * residual s x d c Q := by
  unfold residual act
  simp only [eval_sub, eval_mul, eval_C, mul_sub, map_sub, C_mul, sub_mul, sum_sub_distrib]
  rw [Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm]
  ring

lemma residual_top (hx : Set.InjOn x ↑s) (hs : s.card = d + 1)
    (c : K) (P : K[X]) (hP : P.natDegree ≤ d) :
    (residual s x d c P).natDegree ≤ P.natDegree ∧
    (residual s x d c P).coeff P.natDegree =
      (entry K d P.natDegree - c) * P.leadingCoeff := by
  obtain ⟨hb, h⟩ := triangular hx hs P hP
  constructor
  · exact (natDegree_sub_le _ _).trans (max_le hb <| natDegree_C_mul_le _ _)
  · rw [residual, coeff_sub, h, coeff_C_mul, coeff_natDegree, sub_mul]

lemma residual_drop (hx : Set.InjOn x ↑s) (hs : s.card = d + 1)
    (P : K[X]) (hP : P.natDegree ≤ d) (hp : 0 < P.natDegree) :
    (residual s x d (entry K d P.natDegree) P).natDegree < P.natDegree := by
  obtain ⟨hb, h⟩ := residual_top hx hs (entry K d P.natDegree) P hP
  apply lt_of_le_of_ne hb
  intro he
  rw [sub_self, zero_mul] at h
  have hzero : (residual s x d (entry K d P.natDegree) P).leadingCoeff = 0 := by
    rw [← coeff_natDegree, he]
    exact h
  rw [leadingCoeff_eq_zero.mp hzero, natDegree_zero] at he
  omega

/-- Pick an eigenvector modulo constants without a simplicity assumption on
the eigenvalue. A nonconstant residual of least degree would reduce further. -/
theorem eigen_mod_constants (hx : Set.InjOn x ↑s) (hs : s.card = d + 1)
    {h : ℕ} (hh : 0 < h) (hd : h ≤ d) :
    ∃ P : K[X], 0 < P.natDegree ∧ P.natDegree ≤ h ∧
      (residual s x d (entry K d h) P).natDegree = 0 := by
  classical
  let c := entry K d h
  let R := residual s x d c
  let good (i : ℕ) := ∃ P : K[X], 0 < P.natDegree ∧ P.natDegree ≤ h ∧
    (R P).natDegree < P.natDegree ∧ (R P).natDegree = i
  have hex : ∃ i, good i := by
    refine ⟨_, X ^ h, by simpa, by simp, ?_, rfl⟩
    simpa only [natDegree_X_pow] using
      residual_drop hx hs (X^h) (by simpa) (by simpa)
  obtain ⟨P, hP, hPh, hlt, hfind⟩ := Nat.find_spec hex
  refine ⟨P, hP, hPh, ?_⟩
  change (R P).natDegree = 0
  by_contra h0
  let Q := R P
  have hq : 0 < Q.natDegree := Nat.pos_of_ne_zero h0
  let a := entry K d Q.natDegree - c
  have he : R (Q - C a * P) = residual s x d (entry K d Q.natDegree) Q := by
    rw [show R = residual s x d c from rfl, residual_linear]
    change residual s x d c Q - C a * Q = _
    rw [residual, residual, show a = entry K d Q.natDegree - c from rfl, C_sub]
    ring
  have hlow : (R (Q - C a * P)).natDegree < Q.natDegree := by
    rw [he]
    exact residual_drop hx hs Q (hlt.le.trans (hPh.trans hd)) hq
  have hstep : Q.natDegree ≤ (Q - C a * P).natDegree ∧ (Q - C a * P).natDegree ≤ h := by
    by_cases ha : a = 0
    · simp [ha, show Q.natDegree ≤ h from hlt.le.trans hPh]
    have h' : Q.natDegree < (C a * P).natDegree := by rw [natDegree_C_mul ha]; exact hlt
    rw [natDegree_sub_eq_right_of_natDegree_lt h', natDegree_C_mul ha]
    exact ⟨hlt.le,hPh⟩
  apply Nat.find_min hex (m := (R (Q - C a * P)).natDegree) (by rw [← hfind]; exact hlow)
  exact ⟨_, hq.trans_le hstep.1, hstep.2, hlow.trans_le hstep.1, rfl⟩


/-- Transfer an eigenvector through the weighted evaluation isomorphism.
The spectrum bounds its degree in the second set of coordinates. -/
theorem window_relation (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : s.card = d + 1) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d)
    {h r : ℕ} (hh : 0 < h) (hd : h ≤ d)
    (hc : ∀ j ≤ d, entry K d j = entry K d h → j ≤ r) :
    Separated s x y r := by
  obtain ⟨P, hP, hPh, hP₀⟩ := eigen_mod_constants hx hs hh hd
  let c := entry K d h
  let v (i : ι) := P.eval (x i)
  let Q := interpolate s y v
  have he (i : ι) (hi : i ∈ s) : Q.eval (y i) = P.eval (x i) :=
    eval_interpolate_at_node v hy hi
  have hQd : Q.natDegree ≤ d := by
    apply natDegree_le_iff_degree_le.mpr
    simpa only [hs, Nat.add_sub_cancel] using degree_interpolate_le v hy
  have hQ : 0 < Q.natDegree := by
    by_contra! h
    have h₁ : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have h₂ : P = C (Q.coeff 0) := by
      apply eq_of_degrees_lt_of_eval_index_eq s hx
      · exact small_degree (by omega)
      · exact small_degree (by rw [natDegree_C]; omega)
      intro i hi
      rw [← he i hi]
      simp [congrArg (eval (y i)) h₁]
    rw [h₂, natDegree_C] at hP
    omega
  obtain ⟨ha, htop⟩ := residual_top hy hs c Q hQd
  have hR : residual s y d c Q = residual s x d c P := by
    apply eq_of_degrees_lt_of_eval_index_eq s hy
    · exact small_degree (by omega)
    · exact small_degree (by rw [show c = entry K d h from rfl, hP₀]; omega)
    intro j hj
    have hR₀ : residual s x d c P = C ((residual s x d c P).coeff 0) :=
      eq_C_of_natDegree_eq_zero hP₀
    rw [show (residual s x d c P).eval (y j) =
        (residual s x d c P).eval (x j) by
          conv_lhs => rw [hR₀, eval_C]
          conv_rhs => rw [hR₀, eval_C]]
    simp only [residual, eval_sub, eval_mul, eval_C, eval_act, he j hj]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [hp i hi j hj, he i hi, weights_preserved hx hy hs hb hp i hi]
  have hz : (residual s y d c Q).natDegree < Q.natDegree := by
    rw [hR, show c = entry K d h from rfl, hP₀]
    exact hQ
  rw [coeff_eq_zero_of_natDegree_lt hz] at htop
  have hQ₀ : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun e => by simp [e] at hQ
  have hj := sub_eq_zero.mp ((mul_eq_zero.mp htop.symm).resolve_right hQ₀)
  exact ⟨P, Q, hP, hPh.trans (hc h hd rfl), hQ, hc _ hQd hj, fun i hi => (he i hi).symm⟩

omit [DecidableEq ι] in
lemma reciprocal_inj (hx : Set.InjOn x ↑s) (t : ι) :
    Set.InjOn (fun i => (x i - x t)⁻¹) ↑s := fun _ hi _ hj e =>
  hx hi hj (sub_left_inj.mp (inv_injective e))

omit [DecidableEq ι] in
lemma reciprocal_power (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d)
    {t : ι} (ht : t ∈ s) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
    ((y i - y t)⁻¹ - (y j - y t)⁻¹)^d = ((x i - x t)⁻¹ - (x j - x t)⁻¹)^d := by
  by_cases hit : i = t
  · subst i
    simp only [sub_self, inv_zero, zero_sub]
    rw [← neg_one_mul, ← neg_one_mul ((x j - x t)⁻¹), mul_pow, mul_pow, inv_pow, inv_pow,
      hp j hj t ht]
  by_cases hjt : j = t
  · subst j
    simp only [sub_self, inv_zero, sub_zero, inv_pow, hp i hi t ht]
  have he {a b c : K} (h : a ≠ c) (h' : b ≠ c) :
      (a-c)⁻¹ - (b-c)⁻¹ = (b-a) / ((a-c) * (b-c)) := by
    have ht₁ := sub_ne_zero.mpr h
    have ht₂ := sub_ne_zero.mpr h'
    field_simp
    ring
  rw [he (hy.ne hi ht hit) (hy.ne hj ht hjt), he (hx.ne hi ht hit) (hx.ne hj ht hjt),
    div_pow, div_pow, mul_pow, mul_pow, hp j hj i hi, hp i hi t ht, hp j hj t ht]

/-- One spectral value confined to a short initial interval forces affinity.
Its multiplicity in the interval may be arbitrary. -/
theorem affine_window (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s) (hs : d + 1 ≤ s.card)
    (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j) ^ d = (x i - x j) ^ d)
    {h r : ℕ} (hh : 0 < h) (hd : h ≤ d)
    (hc : ∀ j ≤ d, entry K d j = entry K d h → j ≤ r)
    (hn : 2 * r^2 < s.card) (hchar : ∀ i : ℕ, 0 < i → i ≤ r → (i : K) ≠ 0) :
    ∃ a b : K, a ^ d = 1 ∧ ∀ i ∈ s, y i = a * x i + b := by
  by_cases he : s.card = d + 1
  · have hchart : Pointed s x y r := by
      intro t ht
      obtain ⟨F,G,hF,hFr,hG,hGr,hv⟩ := window_relation (reciprocal_inj hx t)
        (reciprocal_inj hy t) he hb (reciprocal_power hx hy hp ht) hh hd hc
      exact ⟨F, G, hF, hFr, hG, hGr, fun i hi => hv i (mem_filter.mp hi).1⟩
    obtain ⟨a, b, _, hl⟩ := affine hx hy hn hchar (window_relation hx hy he hb hp hh hd hc) hchart
    refine ⟨a,b,?_,hl⟩
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < s.card by omega)
    have eq := hp i hi j hj
    rw [hl i hi, hl j hj, add_sub_add_right_eq_sub, ← mul_sub, mul_pow] at eq
    apply mul_right_cancel₀ (pow_ne_zero d (sub_ne_zero.mpr (hx.ne hi hj hij)))
    rwa [one_mul]
  exact affine_of_surplus hx hy (hh.trans_le hd) (by omega) hb hp

end PowerDifferences

namespace SquareFields

open Polynomial Finset PowerDifferences

variable {E : Type*} [Field E] [Fintype E] {q : ℕ}

/-- A direct count of fixed points in a field of square order. -/
lemma fixed (h : Fintype.card E = q ^ 2) (hq : 1 < q) :
    ∃ T : Finset E, T.card = q ∧ ∀ z ∈ T, z ^ q = z := by
  classical
  let f := (X : E[X])^q - X
  have hd : f ∣ X ^ Fintype.card E - X := by
    rw [h, pow_two, pow_mul, ← sub_add_sub_cancel _ (X^q) X]
    exact dvd_add (sub_dvd_pow_sub_pow _ _ _) dvd_rfl
  have hn : (X : E[X]) ^ Fintype.card E - X ≠ 0 :=
    X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hle := roots.le_of_dvd hn hd
  rw [FiniteField.roots_X_pow_card_sub_X] at hle
  have hsp : (X ^ Fintype.card E - X : E[X]).Splits := by
    rw [← Nat.card_eq_fintype_card]
    exact splits_X_pow_nat_card_sub_X
  refine ⟨f.roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_of_le hle univ.nodup),
      splits_iff_card_roots.mp (hsp.of_dvd hn hd)]
    exact natDegree_X_pow_sub_X hq
  intro z hz
  have hz' := (mem_roots (X_pow_sub_X_ne_zero (R := E) hq)).mp (Multiset.mem_toFinset.mp hz)
  simpa only [IsRoot, eval_sub, eval_X, eval_pow, sub_eq_zero] using hz'

lemma line_lower (ho : Fintype.card E = q ^ 2) (hq : 1 < q)
    (σ : E →+* E) (hσ : ∀ x, σ x = x^q)
    {a b u v : E} {S : Finset E}
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (hf : ∀ x ∈ S, σ x = a * x + b)
    (hall : ∀ z : E, σ z = a * z + b → z ∈ S) :
    q ≤ S.card := by
  classical
  obtain ⟨T, hT, ht⟩ := fixed ho hq
  let line (c : E) := v + c * (u-v)
  have hi : Function.Injective line := fun _ _ h =>
    mul_right_cancel₀ (sub_ne_zero.mpr hne) (add_left_cancel h)
  have hs : T.image line ⊆ S := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    apply hall
    dsimp only [line]
    rw [map_add, map_mul, map_sub, hσ c, ht c hc, hf u hu, hf v hv]
    ring
  simpa only [card_image_of_injective T hi, hT] using card_le_card hs

omit [Fintype E] in
lemma characteristic {p t : ℕ} (hp : p.Prime) (h : Nat.card E = p^t) :
    CharP E p := by
  have : Finite E := (Nat.card_pos_iff.mp (h ▸ (pow_pos hp.pos t : 0 < p^t))).2
  let := Fintype.ofFinite E
  obtain ⟨m, hm, hm'⟩ := FiniteField.card E (ringChar E)
  rw [Nat.card_eq_fintype_card, hm'] at h
  have he : ringChar E = p := (Nat.prime_dvd_prime_iff_eq hm hp).mp
    (hm.dvd_of_dvd_pow (show ringChar E ∣ p^t by rw [← h]; exact dvd_pow_self _ m.ne_zero))
  rw [← he]
  exact ringChar.charP E

lemma conjugation (ho : Fintype.card E = q^2) (hq : IsPrimePow q) :
    ∃ σ : E →+* E, ∀ x, σ x = x^q := by
  obtain ⟨p, t, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  let : Fact p.Prime := ⟨hp⟩
  have : CharP E p := characteristic (t := t*2) hp (by
    rw [Nat.card_eq_fintype_card, ho, pow_mul])
  exact ⟨iterateFrobenius E p t, fun x => iterateFrobenius_def p t x⟩

def Window (E : Type*) [Field E] (d : ℕ) : Prop :=
  ∃ h r : ℕ, 0 < h ∧ h ≤ d ∧ 2 * r^2 < d+1 ∧
    (∀ j ≤ d, entry E d j = entry E d h → j ≤ r) ∧
    ∀ i : ℕ, 0 < i → i ≤ r → (i : E) ≠ 0

def Resonant (E : Type*) [Field E] (d : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ k < d ∧ d + 1 ≤ k ^ 2 ∧
    ∀ j : ℕ, 0 < j → j*k ≤ d → entry E d (j*k) = entry E d j

lemma obstruction {d : ℕ} (ho : Fintype.card E = q^2) (σ : E →+* E)
    (hσ : ∀ x, σ x = x^q) (hd : 0 < d) (hb : ∀ j ≤ d, (d.choose j : E) ≠ 0)
    {S : Finset E} (hs : d+1 ≤ S.card)
    (hp : ∀ i ∈ S, ∀ j ∈ S, (σ i - σ j) ^ d = (i-j) ^ d)
    (hna : ¬ ∃ a b : E, a^d = 1 ∧ ∀ x ∈ S, σ x = a*x + b) :
    S.card = d+1 ∧ Resonant E d ∧ ¬ Window E d := by
  classical
  obtain ⟨hc, F, hv, hk, hkd, ht⟩ :=
    (Conjectures.ArxivProblems.PowerDifferenceRigidity d hd hb S σ hs hp).resolve_left hna
  refine ⟨hc, ⟨F.natDegree, hk, hkd, ?_, ht⟩, ?_⟩
  · by_contra! hlow
    let G := (F.map σ).comp F
    have hG : G.natDegree = F.natDegree ^ 2 := by
      rw [pow_two, natDegree_comp, natDegree_map]
    have he : G = X := by
      refine eq_of_degrees_lt_of_eval_finset_eq S
        (small_degree (by omega)) (small_degree (by rw [natDegree_X]; omega)) ?_
      intro x hx
      change ∀ i ∈ S, F.eval i = σ i at hv
      rw [eval_comp, hv x hx, eval_X, eval_map_apply, hv x hx, hσ, hσ,
        ← pow_mul, ← pow_two, ← ho, FiniteField.pow_card]
    rw [he, natDegree_X, pow_two] at hG
    nlinarith
  · rintro ⟨h, r, hh, hd', hn, he, hi⟩
    exact hna (affine_window (s := S) Function.injective_id.injOn σ.injective.injOn
      hs hb hp hh hd' he (hn.trans_le hs) hi)

/-- An oversized maximal power clique yields a nonaffine power correspondence. -/
theorem power_reduction {m d : ℕ} (ho : Fintype.card E = q^2)
    (hq : IsPrimePow q) (hm : 1 < m) (hmd : m*d = q+1)
    (S : Finset E)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z : E, x-y = z^m)
    (hmax : ∀ T : Finset E, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ z : E, x-y = z^m) →
      S ⊆ T → T = S) (hs : S.card < q) (h : d+1 ≤ S.card) :
    ∃ σ : E →+* E, (∀ x, σ x = x^q) ∧
    (∀ i ∈ S, ∀ j ∈ S, (σ i - σ j)^d = (i-j)^d) ∧
    ¬ ∃ a b : E, a^d = 1 ∧ ∀ x ∈ S, σ x = a*x + b := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hmd
  have hq₁ : 1 < q := by omega
  obtain ⟨σ,hσ⟩ := conjugation ho hq
  have hsize : Fintype.card E - 1 = m * ((q-1)*d) := by
    rw [ho, mul_left_comm, hmd]
    zify [show 1 ≤ q ^ 2 by exact Nat.one_le_pow _ _ (by omega), show 1 ≤ q by omega]
    ring
  have hstep : (q-1)*d + d = q*d := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))]
  have hpow (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) :
      (σ x - σ y)^d = (x-y)^d := by
    rw [← map_sub, hσ, ← pow_mul, ← hstep, pow_add]
    rcases eq_or_ne x y with rfl | hxy
    · simp [hd.ne']
    obtain ⟨z,hz⟩ := hS _ hx _ hy hxy
    have hn : z ≠ 0 := by
      intro e
      rw [e, zero_pow (by omega)] at hz
      exact hxy (sub_eq_zero.mp hz)
    rw [hz, ← pow_mul z m, ← hsize, FiniteField.pow_card_sub_one_eq_one _ hn, one_mul]
  refine ⟨σ,hσ,hpow,?_⟩
  rintro ⟨a,b,ha,hf⟩
  let T := univ.filter (fun z : E => σ z = a*z+b)
  have hT (z : E) : z ∈ T ↔ σ z = a*z+b := by simp [T]
  have hTS : T = S := by
    apply hmax T _ (fun z hz => (hT z).mpr (hf z hz))
    intro x hx y hy hxy
    apply PrimePowerCliques.extract (Nat.mul_pos (Nat.sub_pos_of_lt hq₁) hd)
      hsize (sub_ne_zero.mpr hxy)
    apply mul_right_cancel₀ (pow_ne_zero d (sub_ne_zero.mpr hxy))
    rw [one_mul, ← pow_add, hstep, pow_mul, ← hσ, map_sub,
      (hT x).mp hx, (hT y).mp hy, add_sub_add_right_eq_sub, ← mul_sub, mul_pow, ha, one_mul]
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  exact hs.not_ge (line_lower ho hq₁ σ hσ hu hv hne hf (fun z hz => hTS ▸ (hT z).mpr hz))

/-- Spectral obstruction to an oversized nonmaximum maximal power clique
in a field of square order. The characteristic need not be the square root. -/
theorem power_clique {m d : ℕ} (ho : Fintype.card E = q^2)
    (hq : IsPrimePow q) (hm : 1 < m) (hmd : m*d = q+1)
    (hb : ∀ j ≤ d, (d.choose j : E) ≠ 0) (S : Finset E)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z : E, x-y = z^m)
    (hmax : ∀ T : Finset E, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ z : E, x-y = z^m) →
      S ⊆ T → T = S) (hs : S.card < q) (h : d+1 ≤ S.card) :
    S.card = d+1 ∧ Resonant E d ∧ ¬ Window E d := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hmd
  obtain ⟨σ,hσ,hpow,hna⟩ := power_reduction ho hq hm hmd S hS hmax hs h
  exact obstruction ho σ hσ hd hb h hpow hna

/-- The full Paley membership and maximality conditions. -/
def Gap (E : Type*) [Field E] (q : ℕ) : Prop :=
  let C := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)
  ∀ S : Finset E, C S → (∀ T, C T → S ⊆ T → T=S) →
    ¬ ((q+q % 4)/2 < S.card ∧ S.card < q)

/-- The entire residual arithmetic test takes place in the prime field. -/
theorem gap_of_test {p d : ℕ} [Fact p.Prime] [CharP E p]
    (ho : Fintype.card E = q^2) (hq : IsPrimePow q) (hd : 2*d = q+1)
    (hb : ∀ j ≤ d, ¬ p ∣ d.choose j)
    (hpass : q % 4 = 3 ∨ ¬ Resonant (ZMod p) d ∨ Window (ZMod p) d) :
    Gap E q := by
  classical
  intro S hS hmax h
  have hge : d+1 ≤ S.card := by omega
  have hp : ∀ j ≤ d, (d.choose j : E) ≠ 0 :=
    fun j hj he => hb j hj ((CharP.cast_eq_zero_iff E p _).mp he)
  obtain ⟨hc,hr,hw⟩ := power_clique ho hq (by decide : 1 < 2) hd hp S
    (fun x hx y hy e => (isSquare_iff_exists_sq _).mp (hS x hx y hy e))
    (fun T ht => hmax T (fun x hx y hy e => (isSquare_iff_exists_sq _).mpr (ht x hx y hy e)))
    h.2 hge
  let f := ZMod.castHom (dvd_refl p) E
  have he (j k : ℕ) : entry E d j = entry E d k ↔ entry (ZMod p) d j = entry (ZMod p) d k := by
    rw [← f.injective.eq_iff]
    simp only [entry, map_mul, map_pow, map_neg, map_one, map_natCast]
  rcases hpass with h₃ | hnr | hwin
  · omega
  · obtain ⟨k,hk,hk',hk'',ht⟩ := hr
    exact hnr ⟨k,hk,hk',hk'', fun j hj h' => (he _ _).mp (ht j hj h')⟩
  · obtain ⟨i,r,hi,hi',hn,ht,hp'⟩ := hwin
    refine hw ⟨i,r,hi,hi',hn, fun j hj e => ht j hj ((he _ _).mp e), ?_⟩
    intro j hj hj' e
    apply hp' j hj hj'
    apply f.injective
    rw [map_zero, map_natCast, e]

theorem prime_gap (ho : Fintype.card E = q^2) [hq : Fact q.Prime] (hodd : Odd q)
    (hpass : q % 4 = 3 ∨ ¬ Resonant (ZMod q) ((q+1)/2) ∨ Window (ZMod q) ((q+1)/2)) :
    Gap E q := by
  have : CharP E q := characteristic (t := 2) hq.out (by rwa [Nat.card_eq_fintype_card])
  have hp := hq.out.one_lt
  have he := Nat.odd_iff.mp hodd
  apply gap_of_test ho hq.out.isPrimePow (by omega : 2*((q+1)/2)=q+1) _ hpass
  intro i hi hdv
  have hd : q ∣ ((q+1)/2).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hi]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdv _) _
  have := hq.out.dvd_factorial.mp hd
  omega

theorem prime_three_mod_four (ho : Fintype.card E = q^2) (hq : q.Prime) (hr : q % 4 = 3) :
    Gap E q := by
  have : Fact q.Prime := ⟨hq⟩
  exact prime_gap ho (Nat.odd_iff.mpr (by omega)) (Or.inl hr)

theorem gap_nine (ho : Fintype.card E = 9^2) : Gap E 9 := by
  have : CharP E 3 := characteristic (t := 4) Nat.prime_three (by
    rw [Nat.card_eq_fintype_card, ho]; decide)
  have hp : IsPrimePow 9 := (isPrimePow_nat_iff _).mpr ⟨3,2,Nat.prime_three,by decide,rfl⟩
  refine gap_of_test (p := 3) (d := 5) ho hp rfl ?_ (Or.inr (Or.inl ?_))
  · intro i hi
    interval_cases i <;> decide
  · rintro ⟨k,hk,hk',hk'',ht⟩
    have he := ht 1 (by decide) (by omega)
    interval_cases k
    · norm_num at hk''
    · revert he; decide
    · revert he; decide

end SquareFields

namespace SquareFields

open Finset

variable {E K : Type*} [Field E] [Field K] {q d : ℕ}

/-- A correspondence between two coordinates descends along a field embedding,
as soon as there are two distinct abscissas. -/
theorem descend (φ : E →+* K) {S : Finset E} (hs : 1 < S.card) {y : E → E}
    {a b : K} (ha : a^d = 1) (he : ∀ i ∈ S, φ (y i) = a * φ i + b) :
    ∃ c t : E, c^d = 1 ∧ ∀ i ∈ S, y i = c*i+t := by
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp hs
  let c := (y u - y v) / (u - v)
  let t := y v - c*v
  have hc : φ c = a := by
    unfold c
    rw [map_div₀, map_sub, map_sub, he u hu, he v hv, add_sub_add_right_eq_sub, ← mul_sub, mul_div_cancel_right₀]
    exact sub_ne_zero.mpr (φ.injective.ne hne)
  have ht : φ t = b := by
    simp only [t, map_sub, map_mul, hc, he v hv, add_sub_cancel_left]
  refine ⟨c,t,φ.injective ?_,fun i hi => φ.injective ?_⟩
  · rw [map_pow, hc, ha, map_one]
  · rw [he i hi, map_add, map_mul, hc, ht]

variable [Fintype E]

/-- Transport a hypothetical gap to any extension field. -/
theorem exceptional (φ : E →+* K) (ho : Fintype.card E = q^2) (hq : IsPrimePow q)
    (hd : 2*d = q+1) (hbad : ¬ Gap E q) :
    ∃ s : Finset K, (q+q % 4)/2 < s.card ∧ s.card < q ∧
      (∀ z ∈ s, (z^q)^q = z) ∧
      (∀ z ∈ s, ∀ w ∈ s, (z-w)^d = (z^q-w^q)^d) ∧
      ¬ ∃ a b : K, a^d = 1 ∧ ∀ z ∈ s, z^q = a*z+b := by
  classical
  by_contra hnone
  apply hbad
  intro S hS hmax h
  obtain ⟨σ,hσ,hpow,hna⟩ := power_reduction ho hq (by decide : 1 < 2) hd S
    (fun x hx y hy e => (isSquare_iff_exists_sq _).mp (hS x hx y hy e))
    (fun T ht => hmax T (fun x hx y hy e => (isSquare_iff_exists_sq _).mpr (ht x hx y hy e)))
    h.2 (by omega)
  apply hnone
  refine ⟨S.map ⟨φ,φ.injective⟩, by simpa using h.1, by simpa using h.2, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    change (φ x ^ q)^q = φ x
    rw [← pow_mul, ← pow_two, ← ho, ← map_pow, FiniteField.pow_card]
  · intro z hz w hw
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    have he := congrArg φ (hpow x hx y hy)
    change (φ x-φ y)^d = ((φ x)^q-(φ y)^q)^d
    simpa only [map_pow, map_sub, hσ] using he.symm
  · rintro ⟨a,b,ha,he⟩
    apply hna
    apply descend φ (by omega) ha (b := b)
    intro z hz
    rw [hσ, map_pow]
    exact he _ (mem_map.mpr ⟨z,hz,rfl⟩)

end SquareFields
