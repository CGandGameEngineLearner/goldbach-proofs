-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusLift.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 1e9c52837f2dd5d9c20652741af96ddb78fd2675303e449735592074debf19cc.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.FiberLift
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ModelExtend

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Diagonal torus matrix `diag(∏ a, (t a) ^ (w i a))` as a unit in `GL_m(R)`. -/
def torUnit {R : Type} [CommRing R] {m r : ℕ} (w : Fin m → Fin r → ℤ) (t : Fin r → Rˣ) :
    (Matrix (Fin m) (Fin m) R)ˣ :=
  diagUnit fun i => ∏ a : Fin r, t a ^ w i a

lemma exists_nat_d_s (p t d₀ s : ℕ) (hp : p.Prime) (ht : 0 < t) (hd₀ : 0 < d₀) :
    let q := p ^ t
    let ℓ := if p = 2 then 3 else 2
    let d_s := d₀ * Nat.totient (ℓ ^ s)
    0 < d_s ∧ d₀ ∣ d_s ∧
    (q ^ d₀ - 1) ∣ (q ^ d_s - 1) ∧
    ℓ ^ s ∣ (q ^ d_s - 1) ∧
    Nat.Coprime (q ^ d_s - 1) p := by
  intro q ℓ d_s
  have hℓ_prime : ℓ.Prime := by dsimp only [ℓ]; split_ifs <;> decide
  have hφ_pos : 0 < Nat.totient (ℓ ^ s) := Nat.totient_pos.mpr (pow_pos hℓ_prime.pos s)
  have hd_pos : 0 < d_s := Nat.mul_pos hd₀ hφ_pos
  have hq_gt1 : 1 < q := one_lt_pow₀ hp.one_lt ht.ne'
  have hqd0_gt1 : 1 < q ^ d₀ := one_lt_pow₀ hq_gt1 hd₀.ne'
  have hqds_gt1 : 1 < q ^ d_s := one_lt_pow₀ hq_gt1 hd_pos.ne'
  refine ⟨hd_pos, dvd_mul_right d₀ _, ?_, ?_, ?_⟩
  · -- `(q ^ d₀ - 1) ∣ (q ^ d₀) ^ φ(ℓ^s) - 1`
    have hpow : q ^ d_s = (q ^ d₀) ^ Nat.totient (ℓ ^ s) := by dsimp only [d_s]; rw [pow_mul]
    rw [hpow]
    have hdvd : ∀ k : ℕ, (q ^ d₀ - 1) ∣ (q ^ d₀) ^ k - 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hpos : 1 ≤ (q ^ d₀) ^ k := Nat.one_le_pow k _ (by omega)
        have heq : (q ^ d₀) ^ (k + 1) - 1 = q ^ d₀ * ((q ^ d₀) ^ k - 1) + (q ^ d₀ - 1) := by
          have h1 : q ^ d₀ ≤ q ^ d₀ * (q ^ d₀) ^ k := Nat.le_mul_of_pos_right _ hpos
          rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]; omega
        rw [heq]; exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)
    exact hdvd (Nat.totient (ℓ ^ s))
  · -- `ℓ ^ s ∣ q ^ d_s - 1` by Euler's theorem!
    have hcop_pℓ : Nat.Coprime p ℓ := by
      dsimp only [ℓ]; split_ifs with hp2
      · subst hp2; decide
      · exact (Nat.coprime_primes hp (by decide : Nat.Prime 2)).mpr hp2
    have hcop_qd : Nat.Coprime (q ^ d₀) (ℓ ^ s) :=
      ((hcop_pℓ.pow_left t).pow_left d₀).pow_right s
    have hmod : (q ^ d₀) ^ Nat.totient (ℓ ^ s) ≡ 1 [MOD ℓ ^ s] :=
      Nat.ModEq.pow_totient hcop_qd
    have hpow : q ^ d_s = (q ^ d₀) ^ Nat.totient (ℓ ^ s) := by dsimp only [d_s]; rw [pow_mul]
    rw [hpow]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hmod.symm
  · -- `Nat.Coprime (q ^ d_s - 1) p`
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hp_qds : p ∣ q ^ d_s := by
      dsimp only [q]; rw [← pow_mul]; exact dvd_pow_self p (Nat.mul_pos ht hd_pos).ne'
    have hp_1 : p ∣ 1 := by
      have := Nat.dvd_sub hp_qds hdvd
      rwa [show q ^ d_s - (q ^ d_s - 1) = 1 by omega] at this
    exact hp.not_dvd_one hp_1

/-- Existence of a primitive `(q^d - 1)`-th root of unity in `kd = {x : E | x^{q^d} = x}`. -/
lemma exists_prim_root_finSubfield {E : Type} [Field E] [IsAlgClosed E]
    (N : ℕ) (hN : 0 < N) {p : ℕ} [Fact p.Prime] [CharP E p] (hcop : Nat.Coprime N p) :
    ∃ ζ : Eˣ, ζ ^ N = 1 ∧ ∀ k : ℕ, (ζ : E) ^ k = 1 ↔ N ∣ k := by
  classical
  have hNe0 : (N : E) ≠ 0 := fun h0 => by
    have hd : p ∣ N := (CharP.cast_eq_zero_iff E p N).mp h0
    have h1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl p)
    exact (Fact.out : p.Prime).not_dvd_one h1
  have hsep : (Polynomial.X ^ N - Polynomial.C (1 : E)).Separable :=
    Polynomial.separable_X_pow_sub_C (1 : E) hNe0 one_ne_zero
  have hroots_card : (Polynomial.X ^ N - Polynomial.C (1 : E)).roots.card = N := by
    have hsp := IsAlgClosed.splits (Polynomial.X ^ N - Polynomial.C (1 : E))
    rw [hsp.natDegree_eq_card_roots.symm, Polynomial.natDegree_X_pow_sub_C]
  have hnodup : (Polynomial.X ^ N - Polynomial.C (1 : E)).roots.Nodup :=
    Polynomial.nodup_roots hsep
  let μ : Subgroup Eˣ :=
    { carrier := {x | x ^ N = 1}
      one_mem' := one_pow N
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ N = 1; rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ N = 1; rw [inv_pow, ha, inv_one] }
  haveI : Finite μ := by
    have hsub : Set.Finite {x : E | x ^ N = 1} :=
      ((Polynomial.X ^ N - Polynomial.C (1 : E)).roots.toFinset.finite_toSet).subset fun x hx => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hN (1 : E))]
        simp [Polynomial.IsRoot.def, sub_eq_zero.mpr (show x ^ N = 1 from hx)]
    have hpre : Set.Finite (Units.val ⁻¹' {x : E | x ^ N = 1}) :=
      hsub.preimage (f := Units.val) Units.val_injective.injOn
    haveI : Finite ↑(Units.val ⁻¹' {x : E | x ^ N = 1}) := hpre.to_subtype
    exact Finite.of_injective (fun x : μ => (⟨x.1, congrArg Units.val x.2⟩ : ↑(Units.val ⁻¹' {x : E | x ^ N = 1})))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  letI : Fintype μ := Fintype.ofFinite μ
  have hcard_μ : Fintype.card μ = N := by
    let e : μ ≃ (Polynomial.X ^ N - Polynomial.C (1 : E)).roots.toFinset :=
      { toFun := fun x => ⟨x.1.1, by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hN (1 : E))]
          simp [Polynomial.IsRoot.def, show x.1.1 ^ N = 1 from congrArg Units.val x.2]⟩
        invFun := fun y =>
          have hy : y.1 ^ N = 1 := by
            have := (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hN (1 : E))).mp
              (Multiset.mem_toFinset.mp y.2)
            simpa [Polynomial.IsRoot.def, sub_eq_zero] using this
          have hy0 : y.1 ≠ 0 := fun h0 => by
            rw [h0, zero_pow hN.ne'] at hy; exact zero_ne_one hy
          ⟨Units.mk0 y.1 hy0, Units.ext hy⟩
        left_inv := fun _ => Subtype.ext (Units.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hroots_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := μ)
  refine ⟨g.1, g.2, fun k => ?_⟩
  constructor
  · intro hk
    have hgk : g ^ k = 1 := Subtype.ext (Units.ext (by simpa using hk))
    have hd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hgk
    have hord : orderOf g = N := by
      rw [← hcard_μ, orderOf_eq_card_of_forall_mem_zpowers hg]
      exact Nat.card_eq_fintype_card
    rwa [hord] at hd
  · rintro ⟨c, rfl⟩
    have : (g.1 : E) ^ (N * c) = ((g.1 : E) ^ N) ^ c := pow_mul _ _ _
    rw [this, show (g.1 : E) ^ N = 1 from congrArg Units.val g.2, one_pow]

/-- Given a commutative subgroup `G₂ ≤ GL_m(E)` containing `torUnit w₂ t` for all `t` in
`μ_{q^{d_s}-1}^r₂` for infinitely many orders `N_s` (with `N_s → ∞`), `G₂` contains `torUnit w₂ t`
for ALL `t : Fin r₂ → Eˣ`! -/
lemma torus_all_of_infinite_orders {E : Type} [Field E] {m r₂ : ℕ}
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J₂ : Ideal (MvPolynomial (Bool × Fin m × Fin m) E))
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J₂, eval (matPtL g) f = 0)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (S_ord : Set Eˣ) (hS_inf : S_ord.Infinite)
    (hmem : ∀ t : Fin r₂ → Eˣ, (∀ a, t a ∈ S_ord) → torUnit w₂ t ∈ G₂) :
    ∀ t : Fin r₂ → Eˣ, torUnit w₂ t ∈ G₂ := by
  classical
  intro t
  rw [hG₂_cut]
  intro f hf
  -- Evaluate `monomial μ c` on `torUnit w₂ s`!
  have hval_ev : ∀ s : Fin r₂ → Eˣ,
      eval (matPtL (torUnit w₂ s)) f =
        ∑ μ ∈ f.support, f.coeff μ *
          (if ∀ z ∈ μ.support, z.2.1 = z.2.2 then
            ∏ a : Fin r₂, (s a : E) ^ (∑ z ∈ μ.support,
              if z.1 then (μ z : ℤ) * w₂ z.2.1 a else -((μ z : ℤ) * w₂ z.2.1 a))
          else 0) := fun s => by
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [eval_monomial]; congr 1
    by_cases hdiag : ∀ z ∈ μ.support, z.2.1 = z.2.2
    · rw [ite_eq_left hdiag, Finsupp.prod]
      have hfac : ∀ z ∈ μ.support,
          matPtL (torUnit w₂ s) z ^ μ z =
            ∏ a : Fin r₂, (s a : E) ^ (if z.1 then (μ z : ℤ) * w₂ z.2.1 a else -((μ z : ℤ) * w₂ z.2.1 a)) := by
        intro ⟨bl, i, j⟩ hz
        have hij : i = j := hdiag (bl, i, j) hz
        subst hij
        cases bl
        · change (((torUnit w₂ s).inv i i) ^ μ (false, i, i)) = _
          have hinv : (torUnit w₂ s).inv i i = ∏ a : Fin r₂, (s a : E) ^ (-w₂ i a) := by
            simp [torUnit, diagUnit, Matrix.diagonal_apply, zpow_neg]
          rw [hinv, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun a _ => by rw [← zpow_natCast, ← zpow_mul]; congr 1; simp; ring
        · change (((torUnit w₂ s).val i i) ^ μ (true, i, i)) = _
          have hval : (torUnit w₂ s).val i i = ∏ a : Fin r₂, (s a : E) ^ w₂ i a := by
            simp [torUnit, diagUnit, Matrix.diagonal_apply]
          rw [hval, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun a _ => by rw [← zpow_natCast, ← zpow_mul]; congr 1; simp; ring
      have hzpow_sum : ∀ (u : E) (hu : u ≠ 0) (T : Finset (Bool × Fin m × Fin m)) (e : _ → ℤ),
          ∏ z ∈ T, u ^ e z = u ^ ∑ z ∈ T, e z := fun u hu T e => by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert x T hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ hu, ih]
      calc ∏ z ∈ μ.support, matPtL (torUnit w₂ s) z ^ μ z
          = ∏ z ∈ μ.support, ∏ a : Fin r₂, (s a : E) ^ (if z.1 then (μ z : ℤ) * w₂ z.2.1 a else -((μ z : ℤ) * w₂ z.2.1 a)) :=
              Finset.prod_congr rfl hfac
        _ = ∏ a : Fin r₂, ∏ z ∈ μ.support, (s a : E) ^ (if z.1 then (μ z : ℤ) * w₂ z.2.1 a else -((μ z : ℤ) * w₂ z.2.1 a)) :=
              Finset.prod_comm
        _ = ∏ a : Fin r₂, (s a : E) ^ (∑ z ∈ μ.support, if z.1 then (μ z : ℤ) * w₂ z.2.1 a else -((μ z : ℤ) * w₂ z.2.1 a)) :=
              Finset.prod_congr rfl fun a _ => hzpow_sum (s a : E) (s a).ne_zero _ _
    · rw [ite_eq_right hdiag]; push Not at hdiag
      obtain ⟨⟨bl, i, j⟩, hz, hne⟩ := hdiag
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hz ?_
      have h0 : matPtL (torUnit w₂ s) (bl, i, j) = 0 := by
        cases bl <;> simp [matPtL, torUnit, diagUnit, Matrix.diagonal_apply, hne]
      rw [h0, zero_pow (Finsupp.mem_support_iff.mp hz)]
  -- Build exponent shift `M_e : Fin r₂ → ℕ` making every exponent `≥ 0`!
  let expOf : (Bool × Fin m × Fin m →₀ ℕ) → Fin r₂ → ℤ := fun μ a =>
    ∑ z ∈ μ.support, if z.1 then (μ z : ℤ) * w₂ z.2.1 a else -((μ z : ℤ) * w₂ z.2.1 a)
  let M_e : Fin r₂ → ℕ := fun a => f.support.sup fun μ => (expOf μ a).natAbs
  let Q_poly : MvPolynomial (Fin r₂) E :=
    ∑ μ ∈ f.support.filter (fun μ => ∀ z ∈ μ.support, z.2.1 = z.2.2),
      C (f.coeff μ) * ∏ a : Fin r₂, X a ^ ((M_e a : ℤ) + expOf μ a).toNat
  have hQ_ev : ∀ s : Fin r₂ → Eˣ,
      eval (fun a => (s a : E)) Q_poly =
        (∏ a : Fin r₂, (s a : E) ^ (M_e a)) * eval (matPtL (torUnit w₂ s)) f := fun s => by
    rw [hval_ev s, Finset.mul_sum]; dsimp only [Q_poly]; rw [map_sum]
    have hsplit : ∑ μ ∈ f.support, (∏ a, (s a : E) ^ M_e a) *
        (f.coeff μ * if ∀ z ∈ μ.support, z.2.1 = z.2.2 then ∏ a, (s a : E) ^ expOf μ a else 0) =
        ∑ μ ∈ f.support.filter (fun μ => ∀ z ∈ μ.support, z.2.1 = z.2.2),
          (∏ a, (s a : E) ^ M_e a) * (f.coeff μ * ∏ a, (s a : E) ^ expOf μ a) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun μ _ => by split_ifs <;> simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [map_mul, eval_C, map_prod]
    have hprod : ∏ a : Fin r₂, (s a : E) ^ ((M_e a : ℤ) + expOf μ a).toNat =
        (∏ a : Fin r₂, (s a : E) ^ M_e a) * (∏ a : Fin r₂, (s a : E) ^ expOf μ a) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hle : (expOf μ a).natAbs ≤ M_e a :=
        Finset.le_sup (f := fun ν => (expOf ν a).natAbs) (Finset.mem_filter.mp hμ).1
      have hnn : 0 ≤ (M_e a : ℤ) + expOf μ a := by omega
      rw [← zpow_natCast (s a : E) _, Int.toNat_of_nonneg hnn, zpow_add₀ (s a).ne_zero, zpow_natCast]
    simp_rw [eval_pow, eval_X, hprod]; ring
  have hQ_zero : Q_poly = 0 := by
    by_contra hne
    let S_E : Set E := Units.val '' S_ord
    have hSE_inf : S_E.Infinite := hS_inf.image (fun _ _ _ _ h => Units.ext h)
    have hex : ∀ (d : ℕ) (p : MvPolynomial (Fin d) E), p ≠ 0 →
        ∃ u : Fin d → E, (∀ i, u i ∈ S_E) ∧ eval u p ≠ 0 := fun d => by
      induction d with
      | zero =>
        intro p hp
        refine ⟨Fin.elim0, fun i => i.elim0, fun h0 => hp ?_⟩
        have hc : p = C (constantCoeff p) := by
          ext μ; have : μ = 0 := Subsingleton.elim μ 0; subst this
          simp [coeff_C, MvPolynomial.constantCoeff_eq]
        have hc0 : constantCoeff p = 0 := by rwa [hc, eval_C] at h0
        rw [hc, hc0, map_zero]
      | succ d ih =>
        intro p hp
        let eqv := MvPolynomial.finSuccEquiv E d
        let q := eqv p
        have hq0 : q ≠ 0 := fun h0 => hp (eqv.injective (by simpa [q] using h0))
        obtain ⟨u', hu'S, hu'ne⟩ := ih (q.coeff q.natDegree) (Polynomial.leadingCoeff_ne_zero.mpr hq0)
        let r : Polynomial E := q.map (eval u')
        have hr0 : r ≠ 0 := fun h0 => hu'ne (by
          have := congrArg (fun g : Polynomial E => g.coeff q.natDegree) h0
          simpa [r] using this)
        obtain ⟨a, haS, ha_not⟩ := (hSE_inf.sdiff (Finset.finite_toSet r.roots.toFinset)).nonempty
        refine ⟨Fin.cons a u', fun i => Fin.cases haS hu'S i, ?_⟩
        have hev : eval (Fin.cons a u') p = r.eval a := by
          have := MvPolynomial.eval_eq_eval_mv_eval' u' a p
          simpa [eqv, q, r] using this
        exact hev ▸ fun h0 => ha_not (Finset.mem_coe.mpr
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr0).mpr h0)))
    obtain ⟨u, huS, hune⟩ := hex r₂ Q_poly hne
    choose s hs_mem hs_eq using fun a => huS a
    have h0 := hQ_ev s
    have hsu : (fun a => (s a : E)) = u := funext hs_eq
    rw [hsu, (hG₂_cut _).mp (hmem s hs_mem) f hf, mul_zero] at h0
    exact hune h0
  have h0 := hQ_ev t
  rw [hQ_zero, map_zero] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (t a).ne_zero)

end
end V4UMPA
