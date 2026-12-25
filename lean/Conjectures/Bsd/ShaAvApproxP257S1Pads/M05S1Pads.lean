import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M04S1Pads

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported into Conjectures.Bsd.ShaAvApproxP257S1Pads namespace.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S1Pads


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Inertia ====
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

abbrev padTwist (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p := v.comp σ

abbrev padInertia (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)

lemma padBase_card (p : Nat.Primes) : Nat.card (ℤ ⧸ padBase p) = p.val :=
  (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (by simp [Nat.card_eq_fintype_card])


lemma padAV_smul_pow (v : FinEmb K p) (σ : Gal(K/ℚ)) (n : ℕ) (hn : n ≠ 0) :
    (∀ x : 𝓞 K, σ • x - x^n ∈ padCenter v) ↔ (∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ n‖ < 1) := by
  simp only [mem_padCenter]
  change (∀ x : 𝓞 K, ‖v (σ x - (x:K)^n)‖ < 1) ↔ _
  simp only [map_sub, map_pow]
  constructor
  · intro h; exact padCongr_ext (w := padTwist v σ) hn h
  · intro h x; exact h x (finEmb_norm_le_one ..)

lemma mem_padInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ padInertia v ↔ IsInertia v σ := by
  change (∀ x : 𝓞 K, σ • x - x ∈ padCenter v) ↔ _
  unfold IsInertia Conjectures.Bsd.ShaAvCoarseV1.IsInertia
  simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero


lemma pad_isFrob (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    IsFrobenius v σ ↔ IsArithFrobAt ℤ σ (padCenter v) := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [← Ideal.over_def _ (padBase p), padBase_card]
  exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm

scoped instance (v : FinEmb K p) : Finite (𝓞 K ⧸ padCenter v) :=
  Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)

lemma IsFrobenius.av {v : FinEmb K p} {σ} (h : IsFrobenius v σ) :
    padAV (padTwist v σ) = padAV v :=
  padCongr_norm p.prop.ne_zero fun x => h _ (finEmb_norm_le_one v x)

variable [IsGalois ℚ K]

lemma card_padInertia (v : FinEmb K p) : Nat.card (padInertia v) = padE K p :=
  Ideal.card_inertia_eq_ramificationIdxIn _ _


lemma unram_iff_padE : Unram K p ↔ padE K p = 1 := by
  rw [Unram, Conjectures.Bsd.ShaAvCoarseV1.Unram, not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  change (∀ P : Ideal (𝓞 K), ∀ [P.IsPrime], P.LiesOver (padBase p) → _) ↔ _
  constructor
  · intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
      (h _ inferInstance)
  · intro h P _ _
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)]; exact h

lemma unram_iff_inertia (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1 := by
  rw [unram_iff_padE, ← card_padInertia v, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  simp only [mem_padInertia]

lemma pad_frob_spec (v : FinEmb K p) : IsFrobenius v (frobeniusAt v) := by
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
  exact Classical.epsilon_spec ⟨σ,(pad_isFrob ..).mpr hσ⟩


lemma pad_frob_unique (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v := by
  rw [← mul_inv_eq_one]
  apply (unram_iff_inertia v).mp h
  apply (mem_padInertia ..).mp
  exact IsArithFrobAt.mul_inv_mem_inertia ((pad_isFrob ..).mp hσ)
    ((pad_isFrob ..).mp (pad_frob_spec v))



lemma pad_frob_iter (v : FinEmb K p) (n : ℕ) (x : 𝓞 K) :
    Ideal.Quotient.mk (padCenter v) (frobeniusAt v ^ n • x) =
      Ideal.Quotient.mk (padCenter v) x ^ p.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (frobeniusAt v), mul_smul, pow_succ, pow_mul, ← ih, ← map_pow,
      Ideal.Quotient.eq]
    exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _



lemma padF_pos : 0 < padF K p := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

lemma padE_pos : 0 < padE K p := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
  rw [← card_padInertia v]
  exact Nat.card_pos

lemma padCenter_card (v : FinEmb K p) :
    Nat.card (𝓞 K ⧸ padCenter v) = p.val ^ padF K p := by
  unfold padF
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
  exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm

open Polynomial

lemma powFixed_bound {R : Type*} [Field R] (q : ℕ) (hq : 1 < q)
    (h : ∀ x : R, x^q=x) : Finite R ∧ Nat.card R ≤ q := by
  classical
  let f : R[X] := X^q-X
  have hcover (x : R) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.X_pow_sub_X_ne_zero hq)]
    simp [IsRoot.def,h]
  let : Fintype R := ⟨_,hcover⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
    ((Polynomial.natDegree_sub_le (X ^ q) X).trans_eq (by rw [natDegree_X_pow]; exact max_eq_left (natDegree_X_le.trans hq.le))))


lemma Unram.orderOf_frobeniusAt (h : Unram K p) (v : FinEmb K p) :
    orderOf (frobeniusAt v) = padF K p := by
  let := Ideal.Quotient.field (padCenter v)
  apply le_antisymm
  · apply orderOf_le_of_pow_eq_one padF_pos
    apply (unram_iff_inertia v).mp h
    apply (mem_padInertia ..).mp
    intro x
    change _ ∈ padCenter v
    rw [← Ideal.Quotient.eq, pad_frob_iter, ← padCenter_card v]
    let := Fintype.ofFinite (𝓞 K ⧸ padCenter v)
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  · rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, ← padCenter_card v]
    refine (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt (orderOf_pos _).ne') ?_).2
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← pad_frob_iter, pow_orderOf_eq_one, one_smul]

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Chill ====
section
/-! # Norms in unramified extensions

If inertia fixes x and f^d fixes x, resolve over the d-th unramified field
using the traces of x times powers of roots of unity. Fourier inversion
using a primitive (p^d-1)-st root. An exact norm witness over ℚp drops out.
Here f is any arithmetic Frobenius. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

variable {p}
open IsUltrametricDist

def chill (f : GLoc p) (d : ℕ) (x : QL p) : QL p :=
  ∑ i ∈ Finset.range d, (f ^ i) x

lemma norm_chill (f : GLoc p) (d : ℕ) (x : QL p) : ‖chill f d x‖ ≤ ‖x‖ := by
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (norm_gloc _ x).le

variable {f : GLoc p} {d : ℕ} {x : QL p}

lemma inertia_fixed_map (h : ∀ g ∈ inertia p, g x = x) (k : GLoc p) :
    ∀ g ∈ inertia p, g (k x) = k x := by
  intro g hg
  simpa using congrArg k (h _ (Subgroup.Normal.conj_mem' inferInstance g hg k))

lemma Froben.chill_mem (hf : Froben p f) (hi : ∀ g ∈ inertia p, g x = x) (h : (f ^ d) x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = chill f d x := by
  apply hf.fixed
  · intro g hg
    rw [chill, map_sum]
    exact Finset.sum_congr rfl fun _ _ => inertia_fixed_map hi _ g hg
  rw [chill, map_sum]
  simpa only [pow_zero, AlgEquiv.one_apply, add_left_inj, AlgEquiv.mul_apply, Finset.sum_range_succ, h, pow_succ'] using
    (Finset.sum_range_succ' (fun i : ℕ => (f ^ i) x) d).symm

/-- Fourier inversion, avoiding any division by d. -/
lemma chill_resolve (hd : 0 < d) {n : ℕ} {z : QL p}
    (hz : z ^ n = 1) (hz' : z ≠ 0)
    (hm : ∀ i < d, i ≠ 0 → (f ^ i) z ≠ z) (x : QL p) :
    ∑ j ∈ Finset.range n, chill f d (x * z ^ j) * z⁻¹ ^ j = x * n := by
  simp only [chill, Finset.sum_mul, map_mul, map_pow, mul_assoc, ← mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
  · simp [hz']
  · intro i hi hi'
    have he : (f ^ i) z * z⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq hz']; exact hm _ (Finset.mem_range.mp hi) hi'
    rw [geom_sum_eq he, mul_pow, ← map_pow, inv_pow, hz, map_one, inv_one, one_mul,
      sub_self, zero_div, mul_zero]

lemma Froben.root_iter (hf : Froben p f) {n : ℕ} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) (i : ℕ) :
    (f ^ i) x = x ^ (p : ℕ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hf.root_action hx hn, map_pow, ih,
      pow_succ, pow_mul]

lemma Froben.cycle (hf : Froben p f) (hd : 0 < d) (hx : IsPrimitiveRoot x ((p : ℕ)^d - 1)) :
    (f ^ d) x = x ∧ ∀ i < d, i ≠ 0 → (f ^ i) x ≠ x := by
  have hgt (i : ℕ) (hi : i ≠ 0) : 1 < (p : ℕ)^i := one_lt_pow₀ p.2.one_lt hi
  constructor
  · rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)]
    nth_rw 1 [← Nat.sub_add_cancel (hgt d hd.ne').le]
    rw [pow_succ, hx.pow_eq_one, one_mul]
  intro i hi hi' h
  rw [hf.root_iter hx.pow_eq_one (tame_degree p hd)] at h
  have h₁ := pow_lt_pow_right₀ p.2.one_lt hi
  have h₂ := hgt i hi'
  exact (by omega : ¬ (p : ℕ)^d - 1 ≤ (p : ℕ)^i - 1)
    (Nat.le_of_dvd (by omega) (hx.dvd_of_pow_eq_one _ (by
      apply mul_right_cancel₀ (hx.ne_zero (by omega))
      rw [← pow_succ, Nat.sub_add_cancel h₂.le, h, one_mul])))

lemma norm_nat_unit (p : Nat.Primes) {n : ℕ} (hn : ¬(p : ℕ) ∣ n) : ‖(n : QL p)‖ = 1 := by
  rw [← small_ne_zero, small_natCast]
  exact mt (CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hn

lemma unram_norm (h : ∀ g ∈ inertia p, g x = x) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖ := by
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨d,hd,e⟩ := gal_period _ f x
  let n := (p : ℕ)^d - 1
  have ht : ¬(p : ℕ) ∣ n := tame_degree p hd
  have hn : n ≠ 0 := mt (fun e => e.symm ▸ dvd_zero _) ht
  let z := via p (zeta n)
  have hz : IsPrimitiveRoot z n := via_primitive p hn
  obtain ⟨hp,hm⟩ := hf.cycle hd hz
  have hz1 := norm_of_root p hn hz.pow_eq_one
  obtain ⟨j,_,hj⟩ := exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hn) (fun j => chill f d (x * z^j) * z⁻¹^j)
  rw [chill_resolve hd hz.pow_eq_one (hz.ne_zero hn) hm, norm_mul, norm_nat_unit p ht, mul_one,
    norm_mul, norm_pow, norm_inv, hz1, inv_one, one_pow, mul_one] at hj

  have hi : ∀ g ∈ inertia p, g (x*z^j) = x*z^j := by
    intro g hg
    rw [map_mul, map_pow, h g hg, inertia_root p hg hz.pow_eq_one ht]
  obtain ⟨y,hy⟩ := hf.chill_mem hi (d := d) (by rw [map_mul, map_pow, e, hp])
  refine ⟨y, ?_⟩
  rw [← norm_ratQL p, hy]
  exact le_antisymm hj ((norm_chill ..).trans (by simp [hz1]))

lemma norm_p_pos (p : Nat.Primes) : 0 < ‖((p : ℕ) : QL p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma unram_zpow (hx : x ≠ 0) (h : ∀ g ∈ inertia p, g x = x) :
    ∃ n : ℤ, ‖x‖ = ‖((p : ℕ) : QL p)‖ ^ n := by
  obtain ⟨y,hy⟩ := unram_norm h
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy ▸ norm_pos_iff.mpr hx)
  exact ⟨y.valuation, by rw [hy, Padic.norm_eq_zpow_neg_valuation hy0, zpow_neg, norm_p, inv_zpow]⟩

lemma unram_bound (h : ∀ g ∈ inertia p, g x = x) (hx : ‖x‖ < 1) :
    ‖x‖ ≤ ‖((p : ℕ) : QL p)‖ := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨n,hn⟩ := unram_zpow h0 h
  have ha := zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)
  have : 0 < n := by
    by_contra! hn'
    apply hx.not_ge
    simpa [hn] using ha.antitone hn'
  simpa [hn] using ha.antitone (show 1 ≤ n by omega)

lemma finite_orbit (H : Subgroup (GLoc p)) (x : QL p) :
    (Set.range fun g : H => (g : GLoc p) x).Finite :=
  (finite_gal_range ℚ_[p] x).subset (Set.range_subset_iff.mpr fun _ => ⟨_,rfl⟩)

lemma unram_orbit_norm (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ ^ (Set.range fun g : inertia p => (g : GLoc p) x).ncard = ‖((p : ℕ) : QL p)‖ ^ n := by
  classical
  let hs := finite_orbit (inertia p) x
  let s := hs.toFinset
  let y := ∏ z ∈ s, z
  have normz (z) (hz : z ∈ s) : ‖z‖ = ‖x‖ := by
    obtain ⟨g,rfl⟩ := hs.mem_toFinset.mp hz
    exact norm_gloc _ _
  have hy : ‖y‖ = ‖x‖ ^ s.card := by
    rw [show y = ∏ z ∈ s, z from rfl, norm_prod, Finset.prod_congr rfl normz, Finset.prod_const]
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact pow_pos (norm_pos_iff.mpr hx) _)

  rw [Set.ncard_eq_toFinset_card _ hs, ← hy]
  apply unram_zpow hy0
  intro g hg
  dsimp [y]
  rw [map_prod]
  refine Finset.prod_bijective g g.bijective (fun z => ?_) (fun _ _ => rfl)
  rw [hs.mem_toFinset, hs.mem_toFinset]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨g*a,Subgroup.mul_mem _ hg a.2⟩,rfl⟩
  rintro ⟨a,ha⟩
  change (a : GLoc p) x = g z at ha
  exact ⟨⟨g⁻¹*a,Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) a.2⟩,
    show g⁻¹ ((a : GLoc p) x) = z by rw [ha]; simp⟩

lemma norm_rational (hx : x ≠ 0) :
    ∃ (d : ℕ) (m : ℤ), 0 < d ∧ ‖x‖^d = ‖((p : ℕ) : QL p)‖^m := by
  obtain ⟨m,hm⟩ := unram_orbit_norm hx
  exact ⟨_,m,(Set.range_nonempty _).ncard_pos (finite_orbit _ _),hm⟩

lemma orbit_lower {d : ℕ} (hx : ‖x‖^d = ‖((p : ℕ) : QL p)‖) :
    d ≤ (Set.range fun g : inertia p => (g : GLoc p) x).ncard := by
  obtain rfl | hd := eq_or_ne d 0
  · exact Nat.zero_le _
  have h0 : x ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_pow hd] at hx
    exact (norm_p_pos p).ne hx
  obtain ⟨m,hm⟩ := unram_orbit_norm h0

  let c := (Set.range fun g : inertia p => (g : GLoc p) x).ncard
  have hc : (c : ℤ) = m * d := by
    apply (zpow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective
    dsimp only
    rw [zpow_mul, zpow_natCast, zpow_natCast, ← hm, pow_right_comm, hx]
  apply Nat.le_of_dvd ((Set.range_nonempty _).ncard_pos (finite_orbit _ _))
  exact_mod_cast show (d : ℤ) ∣ c from hc ▸ dvd_mul_left _ _
end OAI.NumberTheory.RankCircuits.XL.North
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Wild ====
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

def stable (v : FinEmb K p) : Subgroup Gal(K/ℚ) where
  carrier := {σ | ∀ x, ‖v (σ x)‖ = ‖v x‖}
  one_mem' := fun _ => rfl
  mul_mem' {σ τ} h g := fun x => (h (τ x)).trans (g x)
  inv_mem' {σ} h x := by simpa using (h (σ⁻¹ x)).symm

lemma mem_stable (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ stable v ↔ padAV (v.comp σ) = padAV v :=
  by rw [DFunLike.ext_iff]; rfl

variable [IsGalois ℚ K]


lemma stable_target {y : K} (hy : IsDual p y) (hne : y ≠ 0) (v : FinEmb K p) (z : ℚ)
    (hz : ‖(z : Cp p)‖ ≤ ‖v y‖) :
    ‖(finrank ℚ K : Cp p) * z‖ ≤ 1 := by
  classical
  have hp (w : FinEmb K p) : 0 < ‖w y‖ := norm_pos_iff.mpr ((map_ne_zero w).mpr hne)
  let x := (z : K) / y
  have hx : ‖v x‖ ≤ 1 := by
    rwa [show v x = z / v y by simp [x], norm_div, div_le_one (hp v)]
  obtain ⟨t,h,h'⟩ := weak_single v x hx (fun w => 1 / ‖w y‖) (fun w => one_div_pos.mpr (hp w))
  let f (σ : Gal(K/ℚ)) : Cp p := if σ ∈ stable v then z else 0
  have hb (σ : Gal(K/ℚ)) : f σ - v (σ (t * y)) ∈ cpInt p := by
    let w : FinEmb K p := v.comp σ
    change ‖f σ - w (t * y)‖ ≤ 1
    rw [norm_sub_rev, map_mul]
    unfold f
    split
    · rename_i hσ
      have e : w x * w y = z := by rw [← map_mul, div_mul_cancel₀ _ hne, map_ratCast]
      rw [← e, ← sub_mul, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h w ((mem_stable ..).mp hσ)).le
    · rename_i hσ
      rw [sub_zero, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h' w (mt (mem_stable ..).mpr hσ)).le
  have hsum : (∑ σ, f σ) ∈ cpInt p := by
    have ha : (∑ σ : Gal(K/ℚ), v (σ (t * y))) ∈ cpInt p := by
      rw [← map_sum, ← trace_eq_sum_automorphisms, eq_ratCast, map_ratCast]
      exact hy t
    rw [← sub_add_cancel (∑ σ, f σ) (∑ σ : Gal(K/ℚ), v (σ (t * y))), ← Finset.sum_sub_distrib]
    exact add_mem (sum_mem fun _ _ => hb _) ha
  have e : (∑ σ, f σ) = Nat.card (stable v) * z := by
    simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr 2
    exact (Fintype.card_subtype _).symm
  obtain ⟨n,hn⟩ := (stable v).card_subgroup_dvd_card
  rw [← IsGalois.card_aut_eq_finrank, hn, mul_comm _ n, Nat.cast_mul, mul_assoc, ← e]
  exact mul_mem (natCast_mem (cpInt p) _) hsum


lemma dual_bound {y : K} (hy : IsDual p y) (v : FinEmb K p) :
    ‖v (((p.val : ℚ) * finrank ℚ K) • y)‖ ≤ 1 := by
  have hd : (finrank ℚ K : Cp p) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hp : (p.val : Cp p) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  by_cases hn : y = 0
  · simp [hn]
  rw [Rat.smul_def, map_mul, map_ratCast, norm_mul]
  by_contra! h
  have e := stable_target hy hn v (((p.val : ℚ) * finrank ℚ K)⁻¹) (by
    rw [Rat.cast_inv, norm_inv, inv_eq_one_div, div_le_iff₀' (by push_cast; exact norm_pos_iff.mpr (mul_ne_zero hp hd))]
    exact h.le)
  push_cast at e
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr hp)] at e
  exact (cp_p_lt p).not_ge e

open Real

lemma diff_bound :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖ := by
  have hd : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have h := discr_lb (K := K) p ((p.val : ℚ) * finrank ℚ K) (fun _ => dual_bound)
  push_cast at h
  rw [norm_mul, cp_norm_p] at h
  have hp : 0 < (p.val : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast p.prop.pos)
  have hd' : 0 < ‖(finrank ℚ K : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hd.ne')
  have h := log_le_log (pow_pos (mul_pos hp hd') _) h
  rw [log_pow, log_mul hp.ne' hd'.ne', log_inv] at h
  rw [diffLog, Conjectures.Bsd.ShaAvCoarseV1.diffLog, zero_sub, ← neg_div, div_le_iff₀ hd]
  linarith

lemma nat_log_sum {n : ℕ} (hn : n ≠ 0) (s : Finset Nat.Primes) :
    - (∑ p ∈ s, log ‖(n : Cp p)‖) ≤ log n := by
  classical
  obtain ⟨t,ht⟩ := out_finset (cofinite_nat_unit hn)
  have h := rat_product_formula n
  push_cast at h
  rw [abs_of_nonneg (by positivity), finsum_eq_sum_of_support_subset _ (s := s ∪ t)] at h
  · rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro p _ _
    apply neg_nonneg.mpr; exact log_nonpos (norm_nonneg _) (natCast_mem (cpInt p) n)
  · intro p hp
    exact Finset.mem_union_right _ (by_contra fun hn => hp (by beta_reduce; rw [ht p hn, log_one]))

lemma rd_bound (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val := by
  rw [rdLog_sum s hs]
  apply le_trans (Finset.sum_le_sum fun p _ => diff_bound (p := p) (K := K))
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
  exact add_le_add (nat_log_sum finrank_pos.ne' s) le_rfl

end PadTrace

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Pad.API ====
section
/-!
# Ramification toolkit: interface

We need local control, including for non-normal fields. `localDiff K e` is
a normalized log different per place; `diffLog K p` is its average over
embeddings; `rdLog K` sums the latter over primes p.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
abbrev padContact {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v w : OAI.NumberTheory.RankCircuits.FinEmb K p) : ℝ := Conjectures.Bsd.ShaAvCoarseV1.padContact v w
abbrev localDiffAt {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v : OAI.NumberTheory.RankCircuits.FinEmb K p) : ℝ := Conjectures.Bsd.ShaAvCoarseV1.localDiffAt v
abbrev localDiff (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : ℝ := Conjectures.Bsd.ShaAvCoarseV1.localDiff K e
open OAI.NumberTheory.RankCircuits Real Module IntermediateField

variable {K L : Amb} {p : Nat.Primes}

/-- The field generated by ℚp and prime-to-p roots of unity. -/
def ur (e : Pad p) : Amb :=
  padQ e ⊔ adjoin ℚ {x | ∃ m : ℕ, ¬ p.val ∣ m ∧ x ^ m = 1}

/-- Absolute inertia. -/
def inertia (e : Pad p) : Subgroup AutC :=
  fixer (ur e)

lemma fixes_padQ_of_inertia {e : Pad p} {g : AutC} (h : g ∈ inertia e) :
    Fixes g (padQ e) :=
  (show Fixes g (ur e) from h).mono le_sup_left

/-- Interface of ramification results needed for the switching step. -/
class Pads : Prop where
  uniformizer (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) :
    ∃ x : K, 0 < ‖e x‖ ∧ ‖e x‖ < 1 ∧ ∀ y : K, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖
  residue {p : Nat.Primes} {e : Pad p} {g : AutC} (h : g ∈ inertia e)
      {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1
  localDiff_nonneg (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : 0 ≤ localDiff K e
  localDiff_le {K L : Amb} [NumberField K] [NumberField L] {p : Nat.Primes} {e : Pad p}
      (h : ∀ g ∈ inertia e, Fixes g K → Fixes g L) :
    localDiff L e ≤ localDiff K e
  localDiff_eq {K : Amb} [NumberField K] {p : Nat.Primes} {e : Pad p} :
    localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K
  localDiff_sup (K L : Amb) [NumberField K] [NumberField L] {p : Nat.Primes} (e : Pad p) :
    localDiff (K ⊔ L) e ≤ localDiff K e + localDiff L e
  localDiff_extension {K L : Amb} [NumberField K] [NumberField L]
      {p : Nat.Primes} (e : Pad p) (h : K ≤ L)
      {d : ℕ} (hd : finrank ℚ L ≤ d * finrank ℚ K) :
    localDiff L e ≤ localDiff K e + log p.val + log d
  localDiff_map (K : Amb) [NumberField K] (g : AutC) {p : Nat.Primes} (e : Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e = localDiff K (g.trans e)
  localDiff_galois (K : Amb) [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} (e : Pad p) :
    localDiff K e = diffLog K p
  unram_iff {K : Amb} [NumberField K] {p : Nat.Primes} :
    Unram K p ↔ ∀ e : Pad p, localDiff K e = 0
  rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K ⊔ L) ≤ rdLog K + rdLog L
  rdLog_le {K L : Amb} [NumberField K] [NumberField L]
      (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
      (hin : ∀ p ∈ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e + c p)
      (hout : ∀ p ∉ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K + ∑ p ∈ S, c p
  rdLog_map (K : Amb) [NumberField K] (g : AutC) :
    rdLog (K.map g.toRingHom.toRatAlgHom) = rdLog K

namespace Pads
variable [Pads] [NumberField K] [NumberField L]

lemma localDiff_mono (h : L ≤ K) (e : Pad p) : localDiff L e ≤ localDiff K e :=
  localDiff_le fun _ _ hg => hg.mono h

lemma localDiff_local {e : Pad p} (h : L ≤ K ⊔ padQ e) : localDiff L e ≤ localDiff K e :=
  localDiff_le fun _ hI hg => (hg.sup (fixes_padQ_of_inertia hI)).mono h

lemma unram_iff_inertia : Unram K p ↔ ∀ e : Pad p, ∀ g ∈ inertia e, Fixes g K := by
  simp only [unram_iff, localDiff_eq]

lemma unram_le (h : ∀ e : Pad p, localDiff L e ≤ localDiff K e) (hu : Unram K p) :
    Unram L p :=
  unram_iff.mpr fun e => ((h e).trans_eq (unram_iff.mp hu e)).antisymm (localDiff_nonneg _ _)

lemma unram_mono (h : L ≤ K) : Unram K p → Unram L p :=
  unram_le (localDiff_mono h)

lemma unram_sup (hK : Unram K p) (hL : Unram L p) : Unram ↥(K ⊔ L) p :=
  unram_iff_inertia.mpr fun e g hg =>
    (unram_iff_inertia.mp hK e g hg).sup (unram_iff_inertia.mp hL e g hg)

lemma unram_map (g : AutC) (hK : Unram K p) : Unram (K.map g.toRingHom.toRatAlgHom) p :=
  unram_iff.mpr fun _ => (localDiff_map ..).trans (unram_iff.mp hK _)

lemma localDiff_bot (e : Pad p) : localDiff ⊥ e = 0 :=
  localDiff_eq.mpr fun _ _ => fixes_bot _

lemma localDiff_bound (K : Amb) [NumberField K] (e : Pad p) :
    localDiff K e ≤ log p.val + log (finrank ℚ K) := by
  simpa [localDiff_bot] using localDiff_extension e (bot_le (a := K))
    (d := finrank ℚ K) (Nat.le_mul_of_pos_right _ finrank_pos)

lemma rdLog_mono_of_localDiff (h : ∀ p, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K := by
  simpa using rdLog_le ∅ 0 (by simp) (fun p _ => h p)

lemma rdLog_mono (h : L ≤ K) : rdLog L ≤ rdLog K :=
  rdLog_mono_of_localDiff fun _ => localDiff_mono h

end Pads
end OAI.NumberTheory.ShaFiniteness
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.Place.Uniformizer ====
section
/-! # Uniformizers -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real

def padRadius (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  exp (-log p.val / padE K p)

lemma padRadius_pos : 0 < padRadius K p := exp_pos _

variable [IsGalois ℚ K]

lemma padRadius_lt : padRadius K p < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.prop.one_lt)))
    (by exact_mod_cast (padE_pos (K := K) (p := p))))

lemma padRadius_pow : padRadius K p ^ padE K p = ‖(p.val : Cp p)‖ := by
  have he : (padE K p : ℝ) ≠ 0 := by exact_mod_cast (padE_pos (K := K) (p := p)).ne'
  rw [padRadius, ← exp_nat_mul, mul_div_cancel₀ _ he, exp_neg, exp_log, cp_norm_p]
  exact_mod_cast p.prop.pos


lemma padCenter_factor (v : FinEmb K p) :
    ∃ I, Ideal.span {(p.val : 𝓞 K)} = padCenter v ^ padE K p * I ∧ ¬ I ≤ padCenter v := by
  have m : (padBase p).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p.val : 𝓞 K)} := by
    simp [padBase, Ideal.map_span]
  have hn : (padBase p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [m]; simp [p.prop.ne_zero]
  have hu : ¬ IsUnit (padCenter v) := by rw [Ideal.isUnit_iff]; exact Ideal.IsPrime.ne_top inferInstance
  rw [padE, Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn, ← m]
  simp only [← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_not_isUnit hu hn).exists_eq_pow_mul_and_not_dvd

lemma le_padRadius_int (v : FinEmb K p) (x : 𝓞 K) (hx : x ∈ padCenter v) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨I,hi,hn⟩ := padCenter_factor v
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ I, y ∉ padCenter v := Set.not_subset.mp hn
  rw [mem_padCenter, not_lt] at hy'
  have hz : x ^ padE K p * y ∈ Ideal.span {(p.val : 𝓞 K)} :=
    hi.symm ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hz
  apply le_of_pow_le_pow_left₀ (padE_pos (K := K) (p := p)).ne' padRadius_pos.le
  rw [padRadius_pow]
  have h := congrArg (fun t : 𝓞 K => ‖v t‖) hz
  simp [norm_mul] at h
  calc
    _ ≤ _ * ‖v y‖ := le_mul_of_one_le_right (by positivity) hy'
    _ ≤ _ := h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (finEmb_norm_le_one ..))

lemma exists_uniform_int (v : FinEmb K p) :
    ∃ x : 𝓞 K, ‖v x‖ = padRadius K p := by
  by_contra! hn
  have h : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ padCenter v ^ n, ‖v (x : 𝓞 K)‖ < padRadius K p ^ n := by
    intro n hp
    induction n, Nat.pos_of_ne_zero hp using Nat.le_induction with
    | base => simpa only [pow_one] using fun x hx => (le_padRadius_int v x hx).lt_of_ne (hn x)
    | succ n hp ih =>
      rw [pow_succ, pow_succ]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        have := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega) y hy)
          (le_padRadius_int v z hz) (norm_nonneg _) padRadius_pos
        simpa [norm_mul] using this
      · intro y z h₁ h₂
        change ‖v (↑y + ↑z)‖ < _
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt h₁ h₂)
  obtain ⟨I,hi,_⟩ := padCenter_factor v
  have m : (p.val : 𝓞 K) ∈ padCenter v ^ padE K p :=
    (Ideal.mul_le_left (J := I)) (by rw [← hi]; exact Ideal.mem_span_singleton_self _)
  simpa [padRadius_pow] using h _ padE_pos.ne' _ m

lemma le_padRadius (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨y,hy,_⟩ := weak_single v x hx.le (fun _ => padRadius K p) (fun _ => padRadius_pos)
  have hy' : y ∈ padCenter v := by
    rw [mem_padCenter, ← sub_add_cancel (v y) (v x)]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
      (max_lt ((hy v rfl).trans padRadius_lt) hx)
  rw [← sub_add_cancel (v x) (v y)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_sub_rev]
  exact max_le (hy v rfl).le (le_padRadius_int v y hy')

lemma Unram.le_inv_p (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹ := by
  rw [← cp_norm_p, ← padRadius_pow (K := K), unram_iff_padE.mp h, pow_one]
  exact le_padRadius v hx


lemma cp_norm_eq_of_sub_lt {x y : Cp p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
  · have h' := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge

lemma exists_uniform_all (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x‖ = padRadius K p := by
  let f (u : AbsoluteValue K ℝ) := Classical.epsilon fun x : 𝓞 K => u x = padRadius K p
  have hf (v : FinEmb K p) : ‖v (f (padAV v))‖ = padRadius K p :=
    Classical.epsilon_spec (exists_uniform_int v)
  obtain ⟨x,hx⟩ := weak_int (fun v : FinEmb K p => f (padAV v)) (by intros _ _ h; rw [h])
    (fun _ => finEmb_norm_le_one ..) _ (fun _ => padRadius_pos (K := K) (p := p))
  exact ⟨x, fun v => (cp_norm_eq_of_sub_lt ((hx v).trans_eq (hf v).symm)).trans (hf v)⟩

end OAI.NumberTheory.RankCircuits
end
end
end


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Neck ====
section
/-! Place label attached to an embedding; norm characterization. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

lemma ord_p (v : V K) : v.ord (v.p : ℕ) = v.e := by
  have he : (v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {((v.p : ℕ) : 𝓞 K)} := by
    rw [v.under_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  have hi : Ideal.span {((v.p : ℕ) : 𝓞 K)} ≠ ⊥ := by simp [v.p.2.ne_zero]
  rw [v.ord_count (Nat.cast_ne_zero.mpr v.p.2.ne_zero), V.e,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ) v.asIdeal
      (by rwa [he]), he,
    ← map_natCast (algebraMap (𝓞 K) K), ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v hi]
  have h := congrArg Ideal.absNorm (v.maxPowDividing_eq_pow_multiplicity hi)
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow, map_pow] at h
  exact congrArg _ ((pow_right_strictMono₀ v.one_lt_q).injective h)

abbrev here (a : Emb K) : K →+* QL p := (via p).comp a.hom

section
omit [NumberField K]

lemma bound_here (a : Emb K) (x : 𝓞 K) : ‖here p a x‖ ≤ 1 :=
  (integral_iff p _).mp (IsIntegral.tower_top
    ((isIntegral_algHom_iff (here p a).toIntAlgHom (here p a).injective).mpr x.2))

def spot (a : Emb K) : 𝓞 K →+* kL p :=
  (red p).comp (OL.restrict p ((here p a).comp (algebraMap _ K)) (bound_here p a))

lemma spot_eq (a : Emb K) (x : 𝓞 K) : spot p a x = small p (here p a x) := by
  unfold spot
  rw [RingHom.comp_apply, ← small_coe, OL.coe_restrict]; rfl

lemma here_smul (a : Emb K) (g : GLoc p) (x : K) :
    here p (loc p g • a) x = g (here p a x) := via_loc p g _

lemma spot_smul (a : Emb K) (g : GLoc p) (x : 𝓞 K) :
    spot p (loc p g • a) x = air p g (spot p a x) := by
  rw [spot_eq, spot_eq, here_smul, air_small]

end

omit [NumberField K] in
private lemma p_mem (a : Emb K) : ((p : ℕ) : 𝓞 K) ∈ RingHom.ker (spot p a) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

def label (a : Emb K) : V K :=
  ⟨RingHom.ker (spot p a), RingHom.ker_isPrime _, by
    intro h
    have := p_mem p a
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.mpr p.2.ne_zero this⟩

lemma label_ideal (a : Emb K) : (label p a).asIdeal = RingHom.ker (spot p a) := by rfl

lemma label_smul (a : Emb K) (g : GLoc p) : label p (loc p g • a) = label p a := by
  ext x
  rw [label_ideal, label_ideal, RingHom.mem_ker, RingHom.mem_ker, spot_smul, map_eq_zero]

lemma prime_label (a : Emb K) : (label p a).p = p :=
  Subtype.ext (((Nat.dvd_prime p.2).mp (((label p a).mem_asIdeal_natCast _).mp
    (p_mem p a))).resolve_left (label p a).p.2.ne_one)

lemma unit_integral (a : Emb K) {x : K} (hx : x ≠ 0)
    (hi : 0 ≤ divisor x) (h : divisor x (label p a) = 0) : ‖here p a x‖ = 1 := by
  obtain ⟨z,rfl⟩ := lat_zero.mp ((lat_iff hx).mpr hi)
  rw [← small_ne_zero, ← spot_eq, Ne, ← RingHom.mem_ker, ← label_ideal, V.mem_iff _ hx]
  exact not_lt.mpr h.le

lemma unit (a : Emb K) {x : K} (hx : x ≠ 0) (h : (label p a).ord x = 0) :
    ‖here p a x‖ = 1 := by
  change divisor x (label p a) = 0 at h
  obtain ⟨y,hy,e⟩ := hit (0 ⊔ -divisor x) {label p a}
  have e0 : divisor (y : K) (label p a) = 0 := by
    simp [e _ (Finset.mem_singleton_self _), h]

  have wy := unit_integral p a y.ne_zero (le_sup_left.trans hy) e0
  have wx : ‖here p a (x*y)‖ = 1 := by
    apply unit_integral p a (mul_ne_zero hx y.ne_zero) <;> rw [divisor_mul hx y.ne_zero]
    · exact neg_le_iff_add_nonneg'.mp (le_sup_right.trans hy)
    · simp [e0, h]
  rwa [map_mul, norm_mul, wy, mul_one] at wx

theorem norm_pow_p (a : Emb K) {x : K} (hx : x ≠ 0) :
    ‖here p a x‖ ^ (label p a).e =
      ‖((p : ℕ) : QL p)‖ ^ (label p a).ord x := by
  let v := label p a
  have he : divisor ((p : ℕ) : K) v = v.e := by
    have := ord_p (label p a)
    rw [prime_label] at this
    exact this
  have h₁ := pow_ne_zero v.e hx
  have h₂ := zpow_ne_zero (v.ord x) (show ((p : ℕ) : K) ≠ 0 from Nat.cast_ne_zero.mpr p.2.ne_zero)
  have u := unit p a (div_ne_zero h₁ h₂) (by
    change divisor _ v = 0
    rw [divisor_div h₁ h₂, divisor_pow, divisor_zpow]
    simp [he, V.ord, mul_comm])
  rw [map_div₀, map_pow, map_zpow₀, map_natCast, norm_div, norm_pow, norm_zpow] at u
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (norm_p_pos p).ne')).mp u
end OAI.NumberTheory.RankCircuits.XL.North.Neck
end
end
end


end Conjectures.Bsd.ShaAvApproxP257S1Pads
