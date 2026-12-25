import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M05S1Pads

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported into Conjectures.Bsd.ShaAvApproxP257S1Pads namespace.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S1Pads


-- ==== SOURCE: OAI.NumberTheory.RankCircuits.XL.North.Spot ====
section
/-!
# Finite place bridge

`Neck` labels embeddings in QB by a finite place at p: take
the kernel of reduction after embedding to QL(p). There we show
the norm rule using the divisor at that place.

Here we complete the interface needed by Seed, with
`bridge : Seed.NFBridge`.

Counting: to count the embeddings with given label w, find a
principal divisor equal at all places above p to w. Field norm has
p-adic valuation f(w) on it. But each embedding with label w
contributes 1/e(w) and the others zero; hence the count is e(w) f(w).

For the orbit description, the inertia orbit has size at least
e by our inertia bound applied to a uniformizer. Residue action
shows that its first f Frobenius shifts are disjoint. But all these
still have the same place label. The count forces equality.

Approximation in the fixed field of the embedding stabilizer
is immediate via topological closure (contains ℚp) and Galois theory.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

private lemma tail_unit {I : D K} (h : ∀ v ∈ above K p, I v = 0) :
    ‖(I.norm : QL p)‖ = 1 := by
  refine D.span_ind (motive := fun J => ‖(J.norm : QL p)‖ = 1) I (by simp [D.norm_zero]) ?_ ?_ ?_
  · intro J L hj hl
    rw [D.norm_add, Rat.cast_mul, norm_mul, hj, hl, mul_one]
  · intro J hj
    rw [D.norm_neg, Rat.cast_inv, norm_inv, hj, inv_one]
  · intro v hv
    have ne : ¬ (p : ℕ) ∣ (v.p : ℕ) := by
      intro d
      have : p = v.p := Subtype.ext (((Nat.dvd_prime v.p.2).mp d).resolve_left p.2.ne_one)
      exact (Finsupp.mem_support_iff.mp hv) (h v (mem_above.mpr this.symm))
    rw [D.norm_atom, Rat.cast_natCast, v.q_eq, Nat.cast_pow, norm_pow, norm_nat_unit p ne, one_pow]

private lemma norm_product (x : Kˣ) :
    ‖((divisor (x : K)).norm : QL p)‖ = ∏ a : Emb K, ‖here p a x‖ := by
  rw [D.norm_divisor]
  have abs' (q : ℚ) : ‖((|q| : ℚ) : QL p)‖ = ‖(q : QL p)‖ := by
    rcases abs_choice q with h|h <;> simp [h]

  rw [abs', ← map_ratCast (via p)]
  change ‖via p (algebraMap ℚ QB (Algebra.norm ℚ (x : K)))‖ = _
  rw [Algebra.norm_eq_prod_embeddings, map_prod, norm_prod]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _ => rfl)).symm

theorem count (v : V K) (hv : v.p = p) :
    Set.ncard {a : Emb K | label p a = v} = v.e * v.f := by
  obtain ⟨x,_,hx⟩ := hit v.atom (above K p)
  have t := tail_unit p (I := divisor (x : K) - v.atom)
    (fun w hw => sub_eq_zero.mpr (hx w hw))
  rw [D.norm_sub, D.norm_atom, Rat.cast_div, Rat.cast_natCast,
    v.q_eq, hv, Nat.cast_pow, norm_div, norm_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (norm_p_pos p).ne'), norm_product] at t
  have h (a : Emb K) : ‖here p a (x : K)‖ ^ v.e =
      if label p a = v then ‖((p : ℕ) : QL p)‖ else 1 := by
    have val : (label p a).ord x = _ := hx _ (mem_above.mpr (prime_label p a))
    split
    · rename_i eq
      subst v
      rw [norm_pow_p p a x.ne_zero, val, V.atom_apply, ite_eq_left rfl, zpow_one]
    · rename_i ne
      rw [unit p a x.ne_zero (by rw [val, V.atom_apply, ite_eq_right (Ne.symm ne)]), one_pow]
  have u := congrArg (· ^ v.e) t
  rw [← Finset.prod_pow] at u
  simp only [h, ← Finset.prod_filter, Finset.prod_const, ← pow_mul] at u
  have : {a : Emb K | label p a = v} = (↑(Finset.univ.filter fun a => label p a = v) : Set (Emb K)) := by
    ext; simp
  rw [this, Set.ncard_coe_finset, mul_comm]
  exact (pow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective u

lemma count_spot (a : Emb K) :
    (Set.range (spot p a)).ncard = (p : ℕ) ^ (label p a).f := by
  rw [← Nat.card_coe_set_eq]
  calc
    _ = Nat.card (𝓞 K ⧸ RingHom.ker (spot p a)) :=
      (Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv).symm
    _ = (label p a).q := by rw [V.q, label_ideal, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = _ := by rw [V.q_eq, prime_label]

open Polynomial

lemma spot_exponent (a : Emb K) {i j : ℕ} (hi : i < (label p a).f) (hj : j < (label p a).f)
    (h : ∀ z, spot p a z ^ (p : ℕ)^i = spot p a z ^ (p : ℕ)^j) :
    i = j := by
  by_contra ne
  have lt := pow_right_strictMono₀ p.2.one_lt
  let P : Polynomial (kL p) := X ^ (p : ℕ)^i - X ^ (p : ℕ)^j
  have pn : P ≠ 0 := fun he => ne (lt.injective (by
      have := congrArg natDegree (sub_eq_zero.mp he)
      simpa using this))
  have le : (Set.range (spot p a)).ncard ≤ P.natDegree := by
    have : Set.range (spot p a) ⊆ (P.roots.toFinset : Set (kL p)) := by
      rintro _ ⟨z,rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots pn]
      simp [IsRoot.def, P, h]
    refine (Set.ncard_le_ncard this).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)

  rw [count_spot] at le
  apply le.not_gt
  refine (natDegree_sub_le ..).trans_lt ?_
  rw [natDegree_X_pow, natDegree_X_pow]
  exact max_lt (lt hi) (lt hj)

private abbrev ringlet (a : Emb K) := {b | ∃ g ∈ inertia p, loc p g • a = b}

private lemma ringlet_card (a : Emb K) : (label p a).e ≤ (ringlet p a).ncard := by
  obtain ⟨x,hx,hv⟩ := V.exists_at (label p a) 1
  refine (orbit_lower (p := p) (x := here p a x) ?_).trans ?_
  · have : (label p a).ord x = 1 := hv
    rw [norm_pow_p p _ hx, this, zpow_one]
  · have sub : Set.range (fun g : inertia p => (g : GLoc p) (here p a x)) ⊆
        (fun b => here p b x) '' ringlet p a := by
      rintro _ ⟨g,rfl⟩
      exact ⟨_, ⟨g,g.2,rfl⟩, here_smul p a g x⟩
    exact (Set.ncard_le_ncard sub ((ringlet p a).toFinite.image _)).trans Set.ncard_image_le

private lemma wraps (a : Emb K) :
    (ringlet p a).ncard = (label p a).e ∧
    ∀ b, label p a = label p b → ∃ g, loc p g • a = b := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let d := (label p a).f
  let f (t : ringlet p a × Fin d) := loc p (φ ^ t.2.val) • t.1.val
  have act (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ (p : ℕ)^t.2.val := by
    rcases t with ⟨⟨_,g,hg,rfl⟩,i⟩
    change spot p (loc p (φ ^ i.val) • (loc p g • a)) x = _
    rw [spot_smul, spot_smul, (air_eq_one p).mpr hg, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
    rfl
  have inj : Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have : i.val = j.val := spot_exponent p a i.isLt j.isLt fun x =>
      (act (b,i) x).symm.trans (h.symm ▸ act (c,j) x)
    obtain rfl := Fin.ext this
    exact Prod.ext (Subtype.ext (smul_left_cancel _ h)) rfl
  have reached (t) : ∃ g, loc p g • a = f t := by
    obtain ⟨g,_,h⟩ := t.1.2
    exact ⟨φ ^ t.2.val * g, by rw [map_mul, mul_smul, h]⟩

  have c : (Set.range f).ncard = (ringlet p a).ncard * d := by
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin]
  have all : Set.range f = {b | label p b = label p a} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨t,rfl⟩
      obtain ⟨g,h⟩ := reached t
      exact Set.mem_ofPred.mpr (by rw [← h, label_smul])
    · rw [count p _ (prime_label p a), c]
      exact Nat.mul_le_mul_right _ (ringlet_card p a)
  constructor
  · rw [all, count p _ (prime_label p a)] at c
    exact Nat.eq_of_mul_eq_mul_right (label p a).f_pos c.symm
  intro b h
  obtain ⟨t,rfl⟩ := show b ∈ Set.range f by rw [all]; exact h.symm
  exact reached t

theorem places : IsPlaceMap p (label (K := K) p) where
  prime := prime_label p
  norm_pow a x hx := by
    change ‖here p a x‖ ^ _ = _
    rw [norm_pow_p p a hx, norm_p, inv_zpow, zpow_neg]
  fiber a b := ⟨(wraps p a).2 b, by rintro ⟨g,rfl⟩; rw [label_smul]⟩
  count := count p
  inertia_count a := (wraps p a).1

theorem bridge : NFBridge where
  places _ _ _ p := ⟨_, places p⟩
  approx {K} _ _ p a y h ε he := by
    let S := Set.range (here p a)
    have base (x : ℚ_[p]) : algebraMap ℚ_[p] (QL p) x ∈ closure S := by
      refine (Padic.denseRange_ratCast p).induction_on x
        (isClosed_closure.preimage (continuous_algebraMap ℚ_[p] (QL p))) ?_
      exact fun q => subset_closure ⟨q, by simp⟩
    let F : IntermediateField ℚ_[p] (QL p) :=
      (here p a).fieldRange.topologicalClosure.toIntermediateField base
    have hy : y ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      intro g hg
      refine h g (Emb.ext fun x => (via p).injective ?_)
      change here p (loc p g • a) x = here p a x
      rw [here_smul]
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _
        (subset_closure (s := S) ⟨x,rfl⟩)
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (show y ∈ closure S from hy) ε he
    rw [dist_comm, dist_eq_norm] at hx
    exact ⟨x,hx⟩
end OAI.NumberTheory.RankCircuits.XL.North.Neck
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Pad.North ====
section
/-!
# XL bridge for ramification

Use OAI.NumberTheory.RankCircuits.XL.North to req the unramified norm bound, a
uniformizer theorem and a bound for the number of embeddings inducing
a fixed residue map.

The latter argument uses Spot's counting formula, residue cardinality
(`spot_exponent`) and Frobenius-translation trick (as in Spot's `wraps`);
we need an upper bound directly on a *residue* fiber rather than an
inertia orbit count.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes}

open XL.North

private def qe (p : Nat.Primes) : QL p ≃ₐ[ℚ_[p.val]] PadicAlgCl p.val :=
  IsAlgClosure.equiv _ _ _

private def j (p : Nat.Primes) : QL p →ₐ[ℚ_[p.val]] Cp p :=
  (IsScalarTower.toAlgHom _ _ _).comp (qe p).toAlgHom


private lemma j_norm (x : QL p) : ‖j p x‖ = ‖x‖ := by
  change ‖algebraMap _ _ (qe p x)‖ = _
  rw [norm_algebraMap, norm_one, mul_one, NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val]]
  simp [spectralNorm]

private lemma j_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) : ∃ y, j p y = e x := by
  obtain ⟨z,hz⟩ := exists_coe_padicAlgCl (mem_padAlg.mp hx)
  obtain ⟨y,rfl⟩ := (qe p).surjective z
  exact ⟨y,hz⟩

lemma ur_le (e : Pad p) : ur e ≤ padAlg e := by
  refine sup_le (padQ_le e) (adjoin_le_iff.mpr ?_)
  rintro x ⟨m,hm,hx⟩
  have h : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero _)
  exact alg_le_padAlg e (mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow h (by rw [hx]; exact isAlgebraic_one)))

lemma root_mem_ur (e : Pad p) {x : ℂ} {m : ℕ} (hm : ¬ p.val ∣ m)
    (hx : x ^ m = 1) : x ∈ ur e :=
  (show adjoin ℚ _ ≤ ur e from le_sup_right) (subset_adjoin _ _ ⟨m,hm,hx⟩)

lemma ur_bound {e : Pad p} {x : ℂ} (hx : x ∈ ur e) (hn : ‖e x‖ < 1) :
    ‖e x‖ ≤ (p.val : ℝ)⁻¹ := by
  let F := fixedField (XL.North.inertia p)
  have h : ur e ≤ (((F.map (j p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom) := by
    refine sup_le ?_ (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨z,rfl⟩
      exact ⟨_, F.algebraMap_mem z, ((j p).commutes z).trans (apply_padMap e z).symm⟩
    rintro z ⟨m,hm,hz⟩
    obtain ⟨y,hy⟩ := j_lift (ur_le e (root_mem_ur _ hm hz))
    have hy' : y ^ m = 1 := (j p).injective (show j p _ = j p _ by
      rw [map_pow, hy, ← map_pow, hz, map_one, map_one])
    exact ⟨y, (mem_fixedField_iff ..).mpr (fun g hg => inertia_root p hg hy' hm), hy⟩
  obtain ⟨y,hy,he⟩ := h hx
  change j p y = e x at he
  rw [← he, j_norm] at hn ⊢
  exact (unram_bound ((mem_fixedField_iff ..).mp hy) hn).trans_eq (norm_p p)


lemma residue_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ∃ z ∈ ur e, ‖e (x - z)‖ < 1 := by
  rcases hi.lt_or_eq with hi'|hi'
  · exact ⟨0, zero_mem _, by simpa⟩
  obtain ⟨y,hy⟩ := j_lift hx
  rw [← hy, j_norm] at hi hi'
  have hy0 := (small_ne_zero p).mpr hi'
  obtain ⟨n,hn,h⟩ := residue_torsion p hy0
  obtain ⟨z,hz,hzn⟩ := lift_root p h hn
  refine ⟨e.symm (j p z), root_mem_ur e hn ?_, ?_⟩
  · rw [← map_pow, ← map_pow, hzn, map_one, map_one]
  rw [map_sub, e.apply_symm_apply, ← hy, ← map_sub, j_norm]
  exact (small_eq_iff p hi ((small_ne_zero p).mp (hz ▸ hy0)).le).mp hz.symm

lemma residue {e : Pad p} {g : AutC} (hg : g ∈ OAI.NumberTheory.ShaFiniteness.inertia e)
    {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1 := by
  obtain ⟨z,hz,h⟩ := residue_lift hx hi
  rw [show g x - x = g (x - z) - (x - z) by rw [map_sub, (show Fixes g _ from hg) z hz]; ring, map_sub]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [(fixes_padQ_of_inertia hg).pad_norm (sub_mem hx (ur_le e hz)), norm_neg, max_self]
  exact h


open XL.Seed XL.North.Neck
variable {K : Type} [Field K] [NumberField K]

private def push (p : Nat.Primes) (a : Emb K) : FinEmb K p :=
  (j p).toRingHom.comp (here p a)


private lemma surj : Function.Surjective (push (K := K) p) := by
  refine ((Fintype.bijective_iff_injective_and_card (push (K := K) p)).mpr ⟨?_, ?_⟩).2
  · intro _ _ h; exact Emb.ext fun x => (via p).injective ((j p).injective (DFunLike.congr_fun h x))
  · refine (Emb.card K).trans ((Embeddings.card K (PadicComplex p.val)).symm.trans ?_)
    exact @Fintype.card_congr _ _ (Embeddings.instFintypeRingHom K (PadicComplex p.val)) _ (Equiv.refl _)

open scoped Classical in
public def cluster (v : FinEmb K p) : Finset (FinEmb K p) :=
  Finset.univ.filter fun w => ∀ x : 𝓞 K, ‖w x - v x‖ < 1

lemma mem_cluster {v w : FinEmb K p} :
    w ∈ cluster v ↔ ∀ x : 𝓞 K, ‖w x - v x‖ < 1 := by
  simp [cluster]

private lemma cluster_bound (a : Emb K) :
    (cluster (push p a)).card ≤ (label p a).e := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let c := cluster (push p a)
  choose b hb using fun w : c => surj w.val
  have sb (w : c) : spot p (b w) = spot p a := by
    refine RingHom.ext fun x => ?_
    rw [spot_eq, spot_eq, small_eq_iff p (bound_here ..) (bound_here ..), ← j_norm, map_sub]
    change ‖push p (b w) _ - _‖ < 1
    rw [hb]
    exact mem_cluster.mp w.property x
  let v := label p a
  have lb (w : c) : label p (b w) = label p a := by
    ext; rw [label_ideal, label_ideal, sb]
  let s := {x : Emb K | label p x = v}
  let f (t : c × Fin v.f) : s :=
    ⟨loc p (φ ^ t.2.val) • b t.1, (label_smul ..).trans (lb _)⟩
  have hit (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ p.val ^ t.2.val := by
    dsimp only [f]
    rw [spot_smul, sb, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
  have hf : Function.Injective f := by
    rintro ⟨w,i⟩ ⟨z,k⟩ h
    obtain rfl : i = k := Fin.ext (spot_exponent p a i.isLt k.isLt fun x =>
      (hit (w,i) x).symm.trans (h.symm ▸ hit (z,k) x))
    have he : b w = b z := smul_left_cancel _ (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (by rw [← hb w, ← hb z, he])) rfl
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard, Nat.card_coe_set_eq] at hc
  rw [show s.ncard = _ from count p _ (prime_label p a)] at hc
  exact Nat.le_of_mul_le_mul_right hc v.f_pos

lemma exists_uniform_aux (v : FinEmb K p) :
    ∃ x : K, ∃ n ≥ (cluster v).card, ‖v x‖ ^ n = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,rfl⟩ := surj v
  obtain ⟨x,h0,hx⟩ := V.exists_at (label p a) 1
  refine ⟨x,_,cluster_bound a,?_⟩
  change ‖j p (here p a x)‖ ^ _ = _
  rw [j_norm, norm_pow_p p a h0, show (label p a).ord x = 1 from hx, zpow_one, norm_p]

end OAI.NumberTheory.ShaFiniteness.Ram
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Pad.Orbit ====
section
/-!
# Absolute inertia orbits

We use the finite coset space of embeddings under absolute inertia.
-/

section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes}

section
variable (K : Amb) (e : Pad p)

/-- Base change to the unramified field. -/
def loc : Amb := K ⊔ ur e

/-- Stabilizer on K. -/
def stab : Subgroup (inertia e) := (fixer K).subgroupOf _

/-- Orbit under inertia. -/
abbrev Orbit := inertia e ⧸ stab K e

def mk {e : Pad p} (g : inertia e) : Orbit K e := g

/-- Ramification index. -/
def idx : ℕ := (stab K e).index

end

variable {K L : Amb} {e : Pad p}


instance [NumberField K] : (stab K e).FiniteIndex :=
  Subgroup.instFiniteIndex_subgroupOf _ _

scoped instance [NumberField K] : Fintype (Orbit K e) :=
  Fintype.ofFinite _

lemma le_loc : K ≤ loc K e := le_sup_left
lemma ur_le_loc : ur e ≤ loc K e := le_sup_right

lemma mem_loc {x : ℂ} :
    x ∈ loc K e ↔ ∀ g : inertia e, g ∈ stab K e → g.val x = x := by
  rw [mem_iff_fixed]
  exact ⟨fun h g hg => h _ (fixes_sup.mpr ⟨hg,g.property⟩),
    fun h g hg => h ⟨g,(fixes_sup.mp hg).2⟩ (fixes_sup.mp hg).1⟩

lemma loc_mono (h : K ≤ L) : loc K e ≤ loc L e :=
  sup_le_sup_right h _

lemma stab_anti (h : K ≤ L) : stab L e ≤ stab K e :=
  fun _ hg => fixer_le.mpr h hg

lemma mk_surjective : Function.Surjective (mk K (e := e)) :=
  QuotientGroup.mk_surjective

lemma mk_out (a : Orbit K e) : mk K a.out = a :=
  Quotient.out_eq a

scoped instance : One (Orbit K e) := ⟨mk K 1⟩

lemma mk_one : mk K (1 : inertia e) = 1 := rfl

lemma mk_eq {g h : inertia e} :
    mk K g = mk K h ↔ g⁻¹ * h ∈ stab K e :=
  QuotientGroup.eq

lemma mk_eq_one {g : inertia e} : mk K g = 1 ↔ g ∈ stab K e := by
  rw [eq_comm, ← mk_one, mk_eq, inv_one, one_mul]

lemma smul_mk (g h : inertia e) : g • mk K h = mk K (g * h) := rfl

def rep (a : Orbit K e) : AutC := a.out.val

lemma rep_mk (g : inertia e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (mk K g) x = g.val x := by
  have h := mem_loc.mp hx _ (mk_eq.mp (mk_out (mk K g)))
  exact (rep (mk K g)).eq_symm_apply.mp h.symm

lemma rep_one {x : ℂ} (hx : x ∈ loc K e) : rep (1 : Orbit K e) x = x :=
  rep_mk 1 hx

lemma rep_smul (g : inertia e) (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (g • a) x = g.val (rep a x) := by
  obtain ⟨h,rfl⟩ := mk_surjective a
  rw [smul_mk, rep_mk _ hx, rep_mk _ hx]; rfl

def emb (a : Orbit K e) : FinEmb K p :=
  padRes K ((rep a).trans e)

lemma emb_one : emb (1 : Orbit K e) = padRes K e :=
  RingHom.ext fun x => congrArg e (rep_one (le_loc x.property))

lemma emb_mk (g : inertia e) (x : K) :
    emb (mk K g) x = e (g.val x) :=
  congrArg e (rep_mk g (le_loc x.property))

lemma emb_injective : Function.Injective (emb (K := K) (e := e)) := by
  intro a b h
  rw [← mk_out a, ← mk_out b, mk_eq]
  change a.out.val⁻¹ * b.out.val ∈ fixer K
  exact mem_fixer_iff.mpr fun x hx => e.injective (DFunLike.congr_fun h ⟨x,hx⟩)


variable [NumberField K]

lemma card_orbit : Fintype.card (Orbit K e) = idx K e :=
  Nat.card_eq_fintype_card.symm

lemma idx_pos : 0 < idx K e := by
  rw [← card_orbit]; exact Fintype.card_pos

lemma loc_le : loc K e ≤ padAlg e :=
  sup_le ((le_alg K).trans (alg_le_padAlg e)) (ur_le e)

lemma rep_mem (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) : rep a x ∈ padAlg e :=
  (fixes_padQ_of_inertia a.out.property).map_mem_padAlg (loc_le hx)

lemma rep_norm (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    ‖e (rep a x)‖ = ‖e x‖ :=
  (fixes_padQ_of_inertia a.out.property).pad_norm (loc_le hx)

lemma emb_mem (a : Orbit K e) : emb a ∈ cluster (padRes K e) := by
  refine mem_cluster.mpr fun x => ?_
  change ‖e (rep a x) - e x‖ < 1
  rw [← map_sub]
  exact residue a.out.property (loc_le (le_loc (x : K).property))
    (finEmb_norm_le_one (padRes K e) x)

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Pad.Radius ====
section
/-!
# Uniformizers and inertia

We have a uniformizer candidate from XL with norm p^{-1/r},
where r is at least the size of the residue class. Taking a product
over absolute inertia conjugates gives the opposite inequality.
It also shows that absolute inertia indeed realizes all the
embeddings in a single residue class.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}

open Real

def rad (K : Amb) (e : Pad p) : ℝ := exp (-log p.val / idx K e)

lemma invp_pos (p : Nat.Primes) : 0 < (p.val : ℝ)⁻¹ :=
  inv_pos_of_pos (by exact_mod_cast p.property.pos)

omit [NumberField K] in
lemma rad_pos : 0 < rad K e := exp_pos _

lemma rad_lt : rad K e < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.property.one_lt)))
    (Nat.cast_pos.mpr idx_pos))

lemma rad_pow : rad K e ^ idx K e = (p.val : ℝ)⁻¹ := by
  rw [rad, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr idx_pos).ne', exp_neg,
    exp_log (by exact_mod_cast p.property.pos)]

open scoped Classical

private def images (K : Amb) [NumberField K] (e : Pad p) (x : ℂ) :=
  Finset.univ.image (fun a : Orbit K e => rep a x)


private lemma image_pow {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) :
    ‖e x‖ ^ (images K e x).card ≤ (p.val : ℝ)⁻¹ := by
  let s := images K e x
  have perm {g : AutC} (hg : g ∈ inertia e) {y} (hy : y ∈ s) : g y ∈ s := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rep_smul ⟨g,hg⟩ a hx⟩
  have hm : (∏ y ∈ s, y) ∈ ur e := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    rw [map_prod]
    refine Finset.prod_bijective g g.bijective
      (fun y => ⟨perm hg, fun hy => ?_⟩) (fun _ _ => rfl)
    exact g.symm_apply_apply y ▸ perm ((inertia e).inv_mem hg) hy
  have he : ‖e (∏ y ∈ s, y)‖ = ‖e x‖ ^ s.card := by
    rw [map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact rep_norm a hx
  have hs : 0 < s.card := by simp [s, images]
  exact he ▸ ur_bound hm (he.trans_lt (pow_lt_one₀ (norm_nonneg _) lt hs.ne'))


lemma le_rad {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) : ‖e x‖ ≤ rad K e := by
  apply le_of_pow_le_pow_left₀ (idx_pos (K := K) (e := e)).ne' rad_pos.le
  rw [rad_pow]
  refine le_trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le ?_) (image_pow hx lt)
  rw [← card_orbit, ← Finset.card_univ]
  exact Finset.card_image_le

structure Uniform (K : Amb) (e : Pad p) (x : ℂ) : Prop where
  mem : x ∈ loc K e
  norm : ‖e x‖ = rad K e

lemma Uniform.inj {x} (hx : Uniform K e x) :
    Function.Injective (fun a : Orbit K e => rep a x) := by
  have h := image_pow hx.mem (hx.norm.trans_lt rad_lt)
  rw [hx.norm, ← rad_pow (K := K) (e := e)] at h
  have hi := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp h
  rw [← card_orbit, ← Finset.card_univ] at hi
  simpa using Finset.card_image_iff.mp (hi.antisymm' Finset.card_image_le)

private lemma orbit_result (K : Amb) [NumberField K] (e : Pad p) :
    cluster (padRes K e) = Finset.univ.image (emb (K := K) (e := e)) ∧
      ∃ x : K, Uniform K e x := by
  obtain ⟨x,n,hn,hx⟩ := exists_uniform_aux (padRes K e)
  change ‖e x‖ ^ n = _ at hx
  let S := Finset.univ.image (emb (K := K) (e := e))
  have hc : S.card = idx K e := (Finset.card_image_of_injective _ emb_injective).trans
    (Finset.card_univ.trans card_orbit)
  have hs : S ⊆ cluster (padRes K e) := Finset.image_subset_iff.mpr fun a _ => emb_mem a
  have hm := le_loc (e := e) x.property
  have hl : ‖e x‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)).not_ge
      ((one_le_pow₀ h).trans_eq hx)
  have hu := le_rad hm hl
  have hn' : n ≤ idx K e := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp
    ((rad_pow (K := K) (e := e)).trans_le
      (hx.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hu _)))
  refine ⟨(Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hn.trans hn')).symm,
    x, hm, hu.antisymm (le_of_pow_le_pow_left₀
      (idx_pos (K := K) (e := e)).ne' (norm_nonneg _) ?_)⟩
  rw [rad_pow, ← hx, hn'.antisymm (by rw [← hc]; exact (Finset.card_le_card hs).trans hn)]


lemma exists_uniform (K : Amb) [NumberField K] (e : Pad p) : ∃ x : 𝓞 K, Uniform K e x := by
  obtain ⟨y,hy⟩ := (orbit_result K e).2
  let v := padRes K e
  obtain ⟨x,hx,_⟩ := weak_single v y (hy.norm.trans_le rad_lt.le)
    (fun _ => rad K e) (fun _ => rad_pos)
  exact ⟨x, le_loc (x : K).property, (cp_norm_eq_of_sub_lt
    ((hx v rfl).trans_eq hy.norm.symm)).trans hy.norm⟩

lemma cluster_iff {w : FinEmb K p} :
    w ∈ cluster (padRes K e) ↔ ∃ a : Orbit K e, emb a = w := by
  simp [(orbit_result K e).1]

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Pad.Expansion ====
section
/-!
# Expansion in a local uniformizer
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {e : Pad p}

open Polynomial


lemma cp_sum_dominant {ι : Type*} {s : Finset ι} {f : ι → Cp p}
    {i : ι} (hi : i ∈ s) (pos : 0 < ‖f i‖)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  apply cp_norm_eq_of_sub_lt
  rw [← Finset.sum_erase_eq_sub hi]
  rcases (s.erase i).eq_empty_or_nonempty with h0|hne
  · simpa [h0] using pos
  obtain ⟨j,hj,hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  exact hj'.trans_lt (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))

/-- If the powers have values distinct modulo the value group of N,
the evaluation norm is at least the norm of every term. -/
lemma term_le (N : Amb) {x : ℂ} (pos : 0 < ‖e x‖) (lt : ‖e x‖ < 1) {d : ℕ}
    (gap : ∀ y ∈ N, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖ ^ d)
    {P : ℂ[X]} (hP : ∀ i, P.coeff i ∈ N) (hd : P.natDegree < d)
    {i : ℕ} (hi : i < d) :
    ‖e (P.coeff i)‖ * ‖e x‖ ^ i ≤ ‖e (P.eval x)‖ := by
  let f j := e (P.coeff j * x ^ j)
  have eh j : ‖f j‖ = ‖e (P.coeff j)‖ * ‖e x‖ ^ j := by simp [f, norm_mul]
  have ne {j k : ℕ} (l : j < k) (hk : k < d) (pk : 0 < ‖f k‖) :
      ‖f j‖ ≠ ‖f k‖ := by
    intro eq
    have rat : ‖e (P.coeff j / P.coeff k)‖ = ‖e x‖ ^ (k - j) := by
      rw [eh] at pk
      rw [map_div₀, norm_div, div_eq_iff (left_ne_zero_of_mul pk.ne')]
      apply mul_right_cancel₀ (pow_pos pos j).ne'
      rw [← eh, eq, eh, mul_comm (_ ^ (k-j)), mul_assoc, ← pow_add, Nat.sub_add_cancel l.le]
    have h := gap _ (N.div_mem (hP j) (hP k))
      (rat.trans_lt (pow_lt_one₀ pos.le lt (by omega)))
    exact (pow_right_strictAnti₀ pos lt (by omega)).not_ge (rat.symm.trans_le h)
  rw [← eh, eval_eq_sum_range' hd, map_sum]
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range d) (fun j => ‖f j‖)
    ⟨i, Finset.mem_range.mpr hi⟩
  refine (h i (Finset.mem_range.mpr hi)).trans ?_
  by_cases pk : 0 < ‖f k‖
  · refine (cp_sum_dominant hk pk fun j hj hn => (h j hj).lt_of_ne ?_).ge
    rcases hn.lt_or_gt with l|l
    · exact ne l (Finset.mem_range.mp hk) pk
    · exact fun e => ne l (Finset.mem_range.mp hj) (pk.trans_eq e.symm) e.symm
  exact (not_lt.mp pk).trans (norm_nonneg _)


variable {K : Amb} [NumberField K] {x : ℂ}

/-- Integral interpolation across the absolute inertia orbit. -/
lemma Uniform.expand (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ a : Orbit K e, P.eval (rep a x) = rep a y := by
  classical
  let s : Finset (Orbit K e) := Finset.univ
  let r (a : Orbit K e) := rep a y
  let P := Lagrange.interpolate s (fun a => rep a x) r
  have he (a : Orbit K e) : P.eval (rep a x) = rep a y :=
    Lagrange.eval_interpolate_at_node _ hx.inj.injOn (Finset.mem_univ a)
  have h0 := he 1
  rw [rep_one hx.mem, rep_one hy] at h0
  have hd : P.degree < s.card := Lagrange.degree_interpolate_lt _ hx.inj.injOn
  have hP i : P.coeff i ∈ ur e := by
    rw [mem_iff_fixed]
    intro g hg
    have h : P.map g.toRingHom = P := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hx.inj.injOn
        (degree_map_le.trans_lt hd) hd (fun a _ => ?_)
      let u : inertia e := ⟨g,hg⟩
      rw [he, ← smul_inv_smul u a, rep_smul _ _ hx.mem, rep_smul _ _ hy]
      change (P.map g.toRingHom).eval (g.toRingHom _) = _
      rw [eval_map_apply, he]
      rfl
    exact (coeff_map g.toRingHom i).symm.trans (congrArg (fun Q => Q.coeff i) h)

  have hdn : P.natDegree < idx K e := by
    by_cases hz : P = 0
    · simpa [hz] using (idx_pos (K := K) (e := e))
    rw [natDegree_lt_iff_degree_lt hz]
    simpa only [s, Finset.card_univ, card_orbit] using hd
  refine ⟨P, fun i => ?_, he⟩
  rcases lt_or_ge i (idx K e) with hil|hig
  · have pos := rad_pos.trans_eq hx.norm.symm
    have lt := hx.norm.trans_lt rad_lt
    have hb := term_le _ pos lt
      (fun _ hm hlt => (ur_bound hm hlt).trans_eq (by rw [hx.norm, rad_pow])) hP hdn hil
    rw [h0, hx.norm] at hb
    by_contra! hn
    have hi' : ‖e (P.coeff i)‖⁻¹ ≤ (p.val : ℝ)⁻¹ := by
      have hv : ‖e (P.coeff i)⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hn
      simpa using ur_bound ((ur e).inv_mem (hP i)) hv
    have hr := pow_right_strictAnti₀ (rad_pos (K := K) (e := e)) rad_lt hil
    refine (hi'.trans_lt (rad_pow.symm.trans_lt hr)).not_ge ?_
    rw [← one_div, le_div_iff₀' (zero_lt_one.trans hn)]
    exact hb.trans hi
  · simp [coeff_eq_zero_of_natDegree_lt (hdn.trans_le hig)]


lemma cp_le {a b : cpInt p} (h : a ∣ b) : ‖(b : Cp p)‖ ≤ ‖(a : Cp p)‖ := by
  obtain ⟨z,rfl⟩ := h
  change ‖(a : Cp p) * z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.property

def Uniform.node (hx : Uniform K e x) (a : Orbit K e) : cpInt p :=
  ⟨e (rep a x), (rep_norm a hx.mem).trans_le (hx.norm.trans_le rad_lt.le)⟩

lemma Uniform.node_injective (hx : Uniform K e x) : Function.Injective hx.node :=
  fun _ _ h => hx.inj (e.injective (congrArg Subtype.val h))

lemma Uniform.expand_cp (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : Polynomial (cpInt p),
      ∀ a, (↑(P.eval (hx.node a) : cpInt p) : Cp p) = e (rep a y) := by
  obtain ⟨P,hP,h⟩ := hx.expand hy hi
  let i := algebraMap (cpInt p) (Cp p)
  have hl : P.map e.toRingHom ∈ lifts i := (lifts_iff_coeff_lifts ..).mpr (fun j => by
    rw [coeff_map]; exact ⟨⟨_, hP j⟩, rfl⟩)
  obtain ⟨Q,hQ⟩ := (mem_lifts ..).mp hl
  refine ⟨Q,fun a => ?_⟩
  change i _ = _
  rw [← eval_map_apply, hQ]
  change (P.map _).eval (e.toRingHom _) = _
  rw [eval_map_apply, h]
  rfl


lemma Uniform.distance_le (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) (a b : Orbit K e) :
    ‖e (rep a y) - e (rep b y)‖ ≤ ‖e (rep a x) - e (rep b x)‖ := by
  obtain ⟨P,hP⟩ := hx.expand_cp hy hi
  rw [← hP, ← hP]
  exact cp_le (sub_dvd_eval_sub (hx.node a) (hx.node b) P)

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Pad.Contact ====
section
/-!
# Inertia contacts
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real

section
variable {v w : FinEmb K p}

section

def sep (v w : FinEmb K p) : ℝ :=
  ⨆ x : 𝓞 K, ‖v x - w x‖

lemma sep_symm (v w : FinEmb K p) : sep v w = sep w v :=
  iSup_congr fun _ => norm_sub_rev _ _

private lemma up (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le (finEmb_norm_le_one ..) (finEmb_norm_le_one ..)

lemma sep_le (v w : FinEmb K p) : sep v w ≤ 1 :=
  ciSup_le (up v w)

lemma le_sep (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ sep v w :=
  le_ciSup (f := fun x : 𝓞 K => ‖v x - w x‖) ⟨1, by rintro _ ⟨y,rfl⟩; exact up _ _ _⟩ x

lemma contact_eq (v w : FinEmb K p) : padContact v w = -log (sep v w) := by
  dsimp only [padContact, Conjectures.Bsd.ShaAvCoarseV1.padContact, sep]; ring

lemma contact_self (v : FinEmb K p) : padContact v v = 0 := by
  rw [contact_eq, show sep v v = 0 by dsimp only [sep]; simp, log_zero, neg_zero]


lemma contact_nonneg (v w : FinEmb K p) : 0 ≤ padContact v w := by
  rw [contact_eq]
  exact neg_nonneg.mpr (log_nonpos ((norm_nonneg _).trans (le_sep v w 0)) (sep_le v w))

end

private lemma outside (h : w ∉ cluster v) : ∃ x : 𝓞 K, ‖v x - w x‖ = 1 := by
  rw [mem_cluster] at h
  push Not at h
  obtain ⟨x,h⟩ := h
  exact ⟨x, (norm_sub_rev ..).trans (h.antisymm' (up ..))⟩

lemma sep_one (h : w ∉ cluster v) : sep v w = 1 := by
  obtain ⟨x,h⟩ := outside h
  exact (sep_le ..).antisymm (h ▸ le_sep v w x)

end

variable {x : ℂ}

lemma Uniform.sep (hx : Uniform K e x) (a b : Orbit K e) :
    sep (emb a) (emb b) = ‖e (rep a x) - e (rep b x)‖ := by
  apply le_antisymm
  · exact ciSup_le fun y => hx.distance_le (le_loc (y : K).property)
      (finEmb_norm_le_one (padRes K e) y) a b
  · obtain ⟨y,hy⟩ := exists_uniform K e
    exact (hy.distance_le hx.mem (hx.norm.trans_le rad_lt.le) a b).trans (le_sep (emb a) (emb b) y)

lemma sep_orbit_pos {a b : Orbit K e} (h : a ≠ b) : 0 < sep (emb a) (emb b) := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.sep, norm_pos_iff, sub_ne_zero]
  exact e.injective.ne (hx.inj.ne h)


lemma sep_pos {v w : FinEmb K p} (h : v ≠ w) : 0 < sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    rw [← emb_one] at h ⊢
    exact sep_orbit_pos (ne_of_apply_ne _ h)
  · rw [sep_one hw]; exact zero_lt_one

lemma sep_attained (v w : FinEmb K p) : ∃ x : 𝓞 K, ‖v x - w x‖ = sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    obtain ⟨x,hx⟩ := exists_uniform K e
    rw [← emb_one]
    exact ⟨x, (hx.sep 1 b).symm⟩
  · rw [sep_one hw]; exact outside hw

def cost (a : Orbit K e) : ℝ := padContact (padRes K e) (emb a)


lemma Uniform.cost (hx : Uniform K e x) (a : Orbit K e) :
    cost a = -log ‖e x - e (rep a x)‖ := by
  rw [Ram.cost, ← emb_one, contact_eq, hx.sep, rep_one hx.mem]

lemma cost_nonneg (a : Orbit K e) : 0 ≤ cost a := contact_nonneg _ _

lemma cost_one : cost (1 : Orbit K e) = 0 := by
  rw [cost, emb_one, contact_self]

lemma Uniform.sep_pos (hx : Uniform K e x) {a : Orbit K e} (h : a ≠ 1) :
    0 < ‖e x - e (rep a x)‖ := by
  have hp := sep_orbit_pos h.symm
  rwa [hx.sep, rep_one hx.mem] at hp

lemma cost_lb {a : Orbit K e} (h : a ≠ 1) : log p.val / idx K e ≤ cost a := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.cost, le_neg, ← neg_div, ← log_exp (-log p.val / idx K e)]
  refine log_le_log (hx.sep_pos h) ?_
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg, rep_norm a hx.mem, hx.norm, max_self]
  exact le_rfl


lemma diff_eq (K : Amb) [NumberField K] (e : Pad p) :
    localDiff K e = ∑ a : Orbit K e, cost a := by
  dsimp only [localDiff, localDiffAt, Conjectures.Bsd.ShaAvCoarseV1.localDiff, Conjectures.Bsd.ShaAvCoarseV1.localDiffAt]; rw [finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective _ emb_injective _ _ (fun w hw => ?_) (fun _ => rfl)).symm
  change padContact (padRes K e) w = 0
  rw [contact_eq, sep_one (fun h => hw (cluster_iff.mp h)), log_one, neg_zero]

lemma diff_nonneg (K : Amb) [NumberField K] (e : Pad p) : 0 ≤ localDiff K e := by
  rw [diff_eq]
  exact Finset.sum_nonneg fun _ _ => cost_nonneg _

lemma diff_zero_of (h : ∀ a : Orbit K e, a = 1) : localDiff K e = 0 := by
  rw [diff_eq]
  exact Finset.sum_eq_zero fun a _ => by rw [h a, cost_one]

lemma diff_lb (h : ∃ a : Orbit K e, a ≠ 1) : log p.val / 2 ≤ localDiff K e := by
  classical
  have h2 : 2 ≤ idx K e := by
    rw [← card_orbit]
    obtain ⟨a,ha⟩ := h
    have : Nontrivial (Orbit K e) := ⟨a,1,ha⟩
    exact Fintype.one_lt_card
  have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Orbit K e)), cost_one, zero_add]
  refine le_trans ?_ (Finset.sum_le_sum (fun a ha => cost_lb (Finset.ne_of_mem_erase ha)))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_orbit, Nat.cast_sub (by omega), Nat.cast_one, ← mul_div_assoc]

  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr idx_pos)]
  nlinarith [show (2 : ℝ) ≤ idx K e by exact_mod_cast h2]

lemma diff_zero_iff : localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K := by
  constructor
  · intro h g hg
    suffices mk K (⟨g,hg⟩ : inertia e) = 1 from mk_eq_one.mp this
    by_contra ne
    have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
    have := diff_lb ⟨_,ne⟩
    linarith
  · intro h
    apply diff_zero_of
    intro a
    rw [← mk_out a, mk_eq_one]
    exact h _ a.out.property

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
end


end Conjectures.Bsd.ShaAvApproxP257S1Pads
