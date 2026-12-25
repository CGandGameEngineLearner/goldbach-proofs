import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M04PoincareDescent

/-!
Isolated port part 5/5 (16 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareDescent

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Contact ===
section
/-!
# Inertia contacts
-/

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
  unfold padContact Conjectures.Bsd.ShaAvCoarseV1.padContact; exact zero_sub _

lemma contact_self (v : FinEmb K p) : padContact v v = 0 := by
  rw [contact_eq]; simp [sep]


lemma contact_nonneg (v w : FinEmb K p) : 0 ≤ padContact v w := by
  rw [contact_eq]; exact neg_nonneg.mpr (log_nonpos ((norm_nonneg _).trans (le_sep v w 0)) (sep_le v w))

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
  change ∑ᶠ w, padContact (padRes K e) w = ∑ a : Orbit K e, cost a
  rw [finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective _ emb_injective _ _ (fun w hw => ?_) (fun _ => rfl)).symm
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
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Contact ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Columns ===
section
/-!
# The integral column lattice

View columns indexed by finite embeddings over p, integral over cpInt,
generated by images of global integers of K. Suppose the entries on a
set of rows T are required to vanish; what can we say about the value on
another row v?

Its maximum norm is at least the product of separations (v,t), t ∈ T:
take pointwise product after shifting by scalars. Conversely,
on the inertia cluster of v the entries are interpolated integrally
in a uniformizer; taking account of the roots at t gives the upper bound.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real

open scoped Classical

def table (p : Nat.Primes) : 𝓞 K →+* (FinEmb K p → cpInt p) :=
  RingHom.pi cpIntEmb

def cols (K : Amb) (p : Nat.Primes) : Submodule (cpInt p) (FinEmb K p → cpInt p) :=
  Submodule.span _ (Set.range (table p))


lemma table_mem (x : 𝓞 K) : table p x ∈ cols K p :=
  Submodule.subset_span ⟨x,rfl⟩

lemma cols_attain (v : FinEmb K p) (t : Finset (FinEmb K p)) :
    ∃ c ∈ cols K p, (∀ w ∈ t, c w = 0) ∧ ‖(c v : Cp p)‖ = ∏ w ∈ t, sep v w := by
  choose x hx using sep_attained v
  let c := ∏ w ∈ t, (table p (x w) - algebraMap _ _ (table p (x w) w))
  let A := Algebra.adjoin (cpInt p) (Set.range (table (K := K) p))
  have ha : A.toSubmodule = cols K p := by
    rw [Algebra.adjoin_eq_span]
    rw [show Submonoid.closure (Set.range (table (K := K) p)) = _
          from Submonoid.closure_eq (table p).range.toSubmonoid]
    rfl
  refine ⟨c, ?_, fun w hw => ?_, ?_⟩
  · rw [← ha]
    change ∏ w ∈ t, _ ∈ A
    exact prod_mem fun w _ =>
      A.sub_mem (Algebra.subset_adjoin ⟨_,rfl⟩) (A.algebraMap_mem _)
  · unfold c
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero hw (sub_self _)
  · unfold c
    rw [Finset.prod_apply]
    change ‖algebraMap (cpInt p) (Cp p) _‖ = _
    rw [map_prod, norm_prod]
    exact Finset.prod_congr rfl (fun w _ => hx w)


open Polynomial
variable {c : FinEmb K p → cpInt p}

lemma cols_expand (hc : c ∈ cols K p) {x : ℂ} (hx : Uniform K e x) :
    ∃ P : Polynomial (cpInt p), ∀ a, P.eval (hx.node a) = c (emb a) := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩ := hy
    obtain ⟨P,hP⟩ := hx.expand_cp (le_loc (z : K).property)
      (finEmb_norm_le_one (padRes K e) z)
    exact ⟨P, fun a => Subtype.ext (hP a)⟩
  | zero => exact ⟨0,fun _ => eval_zero⟩
  | add y z _ _ hy hz =>
    obtain ⟨P,hP⟩ := hy
    obtain ⟨Q,hQ⟩ := hz
    exact ⟨P+Q, fun a => by rw [eval_add, hP, hQ, Pi.add_apply]⟩
  | smul k y _ hy =>
    obtain ⟨P,hP⟩ := hy
    exact ⟨C k * P, fun a => by rw [eval_mul, eval_C, hP, Pi.smul_apply, smul_eq_mul]⟩

private lemma root_dvd {R ι : Type*} [CommRing R] [IsDomain R] {f : ι → R}
    (hf : Function.Injective f) {s : Finset ι} {P : Polynomial R}
    (hz : ∀ i ∈ s, P.eval (f i) = 0) (y : R) :
    ∏ i ∈ s, (y - f i) ∣ P.eval y := by
  have h : ∏ i ∈ s, (X - C (f i)) ∣ P := by
    by_cases hp : P = 0
    · rw [hp]; exact dvd_zero _
    have hl : s.val.map f ≤ P.roots := by
      rw [Multiset.le_iff_subset (s.nodup.map hf)]
      intro z hz'
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hz'
      exact (mem_roots hp).mpr (hz i hi)
    rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots hp, Multiset.map_map] at hl
    exact hl
  have : (∏ i ∈ s, (X - C (f i))).eval y ∣ P.eval y := eval_dvd h
  simpa [eval_prod] using this


lemma cols_le (hc : c ∈ cols K p) (v : FinEmb K p) {t : Finset (FinEmb K p)}
    (hz : ∀ w ∈ t, c w = 0) :
    ‖(c v : Cp p)‖ ≤ ∏ w ∈ t, sep v w := by
  obtain ⟨e,rfl⟩ := padRes_surjective K p v
  obtain ⟨x,hx⟩ := exists_uniform K e
  obtain ⟨P,hP⟩ := cols_expand hc hx
  let s := Finset.univ.filter fun a : Orbit K e => emb a ∈ t
  have hd : ∏ a ∈ s, (hx.node 1 - hx.node a) ∣ c (padRes K e) := by
    rw [← emb_one, ← hP]
    apply root_dvd hx.node_injective
    intro a ha; rw [hP, hz _ (Finset.mem_filter.mp ha).2]
  refine (cp_le hd).trans_eq ?_
  have q : ∏ w ∈ s.image emb, sep (padRes K e) w = ∏ w ∈ t, sep (padRes K e) w := by
    refine Finset.prod_subset (Finset.image_subset_iff.mpr (fun a ha =>
      (Finset.mem_filter.mp ha).2)) (fun w hw hn => sep_one (fun h => ?_))
    obtain ⟨a,rfl⟩ := cluster_iff.mp h
    exact hn (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩, rfl⟩)
  rw [← q, Finset.prod_image emb_injective.injOn, ← emb_one]
  change ‖algebraMap (cpInt p) (Cp p) _‖ = _
  rw [map_prod, norm_prod]
  exact Finset.prod_congr rfl (fun a _ => (hx.sep _ a).symm)

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Columns ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Fiber ===
section
/-!
# Fibers in towers
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

/-- Restriction of inertia orbits. -/
def restrict (_h : stab L e ≤ stab K e) (a : Orbit L e) : Orbit K e :=
  mk K a.out

lemma restrict_mk (g : inertia e) : restrict h (mk L g) = mk K g :=
  mk_eq.mpr (h (mk_eq.mp (mk_out (mk L g))))

lemma restrict_one : restrict h 1 = 1 := restrict_mk h 1

lemma restrict_smul (g : inertia e) (b : Orbit L e) :
    restrict h (g • b) = g • restrict h b := by
  rw [← mk_out b, smul_mk, restrict_mk, restrict_mk, smul_mk]

/-- Relative index. -/
def rel (L K : Amb) (e : Pad p) : ℕ :=
  (stab L e).relIndex (stab K e)

include h in
lemma rel_mul : rel L K e * idx K e = idx L e :=
  Subgroup.relIndex_mul_index h

variable [NumberField L]

include h in
lemma rel_pos : 0 < rel L K e :=
  Nat.pos_of_ne_zero (left_ne_zero_of_mul ((rel_mul h).trans_ne idx_pos.ne'))


def fiber (h : stab L e ≤ stab K e) (a : Orbit K e) : Finset (Orbit L e) :=
  Finset.univ.filter (fun b => restrict h b = a)

lemma mem_fiber {a : Orbit K e} {b : Orbit L e} :
    b ∈ fiber h a ↔ restrict h b = a := by simp [fiber]

lemma fiber_smul (g : inertia e) (b : Orbit L e) (a : Orbit K e) :
    b ∈ fiber h a ↔ g • b ∈ fiber h (g • a) := by
  rw [mem_fiber, mem_fiber, restrict_smul, smul_left_cancel_iff]

lemma smul_base (g : inertia e) : g • (1 : Orbit K e) = mk K g := by
  rw [← mk_one, smul_mk, mul_one]

variable [NumberField K]

lemma card_fiber (a : Orbit K e) : (fiber h a).card = rel L K e := by
  have hc (b : Orbit K e) : (fiber h b).card = (fiber h 1).card := by
    rw [← mk_out b, ← smul_base]
    exact (Finset.card_bijective _ (MulAction.bijective b.out)
      (fun i => fiber_smul h _ i 1)).symm
  have hsum : ∑ b, (fiber h b).card = idx L e := by
    simpa [fiber, card_orbit] using Finset.sum_card_fiberwise_eq_card_filter
      Finset.univ Finset.univ (restrict h)
  rw [Finset.sum_congr rfl (fun b _ => hc b), Finset.sum_const, Finset.card_univ,
      card_orbit, smul_eq_mul, mul_comm, ← rel_mul h] at hsum
  exact (hc a).trans (mul_right_cancel₀ idx_pos.ne' hsum)


include h in
lemma rad_rel : rad L e ^ rel L K e = rad K e := by
  apply (pow_left_inj₀ (pow_pos rad_pos _).le rad_pos.le (idx_pos (K := K) (e := e)).ne').mp
  rw [← pow_mul, rel_mul h, rad_pow, rad_pow]

open Module in
lemma rel_bound (e : Pad p) (hkl : K ≤ L)
    {n : ℕ} (hn : finrank ℚ L ≤ n * finrank ℚ K) :
    rel L K e ≤ n := by
  have t := Subgroup.relIndex_mul_index (fixer_le.mpr hkl)
  rw [index_fixer, index_fixer] at t
  change ((fixer L).comap (inertia e).subtype).relIndex _ ≤ _
  rw [Subgroup.relIndex_comap]
  exact (Subgroup.relIndex_le_of_le_right (Subgroup.map_comap_le _ (fixer K))
    (left_ne_zero_of_mul (t.trans_ne finrank_pos.ne'))).trans
    (Nat.le_of_mul_le_mul_right (t.trans_le hn) finrank_pos)

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Fiber ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Det ===
section
/-!
# Determinant norm
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real


private lemma cp_dvd {x y : cpInt p} (h : ‖(y : Cp p)‖ ≤ ‖(x : Cp p)‖) : x ∣ y := by
  rcases (norm_nonneg (x : Cp p)).lt_or_eq with hx|hx
  · exact ⟨⟨(y : Cp p) / x, show ‖_‖ ≤ 1 by rw [norm_div]; exact (div_le_one hx).mpr h⟩,
      Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp hx)).symm⟩
  · have : y = 0 := Subtype.ext (norm_le_zero_iff.mp (h.trans_eq hx.symm))
    rw [this]; exact dvd_zero _

private lemma det_dvd {ι R : Type} [DecidableEq ι] [Fintype ι] [CommRing R]
    (M N : Matrix ι ι R)
    (h : Submodule.span R (Set.range N.col) ≤ Submodule.span R (Set.range M.col)) :
    M.det ∣ N.det := by
  rw [← Matrix.range_mulVecLin M] at h
  choose x hx using fun i => LinearMap.mem_range.mp (h (Submodule.subset_span ⟨i,rfl⟩))
  let X : Matrix ι ι R := .of fun i j => x j i
  have : M * X = N := Matrix.ext fun i j => congrFun (hx j) i
  rw [← this, Matrix.det_mul]
  exact dvd_mul_right _ _


private lemma triang {ι R : Type} [Finite ι] [LinearOrder ι] [CommRing R]
    (S : Submodule R (ι → R)) (b : ι → (ι → R)) (hb : ∀ i, b i ∈ S)
    (ht : ∀ i j, j < i → b i j = 0)
    (hp : ∀ x ∈ S, ∀ i, (∀ j, j < i → x j = 0) → b i i ∣ x i) :
    Submodule.span R (Set.range b) = S := by
  let M := Submodule.span R (Set.range b)
  have step {x} (hn : x ∉ M) : ∃ i : ι, x i ≠ 0 ∧ ∀ j, j < i → x j = 0 := by
    have ne : x ≠ 0 := fun hz => hn (hz ▸ M.zero_mem)
    obtain ⟨i,hi,h⟩ := Set.exists_min_image {i | x i ≠ 0} id (Set.toFinite _)
      (Function.ne_iff.mp ne)
    exact ⟨i,hi,fun j hj => by_contra fun h' => hj.not_ge (h _ h')⟩
  apply le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb))
  intro x hx
  by_contra hn
  obtain ⟨i,⟨y,hy,hm,hyz⟩,hi⟩ := Set.exists_max_image
    {i | ∃ y ∈ S, y ∉ M ∧ ∀ j, j < i → y j = 0} id (Set.toFinite _)
    (by obtain ⟨j,_,hj⟩ := step hn; exact ⟨j,x,hx,hn,hj⟩)
  obtain ⟨a,ha⟩ := hp y hy i hyz
  have hmn : y - a • b i ∉ M := fun h => hm (sub_add_cancel y (a • b i) ▸
    M.add_mem h (M.smul_mem a (Submodule.subset_span ⟨i,rfl⟩)))
  obtain ⟨j,hj,hjz⟩ := step hmn
  have hle : j ≤ i := hi j ⟨_,S.sub_mem hy (S.smul_mem a (hb i)),hmn,hjz⟩
  apply hj
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases hle.lt_or_eq with hjl|rfl
  · rw [hyz j hjl, ht i j hjl, mul_zero, sub_self]
  · rw [ha, mul_comm, sub_self]


variable [LinearOrder (FinEmb K p)]

lemma det_norm (M : Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM : Submodule.span (cpInt p) (Set.range M.col) = cols K p) :
    ‖(M.det : Cp p)‖ = ∏ v : FinEmb K p, ∏ w with w < v, sep v w := by
  let t (v : FinEmb K p) := Finset.univ.filter (· < v)
  choose b hb hz he using fun v => cols_attain v (t v)
  let T := Matrix.of fun i j => b j i
  have low i j (h : j < i) : b i j = 0 :=
    hz i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hs : Submodule.span (cpInt p) (Set.range T.col) = cols K p :=
    triang _ b hb low (fun x hx i hi => cp_dvd ((cols_le hx i
      (fun j hj => hi _ (Finset.mem_filter.mp hj).2)).trans_eq (he i).symm))
  rw [← hM] at hs
  rw [le_antisymm (cp_le (det_dvd T M hs.ge)) (cp_le (det_dvd M T hs.le)),
    Matrix.det_of_isLowerTriangular T (fun i j h => low j i h)]
  change ‖algebraMap (cpInt p) (Cp p) _‖ = _
  rw [map_prod, norm_prod]
  exact Finset.prod_congr rfl fun i _ => he i


private lemma lower_sum {ι : Type} [Fintype ι] [LinearOrder ι] (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j with j < i, f i j := by
  simp_rw [two_mul, Finset.sum_filter]
  conv => rhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hf j i]
  rcases lt_trichotomy j i with h|rfl|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · simp [hz]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

lemma det_contacts (M : Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM : Submodule.span (cpInt p) (Set.range M.col) = cols K p) :
    -log (‖(M.det : Cp p)‖ ^ 2) = ∑ v : FinEmb K p, localDiffAt v := by
  have ne (v w : FinEmb K p) (h : w ∈ Finset.univ.filter (· < v)) : sep v w ≠ 0 :=
    (sep_pos (Finset.mem_filter.mp h).2.ne').ne'
  change -log (‖(M.det : Cp p)‖ ^ 2) = ∑ v : FinEmb K p, ∑ᶠ w, padContact v w
  simp only [finsum_eq_sum_of_fintype]
  rw [lower_sum _ (fun i j => by rw [contact_eq, contact_eq, sep_symm]) contact_self,
      det_norm M hM, log_pow, log_prod (fun v _ => Finset.prod_ne_zero_iff.mpr (ne v))]
  simp [contact_eq, log_prod (ne _)]


end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Det ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Relative ===
section
/-!
# Relative uniformizer polynomial and contact formula

With a uniformizer x upstairs (L), let r(X) be its orbit polynomial
relative to the local field downstairs (K).

* All coefficients are integral.
* Its constant term is itself a uniformizer downstairs.
* At x, the value of any other inertia conjugate r' of r is dominated
  by r'(0) - r(0). Taking logs gives the fiber formula for contacts.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

open Polynomial
variable [NumberField L] {x : ℂ}

def relpoly (h : stab L e ≤ stab K e) (x : ℂ) (a : Orbit K e) : ℂ[X] :=
  ∏ b ∈ fiber h a, (X - C (rep b x))


lemma relpoly_monic (x : ℂ) (a : Orbit K e) : (relpoly h x a).Monic :=
  monic_prod_X_sub_C _ _

lemma eval_relpoly (x : ℂ) (a : Orbit K e) (y : ℂ) :
    (relpoly h x a).eval y = ∏ b ∈ fiber h a, (y - rep b x) := by
  simp [relpoly, eval_prod]

lemma relpoly_coeff_move (hx : x ∈ loc L e) (g : inertia e) (i : ℕ) :
    g.val ((relpoly h x 1).coeff i) = (relpoly h x (mk K g)).coeff i := by
  have hm : (relpoly h x 1).map g.val.toRingHom = relpoly h x (mk K g) := by
    unfold relpoly
    rw [Polynomial.map_prod, ← smul_base]
    refine Finset.prod_bijective _ (MulAction.bijective g) (fun b => fiber_smul h _ b 1)
      (fun b _ => ?_)
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, rep_smul _ _ hx]
    rfl
  rw [← hm, coeff_map]
  rfl

lemma relpoly_coeff_mem (hx : x ∈ loc L e) (i : ℕ) :
    (relpoly h x 1).coeff i ∈ loc K e :=
  mem_loc.mpr fun g hg => by rw [relpoly_coeff_move h hx, mk_eq_one.mpr hg]


lemma relpoly_integral (hx : Uniform L e x) (i : ℕ) :
    ‖e ((relpoly h x 1).coeff i)‖ ≤ 1 := by
  let f := e.symm.toRingHom.comp (algebraMap (cpInt p) (Cp p))
  have he (y : ℂ) : y ∈ Set.range f ↔ ‖e y‖ ≤ 1 := by
    refine ⟨?_, fun hy => ⟨⟨e y,hy⟩,e.symm_apply_apply y⟩⟩
    rintro ⟨z,rfl⟩
    change ‖e (e.symm _)‖ ≤ 1
    rw [e.apply_symm_apply]
    exact z.property
  have hr : relpoly h x 1 ∈ liftsRing f := by
    refine prod_mem fun b _ => (liftsRing f).sub_mem (X_mem_lifts f) (C'_mem_lifts ((he _).mpr ?_))
    rw [rep_norm b hx.mem, hx.norm]
    exact rad_lt.le
  exact (he _).mp ((lifts_iff_coeff_lifts _).mp hr i)

variable [NumberField K]

lemma relpoly_natDegree (x : ℂ) (a : Orbit K e) : (relpoly h x a).natDegree = rel L K e :=
  (natDegree_finsetProd_X_sub_C_eq_card ..).trans (card_fiber h a)

lemma relpoly_uniform (hx : Uniform L e x) :
    Uniform K e ((relpoly h x 1).coeff 0) := by
  refine ⟨relpoly_coeff_mem h hx.mem _, ?_⟩
  rw [coeff_zero_eq_eval_zero, eval_relpoly, map_prod, norm_prod, ← rad_rel h, ← card_fiber h 1,
    ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun b _ => by rw [zero_sub, map_neg, norm_neg, rep_norm b hx.mem,
    hx.norm])


lemma eval_relpoly_norm (hx : Uniform L e x) {a : Orbit K e} (ha : a ≠ 1) :
    ‖e ((relpoly h x a).eval x)‖ = sep (padRes K e) (emb a) := by
  have u := relpoly_uniform h hx
  have sep := u.sep a 1
  rw [Ram.sep_symm, emb_one, rep_one u.mem] at sep
  rw [sep]
  have hz : (relpoly h x 1).eval x = 0 := by
    rw [eval_relpoly]
    exact Finset.prod_eq_zero ((mem_fiber h).mpr (restrict_one h))
      (by rw [rep_one hx.mem, sub_self])
  let R := relpoly h x a - relpoly h x 1
  let f i := e (R.coeff i * x ^ i)
  have hf i :
      ‖f i‖ =
        ‖e (rep a ((relpoly h x 1).coeff i)) - e ((relpoly h x 1).coeff i)‖ * rad L e ^ i := by
    have hh := relpoly_coeff_move h hx.mem a.out i
    rw [mk_out] at hh
    dsimp only [f,R]
    rw [coeff_sub, map_mul, map_pow, ← hh, map_sub, norm_mul, norm_pow, hx.norm]
    rfl
  have h0 := hf 0
  rw [pow_zero, mul_one] at h0
  have hp : 0 < ‖f 0‖ := by
    rw [h0, norm_sub_rev]
    exact u.sep_pos ha
  have hm : (relpoly h x a).eval x = R.eval x := by rw [eval_sub, hz, sub_zero]
  rw [hm, eval_eq_sum_range, map_sum, ← h0]
  refine cp_sum_dominant (f := f) (Finset.mem_range.mpr (Nat.succ_pos _)) hp (fun i _ hi => ?_)
  rw [hf]
  apply lt_of_le_of_lt _ (mul_lt_of_lt_one_right hp (pow_lt_one₀ (rad_pos (K := L) (e := e)).le rad_lt hi))
  apply mul_le_mul_of_nonneg_right _ (pow_pos rad_pos i).le
  rw [h0]
  have hs := u.distance_le (relpoly_coeff_mem h hx.mem i) (relpoly_integral h hx i) a 1
  rwa [rep_one u.mem, rep_one (relpoly_coeff_mem h hx.mem i)] at hs

open Real

lemma sum_cost_fiber {a : Orbit K e} (ha : a ≠ 1) :
    ∑ b ∈ fiber h a, cost b = cost a := by
  obtain ⟨x,hx⟩ := exists_uniform L e
  rw [show cost a = -log (sep (padRes K e) (emb a)) from contact_eq _ _, ← eval_relpoly_norm h hx ha,
    eval_relpoly, map_prod, norm_prod, log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _ => by rw [map_sub, hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (fun he => ha (by rw [← (mem_fiber h).mp hb, he, restrict_one]))).ne'


lemma localDiff_filter :
    localDiff K e = ∑ b with restrict h b ≠ 1, cost b := by
  have H := Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.erase 1)
    (restrict h) cost
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at H
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), cost_one, zero_add, ← H]
  exact Finset.sum_congr rfl fun _ ha => (sum_cost_fiber h (Finset.ne_of_mem_erase ha)).symm

lemma localDiff_tower :
    localDiff L e = localDiff K e + ∑ b ∈ fiber h 1, cost b := by
  rw [localDiff_filter h, diff_eq, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not ..).symm

include h in
lemma localDiff_mono : localDiff K e ≤ localDiff L e := by
  rw [localDiff_tower h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => cost_nonneg _))

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Relative ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Discr ===
section
/-!
# Discriminant and local different
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real
open Module


private lemma discr_matrix (F : Type) [Field F] [NumberField F] (p : Nat.Primes)
    [DecidableEq (FinEmb F p)] :
    ∃ b : Basis (FinEmb F p) ℤ (𝓞 F),
      (discr F : Cp p) = (Matrix.of fun i j : FinEmb F p => i (b j)).det ^ 2 := by
  let f : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ FinEmb F p :=
    @Fintype.equivOfCardEq _ _ _ (Embeddings.instFintypeRingHom F (Cp p)) (((Embeddings.card F (Cp p)).trans
      (finrank_eq_card_basis (integralBasis F))).symm)
  refine ⟨(RingOfIntegers.basis F).reindex f, ?_⟩
  rw [← map_intCast (algebraMap ℚ (Cp p)), coe_discr, ← Algebra.discr_reindex _ _ f,
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ (RingHom.equivRatAlgHom _ _),
    ← Matrix.det_transpose]
  congr 2
  ext i j
  change i (integralBasis F (f.symm j)) = i _
  rw [integralBasis_apply, Basis.reindex_apply]


lemma discr_sum (K : Amb) [NumberField K] (p : Nat.Primes) :
    -log ‖(discr K : Cp p)‖ = ∑ v : FinEmb K p, localDiffAt v := by
  let := LinearOrder.lift' _ (Fintype.equivFin (FinEmb K p)).injective
  obtain ⟨b,hb⟩ := discr_matrix K p
  let M := Matrix.of fun i j : FinEmb K p => table p (b j) i
  have hi : (discr K : Cp p) = (algebraMap (cpInt p) (Cp p)) M.det ^ 2 := by
    rw [hb, RingHom.map_det]
    rfl
  rw [hi, norm_pow]
  refine det_contacts M (le_antisymm (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr fun j => table_mem _)) (Submodule.span_le.mpr ?_))
  rintro _ ⟨x,rfl⟩
  rw [← b.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul]
  apply Submodule.smul_of_tower_mem
  exact Submodule.subset_span ⟨i,rfl⟩


open scoped BigOperators

lemma diffLog_avg (K : Amb) [NumberField K] (p : Nat.Primes) :
    diffLog K p = 𝔼 v : FinEmb K p, localDiffAt v := by
  rw [Fintype.expect_eq_sum_div_card, show Fintype.card (FinEmb K p) = Module.finrank ℚ K from by convert Embeddings.card K (Cp p), diffLog, discr_sum]

lemma unram_iff :
    Unram K p ↔ ∀ e : Pad p, localDiff K e = 0 := by
  have hp : 0 < ‖(discr K : Cp p)‖ := norm_pos_iff.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero _))
  have nn (v : FinEmb K p) : 0 ≤ localDiffAt v := by
    obtain ⟨e,rfl⟩ := padRes_surjective K p v; exact diff_nonneg K e
  rw [Unram, ← cp_norm_int_unit, ← exp_log hp, exp_eq_one_iff, ← neg_eq_zero, discr_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun v _ => nn v)]
  refine ⟨fun h e => h _ (Finset.mem_univ _), fun h v _ => ?_⟩
  obtain ⟨e,rfl⟩ := padRes_surjective K p v
  exact h e

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Discr ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Extension ===
section
/-!
# Local different bound in an extension
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

open Polynomial Real
variable [NumberField L] {x : ℂ}

lemma relative_log (hx : Uniform L e x) :
    ∑ b ∈ fiber h 1, cost b = -log ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  have hm : 1 ∈ fiber h 1 := (mem_fiber h).mpr (restrict_one h)
  rw [← Finset.add_sum_erase _ _ hm, cost_one, zero_add]
  unfold relpoly
  rw [← Finset.mul_prod_erase _ _ hm, rep_one hx.mem, derivative_mul]
  simp only [derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_C, eval_X,
    sub_self, zero_mul, add_zero, eval_prod]
  rw [map_prod, norm_prod, log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _ => by rw [map_sub, hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (Finset.ne_of_mem_erase hb)).ne'

variable [NumberField K]

lemma derivative_le (hx : Uniform L e x) :
    ‖(rel L K e : Cp p)‖ * (p.val : ℝ)⁻¹ ≤ ‖e ((derivative (relpoly h x 1)).eval x)‖ := by
  let i := rel L K e - 1
  have hi : i < rel L K e := Nat.sub_lt (rel_pos h) (by simp)
  have dn := relpoly_natDegree h x 1
  let P := derivative (relpoly h x 1)
  have top : P.coeff i = rel L K e := by
    have hh : i + 1 = (relpoly h x 1).natDegree := dn.symm ▸ Nat.sub_add_cancel (rel_pos h)
    rw [coeff_derivative, ← Nat.cast_succ, hh, (relpoly_monic ..).coeff_natDegree, one_mul]
    exact congrArg Nat.cast (hh.trans dn)
  have hp : (p.val : ℝ)⁻¹ ≤ ‖e x‖ ^ i := by
    rw [← rad_pow (K := L) (e := e), hx.norm]
    apply pow_le_pow_of_le_one rad_pos.le rad_lt.le
    rw [← rel_mul h]
    exact hi.le.trans (Nat.le_mul_of_pos_right _ idx_pos)
  refine le_trans ?_ (term_le (loc K e) (P := P) (rad_pos.trans_eq hx.norm.symm)
    (hx.norm.trans_lt rad_lt)
    (fun y hy hlt => (le_rad hy hlt).trans_eq (by rw [hx.norm, rad_rel h]))
    ?_ ?_ hi)
  · rw [top, map_natCast]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  · intro j
    rw [coeff_derivative, ← Nat.cast_succ]
    exact mul_mem (relpoly_coeff_mem h hx.mem _) (IntermediateField.natCast_mem _ _)
  · exact (natDegree_derivative_lt (dn.trans_ne (rel_pos h).ne')).trans_eq dn


include h in
lemma extension_rel :
    localDiff L e ≤ localDiff K e + log p.val - log ‖(rel L K e : Cp p)‖ := by
  obtain ⟨x,hx⟩ := exists_uniform L e
  have pos : 0 < ‖(rel L K e : Cp p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (rel_pos h).ne')
  have H := log_le_log (mul_pos pos (invp_pos _)) (derivative_le h hx)
  rw [log_mul pos.ne' (invp_pos _).ne', log_inv] at H
  rw [localDiff_tower h, relative_log h hx]
  linarith

open Module in
lemma extension (e : Pad p) (h : K ≤ L)
    {n : ℕ} (hn : finrank ℚ L ≤ n * finrank ℚ K) :
    localDiff L e ≤ localDiff K e + log p.val + log n := by
  refine (extension_rel (e := e) (stab_anti h)).trans ?_
  rw [sub_eq_add_neg]
  gcongr
  have pos := rel_pos (e := e) (stab_anti h)
  have t := PadTrace.nat_log_sum pos.ne' {p}
  rw [Finset.sum_singleton] at t
  exact t.trans (log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast rel_bound e h hn))

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Extension ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Join ===
section
/-!
# Local different bound for composita

Besides usual subadditivity, we use an arbitrarily-wide bound in terms of
the largest summand. Rather than introduce upper numbering, pick a
last-break automorphism; if it moves K, charge the cost inside the K-stabilizer
to cost outside it via translation.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {L : Amb} [NumberField L] {e : Pad p}

open Real
open scoped Classical

lemma cost_smul (g : inertia e) (b : Orbit L e)
    (h : mk L g ≠ 1) (h' : g • b ≠ 1) (max : cost b ≤ cost (mk L g)) :
    cost b ≤ cost (g • b) := by
  rcases eq_or_ne b 1 with hb|hb
  · rw [hb, cost_one]; exact cost_nonneg _
  obtain ⟨x,hx⟩ := exists_uniform L e
  rw [hx.cost, hx.cost, neg_le_neg_iff, log_le_log_iff (hx.sep_pos h) (hx.sep_pos hb),
    rep_mk _ hx.mem] at max
  rw [hx.cost, hx.cost, neg_le_neg_iff, log_le_log_iff (hx.sep_pos h') (hx.sep_pos hb),
    rep_smul _ _ hx.mem]
  rw [← sub_add_sub_cancel (e x) (e (g.val x)) (e _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le max ?_)
  rw [← map_sub, ← map_sub g.val, (fixes_padQ_of_inertia g.property).pad_norm
    (sub_mem (loc_le hx.mem) (rep_mem b hx.mem)), map_sub]

lemma last_break (h : localDiff L e ≠ 0) :
    ∃ g ∈ inertia e, ¬ Fixes g L ∧
      ∀ (K : Amb) [NumberField K], K ≤ L → ¬ Fixes g K → localDiff L e ≤ 2 * localDiff K e := by
  obtain ⟨a,_,max⟩ := Finset.exists_max_image Finset.univ cost
    (Finset.univ_nonempty (α := Orbit L e))
  let g := a.out
  have ha : mk L g ≠ 1 := by
    rw [mk_out]
    intro hz
    rw [diff_eq] at h
    exact h (Finset.sum_eq_zero fun b hb => (cost_nonneg _).antisymm' (by
      simpa only [hz, cost_one] using max b hb))
  refine ⟨g.val,g.property,fun hf => ha (mk_eq_one.mpr hf), fun K _ hk hn => ?_⟩
  have t := stab_anti (e := e) hk
  have hne : mk K g ≠ 1 := mt mk_eq_one.mp hn
  rw [localDiff_tower t, two_mul]
  gcongr
  rw [localDiff_filter t]
  have hs {b} (hb : b ∈ fiber t 1) : restrict t (g • b) ≠ 1 := by
    rw [restrict_smul, (mem_fiber t).mp hb, smul_base]
    exact hne
  refine (Finset.sum_le_sum fun b hb => cost_smul g b ha
    (fun hz => hs hb (by rw [hz, restrict_one]))
    (by rw [mk_out]; exact max b (Finset.mem_univ _))).trans ?_
  rw [← Finset.sum_image (MulAction.injective g).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs hb⟩) (fun _ _ _ => cost_nonneg _)


lemma localDiff_sup (K L : Amb) [NumberField K] [NumberField L] (e : Pad p) :
    localDiff (K ⊔ L) e ≤ localDiff K e + localDiff L e := by
  have l := stab_anti (e := e) (le_sup_left (a := K) (b := L))
  have r := stab_anti (e := e) (le_sup_right (a := K) (b := L))
  rw [localDiff_tower l, localDiff_filter r]
  gcongr 1
  rw [← Finset.add_sum_erase _ _ ((mem_fiber l).mpr (restrict_one l)), cost_one, zero_add]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩) (fun _ _ _ => cost_nonneg _)
  obtain ⟨g,rfl⟩ := mk_surjective b
  rw [restrict_mk]
  rw [Finset.mem_erase, mem_fiber, restrict_mk] at hb
  exact fun he => hb.1 (mk_eq_one.mpr (fixes_sup.mpr ⟨mk_eq_one.mp hb.2, mk_eq_one.mp he⟩))

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Join ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Global ===
section
/-!
# Global bounds
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} [NumberField K] [NumberField L]

open scoped BigOperators


lemma localDiffAt_equiv (f : K ≃+* L) (v : FinEmb L p) :
    localDiffAt (v.comp f.toRingHom) = localDiffAt v := by
  let σ : FinEmb L p ≃ FinEmb K p :=
    { toFun := fun w => w.comp f.toRingHom
      invFun := fun w => w.comp f.symm.toRingHom
      left_inv := fun w => RingHom.ext fun _ => congrArg w (f.apply_symm_apply _)
      right_inv := fun w => RingHom.ext fun _ => congrArg w (f.symm_apply_apply _) }
  change (∑ᶠ w, padContact (v.comp f.toRingHom) w) = ∑ᶠ w, padContact v w
  change (∑ᶠ w, padContact (v.comp f.toRingHom) w) = ∑ᶠ w, padContact v w
  simp only [finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_equiv σ _ _ (fun w => ?_)
  rw [show padContact v w = -Real.log (sep v w) from contact_eq _ _,
    show padContact (v.comp f.toRingHom) (σ w) = -Real.log (sep (v.comp f.toRingHom) (σ w)) from contact_eq _ _]
  congr 2
  unfold sep
  exact ((RingOfIntegers.mapRingEquiv f).toEquiv.iSup_comp (g := fun x : 𝓞 L => ‖v x - w x‖)).symm

lemma localDiff_map (K : Amb) [NumberField K] (g : AutC) (e : Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e = localDiff K (g.trans e) :=
  (localDiffAt_equiv (K.equivMap _).toRingEquiv (padRes _ e)).symm


lemma rdLog_equiv {F G : Type} [Field F] [Field G] [NumberField F] [NumberField G]
    (f : F ≃+* G) : rdLog F = rdLog G := by
  let g : F ≃ₐ[ℚ] G := { f with commutes' := by simp }
  rw [rdLog, rdLog, NumberField.discr_eq_discr_of_algEquiv F g, g.toLinearEquiv.finrank_eq]

lemma rdLog_map (K : Amb) [NumberField K] (g : AutC) :
    rdLog (K.map g.toRingHom.toRatAlgHom) = rdLog K :=
  (rdLog_equiv (K.equivMap _).toRingEquiv).symm

lemma localDiff_congr (h : K = L) (e : Pad p) : localDiff K e = localDiff L e := by subst L; rfl

omit [NumberField K] in
lemma map_of_normal [hN : Normal ℚ K] (g : AutC) :
    K.map g.toRingHom.toRatAlgHom = K :=
  (K.fieldRange_val ▸ AlgHom.map_fieldRange K.val _).trans (@AlgHom.fieldRange_of_normal _ _ _ _ _ _ hN _)

lemma localDiff_galois (K : Amb) [NumberField K] [IsGalois ℚ K] (e : Pad p) :
    localDiff K e = diffLog K p := by
  rw [diffLog_avg, ← Fintype.expect_const (ι := FinEmb K p) (localDiff K e)]
  refine Finset.expect_congr rfl (fun w _ => ?_)
  obtain ⟨e',rfl⟩ := padRes_surjective K p w
  let g := e'.trans e.symm
  rw [← localDiff_congr (map_of_normal g) e, localDiff_map, show g.trans e = e' from
    RingEquiv.ext (fun _ => e.apply_symm_apply _)]
  rfl


lemma diffLog_avg_up (p : Nat.Primes) (i : K →+* L) :
    diffLog K p = 𝔼 w : FinEmb L p, localDiffAt (w.comp i) :=
  (diffLog_avg K p).trans (by convert (expect_embeddings_restrict i (fun v : FinEmb K p => localDiffAt v)).symm)

lemma diffLog_sup (K L : Amb) [NumberField K] [NumberField L] (p : Nat.Primes) :
    diffLog ↥(K ⊔ L) p ≤ diffLog K p + diffLog L p := by
  rw [diffLog_avg, diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_right).toRingHom,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
  exact localDiff_sup K L e

lemma diffLog_le {c : ℝ} (h : ∀ e : Pad p, localDiff K e ≤ localDiff L e + c) :
    diffLog K p ≤ diffLog L p + c := by
  rw [diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_left).toRingHom,
    diffLog_avg_up (L := K ⊔ L) p (inclusion le_sup_right).toRingHom,
    ← Fintype.expect_const (ι := FinEmb ↥(K ⊔ L) p) c, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro w _
  obtain ⟨e,rfl⟩ := padRes_surjective _ _ w
  exact h e


lemma rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K ⊔ L) ≤ rdLog K + rdLog L := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram ↥(K ⊔ L)).and
    ((cofinite_unram K).and (cofinite_unram L)))
  rw [rdLog_sum s (fun p hp => (hs p hp).1), rdLog_sum s (fun p hp => (hs p hp).2.1),
    rdLog_sum s (fun p hp => (hs p hp).2.2), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => diffLog_sup ..)

lemma rdLog_le (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e + c p)
    (hout : ∀ p ∉ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K + ∑ p ∈ S, c p := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_unram L).and (cofinite_unram K))
  classical
  have h (p) (hp : p ∉ s ∪ S) := hs p (fun h => hp (Finset.mem_union_left _ h))
  rw [rdLog_sum _ (fun p hp => (h p hp).1), rdLog_sum _ (fun p hp => (h p hp).2)]
  have hh : ∑ p ∈ s ∪ S, (if p ∈ S then c p else 0) = ∑ p ∈ S, c p := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
  rw [← hh, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => diffLog_le (fun e => ?_))
  split
  · exact hin p ‹_› e
  · rw [add_zero]; exact hout p ‹_› e

end OAI.NumberTheory.ShaFiniteness.Ram

namespace OAI.NumberTheory.ShaFiniteness

theorem pads : Pads where
  uniformizer K _ _ e := by
    obtain ⟨x,hx⟩ := Ram.exists_uniform K e
    exact ⟨x, Ram.rad_pos.trans_eq hx.norm.symm, hx.norm.trans_lt Ram.rad_lt,
      fun y hy => (Ram.le_rad (Ram.le_loc y.property) hy).trans_eq hx.norm.symm⟩
  residue := Ram.residue
  localDiff_nonneg _ _ _ _ := Ram.diff_nonneg ..
  localDiff_le h := Ram.localDiff_mono (fun g => h _ g.property)
  localDiff_eq := Ram.diff_zero_iff
  localDiff_sup _ _ _ _ _ _ := Ram.localDiff_sup ..
  localDiff_extension := Ram.extension
  localDiff_map _ _ _ _ _ := Ram.localDiff_map ..
  localDiff_galois _ _ _ _ _ := Ram.localDiff_galois ..
  unram_iff := Ram.unram_iff
  rdLog_sup := Ram.rdLog_sup
  rdLog_le := Ram.rdLog_le
  rdLog_map := Ram.rdLog_map

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Global ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Cost ===
section
/-!
# Cost of a controlled extension

If the relative degree is polynomial in `m` and new ramification occurs only
over fixed primes or primes dividing `m`, the logarithmic root discriminant
grows by O((1 + log m)²), without assuming normality.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Module Real

local instance (priority := low) _instPads_Cost : Pads := pads

private theorem primes_small {m : ℕ} (hm : 0 < m) :
    ∃ s : Finset Nat.Primes, (∀ p : Nat.Primes, p ∈ s ↔ p.val ∣ m) ∧ (s.card : ℝ) ≤ 2 * log m := by
  refine ⟨m.primeFactors.subtype Nat.Prime, fun p => ?_, ?_⟩
  · exact Finset.mem_subtype.trans (Nat.mem_primeFactors.trans
      ⟨fun h => h.2.1, fun h => ⟨p.property, h, hm.ne'⟩⟩)
  have h : 2 ^ m.primeFactors.card ≤ m := by
    refine le_trans ?_ (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h' := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h'
  have hcard : (m.primeFactors.subtype Nat.Prime).card ≤ m.primeFactors.card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun _ => Finset.mem_subtype.mp) Subtype.val_injective.injOn
  refine (Nat.cast_le.mpr hcard).trans ?_
  nlinarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem rdLog_of_controlled (s : Finset Nat.Primes) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ∀ F L : Amb, [NumberField F] → [NumberField L] →
      F ≤ L → finrank ℚ L ≤ m^d * finrank ℚ F →
      (∀ p ∉ s, ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e ≤ localDiff F e) →
      rdLog L ≤ rdLog F + C * (1 + log m)^2 := by
  let b := ∏ p ∈ s, p.val
  have hb : 0 < b := Finset.prod_pos fun p _ => p.property.pos
  let a : ℝ := 1 + log b + d
  have hb' := log_nonneg (Nat.one_le_cast.mpr hb)
  have ha : 1 ≤ a := by unfold a; linarith
  refine ⟨2 * a^2, by nlinarith, ?_⟩
  intro m hm F L _ _ hFL hdeg h
  have hm' := log_nonneg (Nat.one_le_cast.mpr hm)
  obtain ⟨t, ht, hc⟩ := primes_small (Nat.mul_pos hb hm)
  have bound : log (↑(b*m)) + d * log m ≤ a * (1 + log m) := by
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    unfold a
    nlinarith
  refine (Pads.rdLog_le (K := F) t (fun _ => a * (1 + log m)) ?_ ?_).trans ?_
  · intro p hp e
    have hp' := log_le_log (Nat.cast_pos.mpr p.property.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hb hm) ((ht p).mp hp)))
    refine (Pads.localDiff_extension e hFL hdeg).trans ?_
    rw [Nat.cast_pow, log_pow]
    linarith only [bound, hp']
  · intro p hp
    have hp' := (ht p).not.mp hp
    exact h p
      (fun hps => hp' (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hps) m))
      (fun hpm => hp' (dvd_mul_of_dvd_right hpm b))
  · rw [Finset.sum_const, nsmul_eq_mul]
    gcongr 1
    calc
      _ ≤ (2*a*(1+log m)) * (a * (1+log m)) := by gcongr; nlinarith
      _ = _ := by ring

theorem cost_of_controlled (s : Finset Nat.Primes) (d : ℕ) (F : Amb) [NumberField F] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ∀ L : Amb, [NumberField L] →
      F ≤ L → finrank ℚ L ≤ m^d * finrank ℚ F →
      (∀ p ∉ s, ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e ≤ localDiff F e) →
      log (finrank ℚ L) ≤ C * (1 + log m) ∧ adelicCost L ≤ C * (1 + log m)^2 := by
  obtain ⟨C, hC, h⟩ := rdLog_of_controlled s d
  let a := 1 + log (finrank ℚ F) + d
  have hF := log_nonneg (Nat.one_le_cast.mpr (finrank_pos (R := ℚ) (M := F)))
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' : a ≤ 100 * a^2 + |rdLog F| + C := by nlinarith [abs_nonneg (rdLog F)]
  refine ⟨_, ha.trans ha', ?_⟩
  intro m hm L _ hFL hd hu
  have hm' := log_nonneg (Nat.one_le_cast.mpr hm)
  have hd' : 1 + log (finrank ℚ L) ≤ a * (1 + log m) := by
    have hle := log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hd)
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity)
      (Nat.cast_pos.mpr finrank_pos).ne', log_pow] at hle
    unfold a
    nlinarith only [hle, hm', hF, Nat.cast_nonneg (α := ℝ) d]
  constructor
  · exact (le_add_of_nonneg_left zero_le_one).trans (hd'.trans (by gcongr))
  · have hL := log_nonneg (Nat.one_le_cast.mpr (finrank_pos (R := ℚ) (M := L)))
    have hrd := (le_abs_self (rdLog F)).trans (le_mul_of_one_le_right (abs_nonneg _)
      (show 1 ≤ (1 + log m)^2 by nlinarith only [hm']))
    unfold adelicCost
    calc
      _ ≤ 100 * (a * (1 + log m))^2 + (|rdLog F| * (1 + log m)^2 + C * (1 + log m)^2) := by
        gcongr
        exact (h m hm F L hFL hd hu).trans (by gcongr)
      _ = _ := by ring

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Cost ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Ram ===
section
/-!
# Fields of division points

The property isolated as `InertiaGood` is a standard consequence of good reduction.
We prefer not to hypothesize unramifiedness of the base, so always formulate it for
those automorphisms in inertia also fixing the base; upon adjoining division points
we can then preserve local different even for ramified fields.

Adapted from `ShaFiniteness.Twist.Inertia`, `ShaFiniteness.Twist.Zero`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

local instance (priority := low) _instPads_Ram : Pads := pads

variable {F K : Amb} {X : Type*} [AddCommGroup X]
variable {A : GAction F X} {x : X} {m : ℕ} {p : Nat.Primes} {e : Pad p}

/-- Inertia fixes prime-to-`p` division points when it fixes their multiple. -/
def GAction.InertiaGood (A : GAction F X) (p : Nat.Primes) : Prop :=
  ∀ ⦃m : ℕ⦄, ¬ p.val ∣ m →
    ∀ {e : Pad p} {x : X}, A.Defined (padAlg e) x →
    ∀ (g : fixer F), g.val ∈ inertia e → m • (A.act g x - x) = 0 → A.act g x = x

namespace Twist

variable (T : Twist A)

lemma ctr_padAlg (e : Pad p) : A.Defined (padAlg e) (T.ctr e) :=
  (T.defined_iff (T.smooth_zero.alg.mono (alg_le_padAlg _))).mp
    ((T.defined_ctr e).mono (padQ_le _))

/-- For the twisted action, by recentering at the chosen local point. -/
lemma inertia_fixed (good : A.InertiaGood p) (prime : ¬ p.val ∣ m)
    (hx : T.Defined (padAlg e) x)
    (g : fixer F) (hg : g.val ∈ inertia e) (hm : m • (T.act g x - x) = 0) : T.act g x = x := by
  have ctr := T.defined_ctr e
  have hd := hx.sub_twist (ctr.mono (padQ_le _))
  have h : A.act g (x - T.ctr e) = T.act g x - T.ctr e := by
    rw [← T.sub_act, ctr g (fixes_padQ_of_inertia hg)]
  have hfix := good prime hd g hg (by rw [h, sub_sub_sub_cancel_right]; exact hm)
  exact sub_left_inj.mp (h.symm.trans hfix)

variable [NumberField F] [NumberField K]

/-- Adjoin a division point under the twisted action. The orbit is assumed
contained in a translate of the torsion; equivalently, the image under multiplication
is defined for the multiplied twist. -/
theorem exists_division_field (r : A.Regular) (h : F ≤ K) (pos : 0 < m) (x : X)
    (hx : ∀ g : fixer F, Fixes g.val K → m • (T.act g x - x) = 0) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ {t : X | m • t = 0}.ncard * finrank ℚ K ∧
      T.Defined L x ∧
      ∀ p, A.InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  have sub : T.orbit K x ⊆ (· + x) '' {t : X | m • t = 0} := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, hx g hg, sub_add_cancel _ _⟩
  have fin := r.finite m pos
  have hs := (T.modest r.modest).smooth ((fin.image _).subset sub)
  have := hs.numberField_field K
  refine ⟨_, this, T.le_field .., ?_, hs.defined_field K, fun p good prime e => ?_⟩
  · rw [hs.finrank_field h]
    exact Nat.mul_le_mul_right _
      ((Set.ncard_le_ncard sub (fin.image _)).trans (Set.ncard_image_le fin))
  · refine le_antisymm (Pads.localDiff_le ?_) (Pads.localDiff_mono (T.le_field ..) e)
    intro g hg hgK
    let i : fixer F := ⟨g, hgK.mono h⟩
    exact (hs.fixes_field_iff i).mpr ⟨hgK, T.inertia_fixed good prime
      (hs.alg.mono (alg_le_padAlg e)) i hg (hx i hgK)⟩

end Twist

namespace GAction

variable [NumberField F] [NumberField K]

lemma exists_division_field (r : A.Regular) (h : F ≤ K) (pos : 0 < m)
    (hx : A.Defined K (m • x)) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ {t : X | m • t = 0}.ncard * finrank ℚ K ∧
      A.Defined L x ∧
      ∀ p, A.InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e :=
  (Twist.trivial A).exists_division_field r h pos x (fun g hg => by
    change m • (A.act g x - x) = _
    rw [smul_sub, ← A.act_nsmul, hx g hg, sub_self])

lemma exists_division_field_many (r : A.Regular) (h : F ≤ K) (pos : 0 < m)
    {ι : Type*} (x : ι → X) (hx : ∀ i, A.Defined K (m • x i)) (s : Finset ι) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ {t : X | m • t = 0}.ncard ^ s.card * finrank ℚ K ∧
      (∀ i ∈ s, A.Defined L (x i)) ∧
      ∀ p, A.InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K, inferInstance, le_rfl, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, _, hL, dL, xL, pL⟩ := ih
    obtain ⟨M, _, hM, dM, xi, pM⟩ := exists_division_field r (h.trans hL) pos ((hx i).mono hL)
    refine ⟨M, inferInstance, hL.trans hM, ?_, ?_,
      fun p good prime e => (pM p good prime e).trans (pL p good prime e)⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact dM.trans (Nat.mul_le_mul_left _ dL)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact xi
      · exact (xL j hj).mono hM

end GAction
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Ram ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Grid ===
section
/-!
# Division and grid fields on an abelian variety

Torus uniformization gives the required facts on divisibility and torsion.
In particular, for the grid field we need only adjoin `2 g` generators,
giving degree polynomial in the grid parameter.
-/

noncomputable section
namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness Module

variable [TorusKit] (X : AV) {F K : Amb} [NumberField F] [NumberField K] {m : ℕ}

lemma torsion_ncard (m : ℕ) (pos : 0 < m) :
    {t : X | m • t = 0}.ncard = m ^ (2 * X.g) := by
  rw [← Nat.card_coe_set_eq]
  exact X.torsion_card m pos

lemma auto_regular (d : X.Defined F) : (X.auto d).Regular where
  modest := X.auto_modest d
  div := X.nsmul_surjective
  finite m pos := by
    have : NeZero m := ⟨pos.ne'⟩
    exact X.torsion_finite m

lemma rat_nsmul_alg_iff [X.Algebraic] (pos : 0 < m) {x : X} :
    X.Rat alg (m • x) ↔ X.Rat alg x := by
  obtain ⟨L, _, d⟩ := Algebraic.exists_defined (X := X)
  rw [← X.auto_smooth_iff d, ← X.auto_smooth_iff d]
  exact (X.auto_regular d).smooth_nsmul_iff pos

lemma rat_alg_torsion [X.Algebraic] (pos : 0 < m) {x : X} (hx : m • x = 0) :
    X.Rat alg x :=
  X.alg_torsion pos hx

theorem exists_division_field (d : X.Defined F) (h : F ≤ K) (pos : 0 < m)
    {x : X} (hx : X.Rat K (m • x)) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ m ^ (2 * X.g) * finrank ℚ K ∧
      X.Rat L x ∧
      ∀ p, (X.auto d).InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  obtain ⟨L, _, hL, hdeg, hd, he⟩ := GAction.exists_division_field (X.auto_regular d)
    h pos ((X.auto_defined_of_le d h).mpr hx)
  rw [X.torsion_ncard m pos] at hdeg
  exact ⟨L, inferInstance, hL, hdeg, (X.auto_defined_of_le d (h.trans hL)).mp hd, he⟩

private lemma torsion_gens (m : ℕ) (pos : 0 < m) :
    ∃ x : Fin (2 * X.g) → X, (∀ i, m • x i = 0) ∧
      ∀ H : AddSubgroup X, (∀ i, x i ∈ H) → X.torsion m ≤ H := by
  have : NeZero m := ⟨pos.ne'⟩
  let e := X.torsionEquiv m pos
  let f := (X.torsion m).subtype.comp e.symm.toAddMonoidHom
  refine ⟨fun i => f (Pi.single i 1), fun i => (e.symm (Pi.single i 1)).property, ?_⟩
  intro H h t ht
  obtain ⟨z, hz⟩ := e.symm.surjective ⟨t, ht⟩
  have hz' : z = ∑ i, (z i).val • Pi.single i 1 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simp
  rw [← show f z = t from congrArg Subtype.val hz, hz', map_sum]
  exact H.sum_mem fun i _ => by rw [map_nsmul]; exact H.nsmul_mem (h i) _

theorem exists_grid_field (d : X.Defined F) (h : F ≤ K) (pos : 0 < m) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ m ^ ((2 * X.g)^2) * finrank ℚ K ∧
      (∀ t : X, m • t = 0 → X.Rat L t) ∧
      ∀ p, (X.auto d).InertiaGood p → ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e = localDiff K e := by
  obtain ⟨x, hx, hgen⟩ := X.torsion_gens m pos
  obtain ⟨L, _, hL, hdeg, hd, he⟩ := GAction.exists_division_field_many (X.auto_regular d)
    h pos x (fun i => by rw [hx]; exact (X.auto d).defined_zero K) Finset.univ
  rw [X.torsion_ncard m pos, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← sq] at hdeg
  exact ⟨L, inferInstance, hL, hdeg, fun t ht =>
    (X.auto_defined_of_le d (h.trans hL)).mp
      (hgen ((X.auto d).fixed L) (fun i => hd i (Finset.mem_univ _)) ht), he⟩

end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Grid ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Splitting ===
section
/-!
# Splitting fields

Under the good inertia criterion at almost all primes, the twisted zero
is defined over a field of controlled cost. Hermite then lets us choose
a single field for all twists at a fixed torsion level.

Adapted from `ShaFiniteness.Descent.Bounded`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Module Real Filter

open NumberField in
private lemma finite_cost (d c : ℝ) :
    {K : Amb | ∃ _ : NumberField K, log (finrank ℚ K) ≤ d ∧ adelicCost K ≤ c}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (|c| * exp d))
  apply ((finite_of_discr_bdd ℂ N).image Subtype.val).subset
  rintro K ⟨_, hd, hc⟩
  have hp : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hr : rdLog K ≤ |c| :=
    (le_add_of_nonneg_left (by positivity)).trans (hc.trans (le_abs_self _))
  have hlog : log |(discr K : ℝ)| ≤ |c| * exp d :=
    ((div_le_iff₀ hp).mp hr).trans
      (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hp).mp hd) (abs_nonneg _))
  rw [log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))] at hlog
  have : |discr K| ≤ N := by exact_mod_cast hlog.trans hN.le
  exact ⟨⟨K,inferInstance⟩,this,rfl⟩

lemma exists_container (d c : ℝ) :
    ∃ L : Amb, NumberField L ∧ ∀ K : Amb, [NumberField K] →
      log (finrank ℚ K) ≤ d → adelicCost K ≤ c → K ≤ L := by
  let s := {K : Amb | ∃ _ : NumberField K, log (finrank ℚ K) ≤ d ∧ adelicCost K ≤ c}
  have : Finite s := finite_cost d c
  have : ∀ k : s, NumberField k.val := fun k => by
    obtain ⟨h, _⟩ := k.property
    exact h
  exact ⟨⨆ k : s, k.val, inferInstance, fun K _ hd hc =>
    le_iSup (fun k : s => k.val) ⟨K, inferInstance, hd, hc⟩⟩

namespace GAction

variable {F : Amb} {X : Type*} [AddCommGroup X]

def CheapSplit (A : GAction F X) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ T : Twist A, T.Killed m →
    ∃ (K : Amb) (_ : NumberField K), F ≤ K ∧ T.Defined K 0 ∧
      log (finrank ℚ K) ≤ C * (1 + log m) ∧ adelicCost K ≤ C * (1 + log m)^2

variable {A : GAction F X}

theorem CheapSplit.levelFinite (h : A.CheapSplit) : A.LevelFinite := by
  obtain ⟨C, _, split⟩ := h
  intro m pos
  obtain ⟨L, _, hL⟩ := exists_container (C * (1 + log m)) (C * (1 + log m)^2)
  refine ⟨L, inferInstance, fun T k => ?_⟩
  obtain ⟨K, _, _, hK, hd, hc⟩ := split m pos T k
  exact hK.mono (hL K hd hc)

theorem cheapSplit [NumberField F] (r : A.Regular) (d : ℕ)
    (hcard : ∀ m : ℕ, 0 < m → {t : X | m • t = 0}.ncard = m^d)
    (good : ∀ᶠ p in cofinite, A.InertiaGood p) : A.CheapSplit := by
  have hfin : {p | ¬ A.InertiaGood p}.Finite := good
  obtain ⟨C, hC, cost⟩ := cost_of_controlled hfin.toFinset d F
  refine ⟨C, hC, fun m pos T k => ?_⟩
  obtain ⟨K, _, hFK, hd, hK, he⟩ := T.exists_division_field r le_rfl pos 0
    (fun g _ => by rw [sub_zero]; exact k g)
  rw [hcard m pos] at hd
  exact ⟨K, inferInstance, hFK, hK, cost m pos K hFK hd (fun p hp prime e =>
    (he p (by_contra fun h => hp (hfin.mem_toFinset.mpr h)) prime e).le)⟩

end GAction
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Splitting ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Bounds ===
section
/-!
# Quantitative splitting on a standard abelian variety

Verify the inertia criterion at primes with no slack in the metric estimates:
inertia acts trivially modulo reduction, and multiplication by a unit separates
points with the same reduction.

This yields low-cost fields for splitting twists, as well as (via
`AV.exists_division_field` and `AV.exists_grid_field`) precise control of the
local different when adjoining division or torsion points.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module Real Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable [MetricKit] (X : AV) [X.Standard] {F : Amb} [NumberField F] (d : X.Defined F)

namespace AV

local instance (priority := low) _instPads_Bounds : Pads := pads

lemma inertiaGood {p : Nat.Primes} (good : ∀ e : Pad p, X.slack (.fin e) = 1) :
    (X.auto d).InertiaGood p := by
  have := d.algebraic
  intro m prime e x hx g hg he
  have ge : F ≤ padAlg e := (le_alg F).trans (alg_le_padAlg _)
  have hrat := (X.auto_defined_of_le d ge).mp hx
  rw [smul_sub, sub_eq_zero] at he
  exact X.eq_of_nsmul_eq (good e) ((World.v_nat_unit e m).mpr prime) he
    (hrat.chord_inertia (d g.property).toStable hg)

lemma cofinite_inertiaGood : ∀ᶠ p in cofinite, (X.auto d).InertiaGood p :=
  X.slack.cofinite.mono fun _ good => X.inertiaGood d good

lemma cheapSplit [TorusKit] : (X.auto d).CheapSplit :=
  GAction.cheapSplit (X.auto_regular d) _ X.torsion_ncard (X.cofinite_inertiaGood d)

end AV

/-- A field defining the twisted zero, with bounds uniform in the twist and multiplier. -/
theorem Twist.split [TorusKit] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ T : Twist (X.auto d), T.Killed m →
      ∃ (K : Amb) (_ : NumberField K), F ≤ K ∧ T.Defined K 0 ∧
        log (finrank ℚ K) ≤ C * (1 + log m) ∧ adelicCost K ≤ C * (1 + log m)^2 :=
  X.cheapSplit d

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Bounds ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Conclusion ===
section
/-!
# Reduction to unbounded periods

When the action comes from an abelian variety, apply finite-level descent.
To verify its hypotheses we may freely choose a standard reembedding.
-/

noncomputable section
namespace SAV.GAction

open OAI.NumberTheory.ShaFiniteness Filter

variable {Z : Type*} [AddCommGroup Z] {F : Amb}
  (A : GAction F Z) (X : AV) (d : X.Defined F) (f : Z ≃+ X)
  (hf : ∀ g z, f (A.act g z) = X.act g.val (f z))
include d hf

variable [ReembedKit]

lemma via_standard :
    ∃ (Y : AV) (_ : Y.Standard) (d' : Y.Defined F) (f' : Z ≃+ Y),
      ∀ g z, f' (A.act g z) = (Y.auto d').act g (f' z) := by
  obtain ⟨Y, e, _, _, std, he⟩ := reembed X
  refine ⟨Y, std, fun g hg => (he g (d hg)).1, f.trans e, fun g z => ?_⟩
  change e (f _) = Y.act _ _
  rw [hf]
  exact (he _ (d g.property)).2 _

variable [NumberField F] [MetricKit]

lemma cofinite_inertiaGood : ∀ᶠ p in cofinite, A.InertiaGood p := by
  obtain ⟨Y, _, d', e, he⟩ := A.via_standard X d f hf
  refine (Y.cofinite_inertiaGood d').mono ?_
  intro p good m prime q x hx g hg hm
  apply e.injective
  rw [he]
  exact good prime (hx.map e he) g hg (by rw [← he, ← map_sub, ← map_nsmul, hm, map_zero])

/-- If unbounded periods have been ruled out, only finitely many classes occur. -/
theorem finite_classes [TorusKit] (h : ¬ (X.auto d).Unbounded) :
    (Set.range (Twist.toClass (A := A))).Finite := by
  obtain ⟨Y, _, d', e, he⟩ := A.via_standard X d f hf
  have reg : A.Regular := (Y.auto_regular d').of_iso e he
  have fin : A.LevelFinite := (Y.cheapSplit d').levelFinite.of_injective e e.injective he
  exact fin.finite_classes reg (fun u => h (u.via_iso f hf))

end SAV.GAction
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Conclusion ===

-- === BEGIN OAI.NumberTheory.ShaAV.Descent.Proof ===
section


namespace SAV.Descent

instance [HasProjectiveModel] [NoBad] [TorusKit] [MetricKit] [ReembedKit] :
    ShaFinite where
  finite {k} _ _ A K _ _ _ := by
    obtain ⟨_, ⟨i⟩⟩ := exists_embedding k K
    obtain ⟨X, d, e, he⟩ := model A (base i)
    exact finite_of_twists A i
      ((action A i).finite_classes X d e he (NoBad.ok X (ground i) d))

end SAV.Descent
end
-- === END OAI.NumberTheory.ShaAV.Descent.Proof ===

end Conjectures.Bsd.ShaAvCoarsePoincareDescent
