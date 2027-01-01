import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle

/- Injectivity of the twisted spherical transform.

The sums over right cosets give a triangular system indexed by the squared
norm of the weight vector. We compare all minors over the valuation ring.
Equality of norms supplies a nonvanishing residue minor at each jump.
A two-sided Bruhat decomposition then puts the second weight in the rational
Weyl orbit of the first. The normalized orbital counting identity supplies
the Weyl invariance of each coefficient. Summing and descending on the norm
determines the character on the fixed lattice up to that group action.
A pinned representative and the divisibility of the dual torus give the
required twisted conjugator.

Uses the registered LiuWeyl and TcV results together with the local models,
descent and counting lemmas of the section convolution proof. -/

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

/-- Use independent left and right weights in the extremal minor argument
of LiuWeyl.WG.bruhat_neg. The winning translate is tested against the left
weight, whereas the polynomial uses the opposite of the right weight. -/
theorem cross [IsAlgClosed k] (hG : model G w D)
    {a b : Fin n → ℤ} (ha : General (mats G) a) (hb : co (mats G) b)
    {X : (M k n)ˣ} (hx : X ∈ G) :
    ∃ p q z : M k n, p ∈ mats G ∧ q ∈ mats G ∧ High b 0 p ∧ High (-a) 0 q ∧
      normal (mats G) z ∧ X.val = p*z*q := by
  let h := group G
  have ht := tori_conj h hG.irreducible hG.isClosed hG.param hG.maximal
  obtain ⟨z,hz,hn,had⟩ := winner h hG.irreducible hG.isClosed hG.param ht ha.1
    (minor_bi a) hb (mats_mem hx)
  rw [minor_ev] at hn
  obtain ⟨p,u,hp,hu,hh,hl,he⟩ := gauss h hG.isClosed ha.1 (prodG h hz.1 (mats_mem hx))
    (minor_ne.mp hn)
  obtain ⟨v,hv,hev⟩ := normal_co h hz hb
  have hc : controlled (mats G) a v p := by
    intro y hy
    obtain ⟨q,hq⟩ := had _ (prodG h hy hz.1)
    refine ⟨q,fun c => ?_⟩
    have eq : y*z*(pt b c*X.val) = y*(pt v c*p)*u := by
      rw [Matrix.mul_assoc y,←Matrix.mul_assoc z,ad_swap h hz.1,hev,Matrix.mul_assoc _ z,
        he,←Matrix.mul_assoc (pt v c),←Matrix.mul_assoc y]
    have e := hq c
    rwa [eq,hev,minor_ev,minor_ev,minor_right (lower_high hl),hl.minor_eq_one,mul_one] at e
  have hvp := hc.high h hG.isClosed hG.param hG.maximal hG.rank ha hv hp hh
  have hz' := h.norm_inv hz
  refine ⟨z⁻¹*p*z,u,z⁻¹,prodG h (prodG h hz'.1 hp) hz.1,hu,
    high_conj (h.det hz.1) hev hvp,lower_high hl,hz',?_⟩
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hz.1),Matrix.mul_assoc,←he,
    Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hz.1)]

lemma regular_refine (h e : Lattice r) (σ : Equiv.Perm (Fin n))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hf : StableDegree w σ h) (ef : StableDegree w σ e) :
    ∃ v, StableDegree w σ v ∧ (∀ d ∈ D, pairing d.1 v ≠ 0) ∧
      ∀ i j, grade w e i < grade w e j → grade w v i < grade w v j := by
  let T := insert (0 : Lattice r) (D.image Prod.fst ∪ Finset.univ.image w)
  have h0 : (0 : Lattice r) ∈ T := Finset.mem_insert_self _ _
  have ha (i : Fin n) : w i ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨N,hN⟩ := height_refinement T e h
  refine ⟨N • e + h,?_,?_,fun i j => hN _ (ha i) _ (ha j)⟩
  · intro i
    simp only [grade,pair_right_add,pair_right_smul]
    rw [show pairing (w (σ i)) e = pairing (w i) e from ef i,
      show pairing (w (σ i)) h = pairing (w i) h from hf i]
  intro d hd he
  have hd' : d.1 ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd))
  have hz (c : Lattice r) : pairing 0 c = 0 := by simp [pairing]
  rcases lt_trichotomy (pairing d.1 e) 0 with hn|hn|hn
  · have hh := hN _ hd' _ h0 (by rwa [hz])
    rw [hz,he] at hh
    exact lt_irrefl _ hh
  · rw [pair_right_add,pair_right_smul,hn,mul_zero,zero_add] at he
    exact hr _ hd he
  · have hh := hN _ h0 _ hd' (by rwa [hz])
    rw [hz,he] at hh
    exact lt_irrefl _ hh

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ : Equiv.Perm (Fin n)} {v u : Fin n → ℤ}

lemma adapted_normal [Infinite k] (hG : model G w D) {Z : (M k n)ˣ}
    (hn : Z ∈ Subgroup.normalizer (torGroup G)) (e : Lattice r) :
    SatakeLeading.adapted (grade w e) Z.val :=
  adapted_of_normalizer (torGroup G)
    (fun x hx => (diag_eq (show T (mats G) x.val from hx).2).symm)
    (same_grade (hG.grade_co e)) hn

lemma upper_twist (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    {p : (M k n)ˣ} (hv : ∀ i, v (σ i) = v i) (hp : upper v p.val) :
    upper v (twistMap σ f p).val := by
  intro i j ne he
  have hs (a) : v (σ.symm a) = v a :=
    (hv _).symm.trans (congrArg v (Equiv.apply_symm_apply σ a))
  rw [twist_entry,hp _ _ (σ.symm.injective.ne ne) (by rw [hs,hs]; exact he),map_zero]

lemma shared_support (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    {z : (M k n)ˣ} {P Q : M k n}
    (hv : ∀ i, v (σ i) = v i) (hvz : SatakeLeading.adapted v z.val)
    (huz : SatakeLeading.adapted u z.val) (hp : upper v P) (hq : upper u Q)
    (hn : ∀ i, Q i i ≠ 0) (he : P * (twistMap σ f z).val = z.val * Q) :
    ∀ i j, z.val (σ i) (σ j) ≠ 0 → z.val i j ≠ 0 := by
  obtain ⟨b,hb⟩ := SatakeLeading.adapted.column_height z hvz
  have aux (i j : Fin n) (hh : z.val i j ≠ 0) :
      ∃ l, P i l ≠ 0 ∧ z.val (σ.symm l) (σ.symm j) ≠ 0 := by
    have hsum : (∑ l, P i l * (twistMap σ f z).val l j) ≠ 0 := by
      rw [←Matrix.mul_apply,he,huz.row_product hq hh]
      exact mul_ne_zero hh (hn _)
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨hp',hz'⟩ := mul_ne_zero_iff.mp hl
    exact ⟨l,hp',fun e => hz' (by rw [twist_entry,e,map_zero])⟩
  have bound (j) : b (σ.symm j) ≤ b j := by
    have hc : (∑ i, z.inv j i * z.val i j) ≠ 0 := by
      rw [←Matrix.mul_apply,z.inv_val,Matrix.one_apply_eq];exact one_ne_zero
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hij := (mul_ne_zero_iff.mp hi).2
    obtain ⟨l,hl,hz⟩ := aux i j hij
    rw [←hb _ _ hij,←hb _ _ hz,←hv (σ.symm l),Equiv.apply_symm_apply]
    exact le_of_not_gt (fun h => hl (hp i l (fun e => (ne_of_lt h) (congrArg v e)) h.le))
  have hbe := perm_nonincreasing σ.symm b bound
  intro i j hij
  obtain ⟨l,hl,hz⟩ := aux (σ i) (σ j) hij
  have heq : v l = v (σ i) := by
    exact ((congrArg v (σ.apply_symm_apply l)).symm.trans (hv (σ.symm l))).trans
      ((hb _ _ hz).trans ((hbe _).trans (hb _ _ hij).symm))
  have eq : σ i = l := Classical.byContradiction (fun ne => hl (hp _ _ ne heq.ge))
  rw [←eq,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hz
  exact hz

lemma stable_support (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    {p q z : (M k n)ˣ} (hv : ∀ i, v (σ i) = v i) (hu : ∀ i, u (σ i) = u i)
    (hvz : SatakeLeading.adapted v z.val) (huz : SatakeLeading.adapted u z.val)
    (hp : upper v p.val) (hp' : upper v p.inv)
    (hq : upper u q.val) (hq' : upper u q.inv)
    (hf : twistMap σ f (p*z*q) = p*z*q) :
    ∀ i j, z.val (σ i) (σ j) ≠ 0 → z.val i j ≠ 0 := by
  let F := twistMap σ f
  have he : (p⁻¹*F p) * F z = z * (q*(F q)⁻¹) := by
    have hi : F p * F z * F q = p * z * q := by rw [←map_mul,←map_mul]; exact hf
    calc
      _ = p⁻¹*(F p*F z*F q)*(F q)⁻¹ := by group
      _ = _ := by rw [hi];group
  have hqu : upper u (F q).inv := by
    change upper u ((F q)⁻¹).val
    rw [←map_inv]; exact upper_twist σ f (p:=q⁻¹) hu hq'
  have hqv : upper u (F q).val := upper_twist σ f hu hq
  refine shared_support σ f hv hvz huz
    (multiply_upper hp' (upper_twist σ f hv hp)) (multiply_upper hq hqu) ?_
    (congrArg Units.val he)
  intro i
  rw [diag_mul_entry hq hqu]
  exact mul_ne_zero (diag_nz q hq hq' i).1 (diag_nz (F q) hqv hqu i).2

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData
variable {I : Type} [Fintype I]

namespace Major
def lower (a : I → ℤ) (c : ℤ) : ℤ := ∑ i, max (c - a i) 0

lemma lower_mono (a b : I → ℤ) (h : ∀ s : Finset I, ∃ t : Finset I,
    t.card = s.card ∧ (∑ i ∈ t, a i) ≤ ∑ i ∈ s, b i) (c : ℤ) :
    lower b c ≤ lower a c := by
  let s := Finset.univ.filter (fun i => b i < c)
  obtain ⟨t,hc,ht⟩ := h s
  have hb : lower b c = ∑ i ∈ s, (c-b i) := by
    unfold lower s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> omega
  rw [hb]
  calc
    _ ≤ ∑ i ∈ t, (c-a i) := by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.sum_const,hc]
      exact sub_le_sub_left ht _
    _ ≤ ∑ i ∈ t, max (c-a i) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ lower a c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
      (fun _ _ _ => le_max_right _ _)

lemma ramp (L x : ℤ) (hl : L ≤ x) (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, max (L + (k : ℤ) - x) 0) =
      max (L + (N : ℤ) - x) 0 * (max (L + (N : ℤ) - x) 0 - 1) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero,Nat.cast_zero,add_zero,max_eq_right (by omega : L-x ≤ 0)]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
    by_cases h : 0 ≤ L + (n : ℤ) - x
    · rw [max_eq_left h,max_eq_left (by omega : 0 ≤ L + ((n:ℤ)+1) - x)]
      ring
    · rw [max_eq_right (by omega : L + (n:ℤ) - x ≤ 0),
        max_eq_right (by omega : L + ((n:ℤ)+1) - x ≤ 0)]
      ring

lemma lower_sum (a : I → ℤ) (L : ℤ) (N : ℕ)
    (ha : ∀ i, L ≤ a i ∧ a i ≤ L + N) :
    2 * (∑ k ∈ Finset.range N, lower a (L + k)) =
      (∑ i, a i ^ 2) + (1 - 2*(L+N)) * (∑ i, a i) +
        ∑ _i : I, (L+N) * (L+N-1) := by
  have hi (i : I) :
      2 * (∑ k ∈ Finset.range N, max (L + (k : ℤ) - a i) 0) =
        a i ^ 2 + (1 - 2*(L+N)) * a i + (L+N) * (L+N-1) := by
    rw [ramp _ _ (ha i).1,max_eq_left (sub_nonneg.mpr (ha i).2)]
    ring
  unfold lower
  rw [Finset.sum_comm,Finset.mul_sum]
  simp_rw [hi]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum]

/-- Integrate the inequalities on an interval containing both supports and
one specified test point. At equality the error at this point vanishes. -/
lemma at_threshold (a b : I → ℤ) (h : ∀ c, lower b c ≤ lower a c)
    (hs : (∑ i, a i) = ∑ i, b i) (c : ℤ) :
    (∑ i, b i ^ 2) ≤ (∑ i, a i ^ 2) ∧
    ((∑ i, b i ^ 2) = (∑ i, a i ^ 2) → lower b c = lower a c) := by
  let M := Finset.univ.sup (fun i => (a i).natAbs + (b i).natAbs)
  let L : ℤ := -((M : ℤ) + c.natAbs)
  let N : ℕ := 2 * (M + c.natAbs) + 1
  have hM (i : I) : (a i).natAbs + (b i).natAbs ≤ M :=
    Finset.le_sup (f := fun i => (a i).natAbs + (b i).natAbs) (Finset.mem_univ i)
  have ha := lower_sum a L N (fun i => by have := hM i; unfold L N; omega)
  have hb := lower_sum b L N (fun i => by have := hM i; unfold L N; omega)
  rw [hs] at ha
  have he : 2 * (∑ k ∈ Finset.range N, (lower a (L+k) - lower b (L+k))) =
      (∑ i, a i ^ 2) - ∑ i, b i ^ 2 := by
    rw [Finset.sum_sub_distrib,mul_sub,ha,hb]
    omega
  have hp (k : ℕ) (_ : k ∈ Finset.range N) : 0 ≤ lower a (L+k) - lower b (L+k) :=
    sub_nonneg.mpr (h _)
  have hnonneg := Finset.sum_nonneg hp
  have hidx : (c-L).toNat ∈ Finset.range N := by
    rw [Finset.mem_range]
    unfold L N
    omega
  have hle := Finset.single_le_sum hp hidx
  rw [show L + ((c-L).toNat : ℤ) = c by unfold L; omega] at hle
  exact ⟨by omega,fun _ => by have := h c; omega⟩

lemma multiplicity (a : I → ℤ) (c : ℤ) :
    lower a (c+1) + lower a (c-1) - 2 * lower a c =
      (Fintype.card {i // a i = c} : ℤ) := by
  unfold lower
  rw [Fintype.card_subtype,Finset.natCast_card_filter,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> omega
end Major

theorem majorization (a b : I → ℤ) (h : ∀ s : Finset I, ∃ t : Finset I,
    t.card = s.card ∧ (∑ i ∈ t, a i) ≤ ∑ i ∈ s, b i) (hs : (∑ i, a i) = ∑ i, b i) :
    (∑ i, b i ^ 2) ≤ (∑ i, a i ^ 2) ∧
    ((∑ i, b i ^ 2) = (∑ i, a i ^ 2) → ∃ π : Equiv.Perm I, ∀ i, b i = a (π i)) := by
  have hh := Major.at_threshold a b (Major.lower_mono a b h) hs
  refine ⟨(hh 0).1,?_⟩
  intro he
  have eq (c : ℤ) := (hh c).2 he
  have hc (c : ℤ) : Fintype.card {i // b i = c} = Fintype.card {i // a i = c} := by
    apply Nat.cast_injective (R := ℤ)
    rw [←Major.multiplicity,←Major.multiplicity,eq,eq,eq]
  let e : ∀ c : ℤ, {i // b i = c} ≃ {i // a i = c} := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData.Major

variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field E]

lemma prod_power (t : E) (ht : t ≠ 0) (a : I → ℤ) :
    (∏ i, t ^ a i) = t ^ (∑ i, a i) := by
  have aux (s : Finset I) : (∏ i ∈ s, t ^ a i) = t ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty,zpow_zero]
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ ht]
  exact aux _

lemma det_mem (O : Subring E) (B : Matrix I I E) (hB : ∀ i j, B i j ∈ O) :
    B.det ∈ O := by
  let C : Matrix I I O := Matrix.of fun i j => ⟨B i j,hB i j⟩
  have he : O.subtype.mapMatrix C = B := rfl
  rw [←he,←RingHom.map_det]
  exact C.det.property

lemma power_mem (O : Subring E) (t : E) (hto : t ∈ O) {e : ℤ} (he : 0 ≤ e) :
    t ^ e ∈ O := by
  rw [←Int.toNat_of_nonneg he,zpow_natCast]
  exact O.pow_mem hto _

/-- Expand the rows first. A choice function gives one row of B for each row
of the minor, with a scalar from A and the corresponding diagonal entry. -/
lemma minor_expand (a : I → ℤ) (t : E) (A B : Matrix I I E) (r c : J → I) :
    ((A * Matrix.diagonal (fun i => t ^ a i) * B).submatrix r c).det =
      ∑ f : J → I, (∏ i, A (r i) (f i) * t ^ a (f i)) * (B.submatrix f c).det := by
  let H (i : J) (k : I) := fun j : J => A (r i) k * t ^ a k * B k (c j)
  let F := (Matrix.detRowAlternating (n := J) (R := E)).toMultilinearMap
  have hm : (A * Matrix.diagonal (fun i => t ^ a i) * B).submatrix r c =
      Matrix.of (fun i => ∑ k, H i k) := by
    ext i j
    rw [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.of_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]
  rw [hm]
  change F (fun i => ∑ k, H i k) = _
  rw [F.map_sum (α := fun _ => I) H]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact Matrix.det_mul_column (fun i => A (r i) (f i) * t ^ a (f i)) (B.submatrix f c)

lemma minor_bound (O : Subring E) (t : E) (ht : t ≠ 0) (hto : t ∈ O)
    (a : I → ℤ) (A B : Matrix I I E) (hA : ∀ i j, A i j ∈ O) (hB : ∀ i j, B i j ∈ O)
    (r c : J → I) (N : ℤ) (h : ∀ f : J → I, Function.Injective f → N ≤ ∑ i, a (f i)) :
    t ^ (-N) * ((A * Matrix.diagonal (fun i => t ^ a i) * B).submatrix r c).det ∈ O := by
  rw [minor_expand,Finset.mul_sum]
  refine sum_mem fun f _ => ?_
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib,prod_power t ht,←mul_assoc,
      mul_left_comm (t ^ (-N)),←zpow_add₀ ht]
    have hn : 0 ≤ -N + ∑ i, a (f i) := by have := h f hf; omega
    exact O.mul_mem (O.mul_mem (prod_mem (fun i _ => hA (r i) (f i)))
      (power_mem O t hto hn)) (det_mem O _ (fun i j => hB (f i) (c j)))
  · have hz : (B.submatrix f c).det = 0 := by
      by_contra hn
      apply hf
      intro i j he
      by_contra hij
      apply hn
      apply Matrix.det_zero_of_row_eq hij
      exact funext fun z => congrArg (fun k => B k (c z)) he
    rw [hz,mul_zero,mul_zero]
    exact O.zero_mem

end SatakeData.Major
end
end

section
noncomputable section
namespace SatakeData
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E]

lemma Major.det_triangular (t : E) (ht : t ≠ 0) (b v : I → ℤ) (X : Matrix I I E)
    (htri : ∀ i j, v i ≤ v j → X i j = if i = j then t ^ b i else 0) :
    X.det = t ^ (∑ i, b i) := by
  rw [Matrix.det_apply',Finset.sum_eq_single 1]
  · have hd (i : I) : X i i = t ^ b i := by rw [htri i i le_rfl,ite_eq_left rfl]
    simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply,hd]
    exact Major.prod_power t ht b
  · intro π _ hne
    suffices hz : (∏ i, X (π i) i) = 0 by rw [hz,mul_zero]
    by_contra hn
    have hnz (i) : X (π i) i ≠ 0 := fun h0 =>
      hn (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hfix (i) (hi : v (π i) ≤ v i) : π i = i := by
      by_contra h
      exact hnz i (by rw [htri _ _ hi,ite_eq_right h])
    have hle (i) : v i ≤ v (π i) := by
      by_contra! h
      exact h.ne (congrArg v (hfix i h.le))
    apply hne
    ext i
    apply hfix i
    by_contra! hlt
    have hsum : (∑ j, v j) < ∑ j, v (π j) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ _,hlt⟩
    rw [Equiv.sum_comp π v] at hsum
    exact lt_irrefl _ hsum
  · simp

lemma Major.principal_det (t : E) (ht : t ≠ 0) (b v : I → ℤ) (X : Matrix I I E)
    (htri : ∀ i j, v i ≤ v j → X i j = if i = j then t ^ b i else 0)
    (s : Finset I) :
    (X.submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).det =
      t ^ (∑ i ∈ s, b i) := by
  rw [←Finset.sum_coe_sort]
  apply Major.det_triangular t ht (fun i : ↥s => b i.val) (fun i : ↥s => v i.val)
  intro i j hij
  rw [Matrix.submatrix_apply,htri i.val j.val hij]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (show i.val ≠ j.val from fun e => he (Subtype.ext e)),ite_eq_right he]

theorem majorization_input (O : Subring E) (t : E)
    (ht : t ≠ 0) (ht' : t⁻¹ ∉ O) (hto : t ∈ O)
    (a b v : I → ℤ) (X A B : Matrix I I E)
    (hA : ∀ i j, A i j ∈ O) (hB : ∀ i j, B i j ∈ O)
    (hX : X = A * Matrix.diagonal (fun i => t ^ a i) * B)
    (htri : ∀ i j, v i ≤ v j → X i j = if i = j then t ^ b i else 0) :
    ∀ s : Finset I, ∃ t' : Finset I, t'.card = s.card ∧ (∑ i ∈ t', a i) ≤ ∑ i ∈ s, b i := by
  intro s
  by_contra hex
  let N := 1 + ∑ i ∈ s, b i
  have hN (f : ↥s → I) (hf : Function.Injective f) : N ≤ ∑ i, a (f i) := by
    let T := Finset.univ.map (⟨f,hf⟩ : ↥s ↪ I)
    have hcard : T.card = s.card := by
      unfold T
      rw [Finset.card_map,Finset.card_univ,Fintype.card_coe]
    have hsum : (∑ i ∈ T, a i) = ∑ i, a (f i) := by
      unfold T
      rw [Finset.sum_map]
      rfl
    have hh : ¬ (∑ i, a (f i)) ≤ ∑ i ∈ s, b i :=
      fun h => hex ⟨T,hcard,hsum.trans_le h⟩
    unfold N
    omega
  have hm := Major.minor_bound O t ht hto a A B hA hB
    (fun i : ↥s => i.val) (fun j : ↥s => j.val) N hN
  rw [←hX,Major.principal_det t ht b v X htri s,←zpow_add₀ ht,
    show -N + (∑ i ∈ s, b i) = -1 by unfold N; omega,zpow_neg,zpow_one] at hm
  exact ht' hm

end SatakeData
end
end

section
noncomputable section
namespace SatakeData

variable {I E : Type} [Fintype I] [DecidableEq I] [Field E]

abbrev lowSet (b : I → ℤ) (c : ℤ) : Finset I := Finset.univ.filter (fun i => b i ≤ c)

namespace Major

/-- An injection minimizing the weight on a lower cut cannot take any value
strictly above the cut. -/
lemma cut_weight (a b : I → ℤ) (π : Equiv.Perm I) (hπ : ∀ i, b i = a (π i))
    (c : ℤ) (f : ↥(lowSet b c) → I) (hf : Function.Injective f) :
    (∑ i ∈ lowSet b c, b i) ≤ (∑ i, a (f i)) ∧
    ((∑ i, a (f i)) ≤ (∑ i ∈ lowSet b c, b i) → ∀ i, a (f i) ≤ c) := by
  have hupper : (∑ i, max (c - a (f i)) 0) ≤ ∑ i, max (c - a i) 0 := by
    let e : ↥(lowSet b c) ↪ I := ⟨f,hf⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.map e))
      (f := fun i => max (c - a i) 0) (fun _ _ _ => le_max_right _ _)
    rw [Finset.sum_map] at h
    exact h
  have heq : (∑ i, max (c - a i) 0) = ∑ i ∈ lowSet b c, (c - b i) := by
    rw [←Equiv.sum_comp π (fun i => max (c - a i) 0)]
    unfold lowSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←hπ]
    split <;> omega
  rw [heq,Finset.sum_sub_distrib,Finset.sum_const] at hupper
  have hle (i : ↥(lowSet b c)) (_ : i ∈ Finset.univ) :
      c - a (f i) ≤ max (c - a (f i)) 0 := le_max_left _ _
  constructor
  · have h := Finset.sum_le_sum hle
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe] at h
    omega
  intro h i
  by_contra! hgt
  have hlt := Finset.sum_lt_sum hle
    ⟨i,Finset.mem_univ _,by omega⟩
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe] at hlt
  omega

lemma small_mul (O : ValuationSubring E) {x y : E} (hx : x ∈ O) (hy : y ∈ O.nonunits) :
    x * y ∈ O.nonunits := by
  rw [O.mem_nonunits_iff,map_mul]
  refine lt_of_le_of_lt ?_ (O.mem_nonunits_iff.mp hy)
  exact (mul_le_mul_of_nonneg_right ((O.valuation_le_one_iff _).mpr hx) zero_le).trans_eq
    (one_mul _)

lemma power_small (O : ValuationSubring E) (t : E) (ht : t ≠ 0)
    (ht' : t⁻¹ ∉ O) (hto : t ∈ O) {k : ℤ} (hk : 0 < k) : t ^ k ∈ O.nonunits := by
  rw [show k = (k-1)+1 by omega,zpow_add₀ ht,zpow_one]
  exact small_mul O (power_mem O.toSubring t hto (by omega)) (O.mem_nonunits_iff_or.mpr (Or.inr ht'))

end Major
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k]

namespace Major

lemma row_projection (Y X : Matrix I I k) (s : Finset I)
    (f : ↥s → I) (hd : (X.submatrix Subtype.val f).det ≠ 0)
    (i : I) (hs : ∀ j ∉ s, Y i j = 0) (hz : ∀ j, (Y * X) i (f j) = 0) :
    ∀ j, Y i j = 0 := by
  let M := X.submatrix (fun j : ↥s => j.val) f
  let w : ↥s → k := fun j => Y i j.val
  have hm : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  have hw : w = 0 := by
    apply Matrix.vecMul_injective_of_isUnit hm
    change Matrix.vecMul w M = Matrix.vecMul 0 M
    rw [Matrix.zero_vecMul]
    funext j
    change (∑ l : ↥s, Y i l.val * X l.val (f j)) = 0
    calc
      _ = ∑ l ∈ s, Y i l * X l (f j) :=
        Finset.sum_coe_sort s (fun l => Y i l * X l (f j))
      _ = ∑ l, Y i l * X l (f j) := Finset.sum_subset (Finset.subset_univ s)
        (fun l _ hn => by rw [hs l hn,zero_mul])
      _ = 0 := hz j
  intro j
  by_cases h : j ∈ s
  · exact congrFun hw ⟨j,h⟩
  · exact hs j h

lemma support_le (a b : I → ℤ) (P Q Z X : (Matrix I I k)ˣ)
    (hX : X = P * Z * Q)
    (hP : ∀ i j, b i < b j → P.inv i j = 0)
    (hQ : ∀ i j, a j < a i → Q.val i j = 0)
    (hZ : ∀ i j j', Z.val i j ≠ 0 → Z.val i j' ≠ 0 → a j = a j')
    (hcut : ∀ c : ℤ, ∃ f : ↥(lowSet b c) → I, (∀ i, a (f i) ≤ c) ∧
      (X.val.submatrix Subtype.val f).det ≠ 0) :
    ∀ i j, Z.val i j ≠ 0 → a j ≤ b i := by
  intro i j hij
  by_contra! hlt
  obtain ⟨f,hf,hd⟩ := hcut (b i)
  have hs (l) (hn : l ∉ lowSet b (b i)) : P.inv i l = 0 :=
    hP i l (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hz (l) : (P.inv * X.val) i (f l) = 0 := by
    rw [hX,Units.val_mul,Units.val_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
      P.inv_val,one_mul,Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : Z.val i z = 0
    · rw [h,zero_mul]
    have ha := hZ i j z hij h
    rw [hQ z (f l) ((hf l).trans_lt (hlt.trans_eq ha)),mul_zero]
  have hr := row_projection P.inv X.val (lowSet b (b i)) f hd i hs hz
  have he : (P.inv * P.val) i i = (1 : Matrix I I k) i i :=
    congrArg (fun M : Matrix I I k => M i i) P.inv_val
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at he
  have he' : (∑ j, P.inv i j * P.val j i) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hr,zero_mul]
  exact zero_ne_one (he'.symm.trans he)

lemma nz_perm (Z : (Matrix I I k)ˣ) : ∃ π : Equiv.Perm I, ∀ i, Z.val (π i) i ≠ 0 := by
  by_contra! hn
  apply ((Matrix.isUnit_iff_isUnit_det Z.val).mp Z.isUnit).ne_zero
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨i,hi⟩ := hn π
  have hh : (∏ j, Z.val (π j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hh,mul_zero]

end Major

theorem cut_support (a b : I → ℤ) (P Q Z X : (Matrix I I k)ˣ)
    (hX : X = P * Z * Q)
    (hP : ∀ i j, b i < b j → P.inv i j = 0)
    (hQ : ∀ i j, a j < a i → Q.val i j = 0)
    (hZ : ∀ i j j', Z.val i j ≠ 0 → Z.val i j' ≠ 0 → a j = a j')
    (hperm : ∃ π : Equiv.Perm I, ∀ i, b i = a (π i))
    (hcut : ∀ c : ℤ, ∃ f : ↥(lowSet b c) → I, (∀ i, a (f i) ≤ c) ∧
      (X.val.submatrix Subtype.val f).det ≠ 0) :
    ∀ i j, Z.val i j ≠ 0 → b i = a j := by
  obtain ⟨π,hπ⟩ := hperm
  obtain ⟨ρ,hρ⟩ := Major.nz_perm Z
  have hle := Major.support_le a b P Q Z X hX hP hQ hZ hcut
  have hs : (∑ i, b (ρ i)) = ∑ i, a i := by
    rw [Equiv.sum_comp ρ b]
    exact (Finset.sum_congr rfl (fun i _ => hπ i)).trans (Equiv.sum_comp π a)
  have he (i : I) : b (ρ i) = a i := by
    refine le_antisymm ?_ (hle _ _ (hρ i))
    by_contra! ht
    have hlt : (∑ j, a j) < ∑ j, b (ρ j) :=
      Finset.sum_lt_sum (fun j _ => hle _ _ (hρ j)) ⟨i,Finset.mem_univ _,ht⟩
    exact hlt.ne hs.symm
  intro i j hz
  obtain ⟨i,rfl⟩ := ρ.surjective i
  exact (he i).trans (hZ _ _ _ (hρ i) hz)

end SatakeData
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

lemma upper_pair [IsAlgClosed k] (hG : model G w D)
    {v : Lattice r} (hr : ∀ d ∈ D, pairing d.1 v ≠ 0)
    {d : Fin n → ℤ} (hd : General (mats G) d)
    (href : ∀ i j, grade w v i < grade w v j → d i < d j)
    {x : (M k n)ˣ} (hx : x ∈ G) (hu : High d 0 x.val) :
    upper (grade w v) x.val ∧ upper (grade w v) x.inv := by
  refine ⟨(hG.borel hr hd href (mats_mem hx) hu).1,?_⟩
  change upper _ (x⁻¹).val
  apply (hG.borel hr hd href (mats_mem (G.inv_mem hx)) ?_).1
  rw [Matrix.coe_units_inv]
  exact hu.inv x.isUnit

/-- A nonvanishing minor at every jump detects the full relative position,
including when several weights have the same height. -/
theorem witness [IsAlgClosed k] (hG : model G w D)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w σ h)
    (he : StableDegree w σ e) (ha : StableDegree w σ a)
    {X : (M k n)ˣ} (hx : X ∈ G) (F : k →+* k) (hfx : twistMap σ F X = X)
    (hperm : ∃ π : Equiv.Perm (Fin n), ∀ i, grade w a i = grade w e (π i))
    (hcut : ∀ c : ℤ, ∃ f : ↥(lowSet (grade w a) c) → Fin n,
      (∀ i, grade w e (f i) ≤ c) ∧ (X.val.submatrix Subtype.val f).det ≠ 0) :
    ∃ z ∈ G, z ∈ Subgroup.normalizer (torGroup G) ∧
      (∀ i j, z.val (σ i) (σ j) ≠ 0 → z.val i j ≠ 0) ∧
      ∀ i j, z.val i j ≠ 0 → grade w a i = grade w e j := by
  obtain ⟨v,hv,hvr,hva⟩ := regular_refine h a σ hr hf ha
  have hen : StableDegree w σ (-e) := (indexNeg (w:=w) (σ:=σ) ⟨e,he⟩).property
  obtain ⟨s,hs,hsr,hse⟩ := regular_refine h (-e) σ hr hf hen
  obtain ⟨v',gv,rv⟩ := refine_order (group G) (hG.grade_co v)
  obtain ⟨s',gs,rs⟩ := refine_order (group G) (hG.grade_co s)
  obtain ⟨p,q,z,hp,hq,hp₀,hq₀,hz,eq⟩ := cross hG (general_neg (group G) gs) gv.1 hx
  rw [neg_neg] at hq₀
  obtain ⟨P,hP,rfl⟩ := hp
  obtain ⟨Q,hQ,rfl⟩ := hq
  obtain ⟨Z,hZ,ez⟩ := hz.1
  have hn := normal_torGroup (show normal (mats G) Z.val from ez.symm ▸ hz)
  have fac : X = P*Z*Q := Units.ext (by
    change X.val = P.val * Z.val * Q.val
    rw [ez,eq])
  obtain ⟨hpu,hpi⟩ := upper_pair hG hvr gv rv hP hp₀
  obtain ⟨hqu,hqi⟩ := upper_pair hG hsr gs rs hQ hq₀
  refine ⟨Z,hZ,hn,stable_support σ F hv hs (adapted_normal hG hn v)
    (adapted_normal hG hn s) hpu hpi hqu hqi (by rw [←fac];exact hfx),
    cut_support _ _ P Q Z X fac ?_ ?_ (adapted_normal hG hn e).2 hperm hcut⟩
  · intro i j hij
    exact hpi i j (fun h' => hij.ne (congrArg _ h')) (hva _ _ hij).le
  intro i j hij
  apply hqu i j (fun h' => hij.ne (congrArg _ h'.symm))
  apply le_of_lt (hse _ _ ?_)
  simp only [grade,pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_lt_neg_iff]
  exact hij

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

def Action (w : Fin n → Lattice r) (y : (M k n)ˣ)
    (A : Lattice r ≃ₗ[ℤ] Lattice r) : Prop :=
  ∀ e i j, y.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e

lemma action_inv [Infinite k] (hG : model G w D) {y : (M k n)ˣ}
    (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G))
    {A : Lattice r ≃ₗ[ℤ] Lattice r} (ha : Action w y A) : Action w y⁻¹ A.symm := by
  have hgi := G.inv_mem hy
  obtain ⟨π,_,hr⟩ := hG.normal_grade_perm hgi ((Subgroup.normalizer _).inv_mem hn)
  intro e i j hij
  have h1 : Rel (grade w e) (grade w (A.symm e)) y.val := by
    intro b c hbc
    have hh := ha (A.symm e) b c hbc
    rw [A.apply_symm_apply] at hh
    exact hh
  have h2 := rel_product (hr e) h1
  change Rel _ _ (y.inv * y.val) at h2
  rw [y.inv_val] at h2
  exact (h2 i i (by rw [Matrix.one_apply_eq]; exact one_ne_zero)).symm.trans (hr e i j hij)

def Represents (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r)
    (σ : Equiv.Perm (Fin n)) (f : k →+* k) (p : Equiv.Perm (Index w σ)) : Prop :=
  ∃ y ∈ G, y ∈ Subgroup.normalizer (torGroup G) ∧ twistMap σ f y = y ∧
    ∃ A : Lattice r ≃ₗ[ℤ] Lattice r, Action w y A ∧ ∀ i : Index w σ, (p i).val = A i.val

def weyl [Infinite k] (hG : model G w D) (σ : Equiv.Perm (Fin n)) (f : k →+* k) :
    Subgroup (Equiv.Perm (Index w σ)) where
  carrier := {p | Represents G w σ f p}
  one_mem' := by
    refine ⟨1,G.one_mem,(Subgroup.normalizer _).one_mem,map_one _,
      LinearEquiv.refl ℤ _,?_,fun _ => rfl⟩
    intro e i j h
    have eq : i = j := by
      by_contra ne
      exact h (Matrix.one_apply_ne ne)
    subst j
    rfl
  mul_mem' := by
    rintro p p' ⟨y,hy,hn,hf,A,ha,hp⟩ ⟨z,hz,hm,hg,B,hb,hp'⟩
    refine ⟨y*z,G.mul_mem hy hz,(Subgroup.normalizer _).mul_mem hn hm,
      by rw [map_mul,hf,hg],B.trans A,?_,?_⟩
    · intro e i j hij
      exact rel_product (v:=grade w e) (v':=grade w (B e)) (v'':=grade w (A (B e)))
        (ha (B e)) (hb e) i j hij
    intro i
    change (p (p' i)).val = A (B i.val)
    rw [hp,hp']
  inv_mem' := by
    rintro p ⟨y,hy,hn,hf,A,ha,hp⟩
    refine ⟨y⁻¹,G.inv_mem hy,(Subgroup.normalizer _).inv_mem hn,by rw [map_inv,hf],
      A.symm,action_inv hG hy hn ha,?_⟩
    intro i
    apply A.injective
    rw [←hp,A.apply_symm_apply]
    change (p (p.symm i)).val = i.val
    rw [p.apply_symm_apply]

lemma weyl_finite [Infinite k] (hG : model G w D) (σ : Equiv.Perm (Fin n)) (f : k →+* k) :
    Finite (weyl hG σ f) := by
  classical
  have hp (p : weyl hG σ f) : ∃ π : Equiv.Perm (Fin n),
      ∀ i : Index w σ, ∀ a, grade w (p.val i).val a = grade w i.val (π a) := by
    obtain ⟨y,hy,_,_,A,ha,he⟩ := (show Represents _ _ _ _ p.val from p.property)
    obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
    exact ⟨π,fun i a => by rw [he];exact ha _ _ _ (hπ a)⟩
  choose π hπ using hp
  apply Finite.of_injective π
  intro a b e
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply Subtype.ext
  apply hG.pair_ext
  intro j
  exact (hπ a i j).trans (by rw [e];exact (hπ b i j).symm)

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

variable [IsAlgClosed k] [IsAlgClosed l]

lemma dual_match (hg : model G w D) (hl : model L u (D.image Prod.swap))
    {y : (M k n)ˣ} (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G)) :
    ∃ x ∈ L, x ∈ Subgroup.normalizer (torGroup L) ∧
      ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
        pairing (w a) (u b) = pairing (w i) (u j) := by
  have d : (D.image Prod.swap).image Prod.swap = D := by
    ext p
    simp only [Finset.image_image,Function.comp_def,Prod.swap_swap,Finset.image_id']
  have hg' : model G w ((D.image Prod.swap).image Prod.swap) := by rw [d];exact hg
  obtain ⟨x,hx,hxn,hm⟩ := hl.match_normal hg' hy hn
  refine ⟨x,hx,hxn,?_⟩
  intro i j a b hi hj
  rw [pair_flip (w a),pair_flip (w i)]
  exact hm j i _ _ hj hi

lemma rationalize (hG : model G w D)
    {S : Set (MvPolynomial (Bi n) ℤ)} (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (f : k →+* k) {q : ℕ} (hq : 1 < q) (hf : ∀ z, f z = z ^ q)
    {y : (M k n)ˣ} (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G))
    (hfix : ∀ i j, y.val (σ i) (σ j) ≠ 0 → y.val i j ≠ 0)
    {A : Lattice r ≃ₗ[ℤ] Lattice r} (ha : Action w y A) :
    ∃ z ∈ G, z ∈ Subgroup.normalizer (torGroup G) ∧ twistMap σ f z = z ∧ Action w z A := by
  have st := twist_stable hg σ hs f
  have hsub (i j) (hy' : (twistMap σ f y).val i j ≠ 0) : y.val i j ≠ 0 := by
    refine perm_support (Equiv.prodCongr σ.symm σ.symm) (fun z => y.val z.1 z.2 ≠ 0) ?_ (i,j) ?_
    · intro t ht
      apply hfix
      change y.val (σ (σ.symm t.1)) (σ (σ.symm t.2)) ≠ 0
      rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    intro h
    exact hy' (by rw [twist_entry,show y.val (σ.symm i) (σ.symm j) = 0 from h,map_zero])
  have hw (i j b) (hj : y.val i j ≠ 0) (hb : y.val i b ≠ 0) : w j = w b := by
    let Y : WY.Norm (mats G) := ⟨y.val,torGroup_normal hy hn⟩
    let a : ModelW G := ⟨onT (group G) Y,Y,rfl⟩
    exact (hG.coord_entry Y a rfl (i:=i) (a:=j) hj).symm.trans
      (hG.coord_entry Y a rfl (i:=i) (a:=b) hb)
  have hc := hG.row_weights_tor hy (st y hy)
    (fun i j b hj hb => hw i j b hj (hsub i b hb)) hw
  obtain ⟨b,hb,eb⟩ := hG.langT σ f hq hf (tor_stable σ f st) hc
  have hb' := (torGroup G).inv_mem hb
  refine ⟨y*b⁻¹,G.mul_mem hy (torGroup_le _ hb'),
    (Subgroup.normalizer _).mul_mem hn (Subgroup.le_normalizer hb'),?_,?_⟩
  · rw [map_mul,map_inv,eb,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,
      one_mul]
  intro e i j h
  refine ha e i j (fun eq => h ?_)
  rw [Units.val_mul,diag_eq (show T (mats G) _ from hb').2,Matrix.mul_diagonal,eq,zero_mul]

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

variable [IsAlgClosed k] [IsAlgClosed l]

theorem can_move (hg : model G w D) (hl : model L u (D.image Prod.swap))
    {S : Set (MvPolynomial (Bi n) ℤ)} (hS : ∀ x, x ∈ G ↔ ICv.good S x)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (f : k →+* k) {q : ℕ} (hq : 1 < q) (hf : ∀ z, f z = z ^ q)
    {i j : Index w σ} {y : (M k n)ˣ} (hy : y ∈ G)
    (hn : y ∈ Subgroup.normalizer (torGroup G))
    (hfix : ∀ i j, y.val (σ i) (σ j) ≠ 0 → y.val i j ≠ 0)
    (hr : ∀ b c, y.val b c ≠ 0 → grade w j.val b = grade w i.val c) :
    ∃ g : weyl hg σ f, j = g.val i := by
  obtain ⟨x,hx,_,hm⟩ := dual_match hg hl hy hn
  obtain ⟨A,ha,_⟩ := match_lattice hg hl hx hy hm
  obtain ⟨z,hz,hzn,hfz,haz⟩ := rationalize hg hS hs f hq hf hy hn hfix ha
  let p := indexMap A (degree_iff σ f hfz haz)
  refine ⟨⟨p,show Represents _ _ _ _ p from ⟨z,hz,hzn,hfz,A,haz,fun _ => rfl⟩⟩,?_⟩
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
  apply Subtype.ext
  apply hg.pair_ext
  intro b
  exact (hr b _ (hπ b)).trans (ha i.val b _ (hπ b)).symm

lemma same_action (hg : model G w D)
    {x : (M l n)ˣ} {y : (M k n)ˣ} (hy : y ∈ G)
    (hm : ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
        pairing (w a) (u b) = pairing (w i) (u j))
    {A : Lattice r ≃ₗ[ℤ] Lattice r} (ha : Action w y A) :
    ∀ i j, x.val i j ≠ 0 → A (u j) = u i := by
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
  intro i j hx
  apply hg.pair_ext
  intro a
  exact (ha _ a _ (hπ a)).trans (hm a i _ _ (hπ a) hx)

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

variable [IsAlgClosed k] [IsAlgClosed l]

lemma fixed_coset (hg : model G w D) (hl : model L u (D.image Prod.swap))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    {x : (M l n)ˣ} {y : (M k n)ˣ} (hy : y ∈ G) (hx : x ∈ L)
    (hn : x ∈ Subgroup.normalizer (torGroup L))
    {f : k →+* k} (hf : twistMap σ f y = y)
    (hm : ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
        pairing (w a) (u b) = pairing (w i) (u j))
    {b : (M l n)ˣ} (hb : b ∈ L) (he : b.val = rot τ x.val) :
    ∃ z' : Fin r → lˣ, tor u z' = x.val * tor u 1 * rot τ x.inv := by
  have hg' : model G w ((D.image Prod.swap).image Prod.swap) := by
    simpa only [Finset.image_image,Function.comp_def,Prod.swap_swap,Finset.image_id'] using hg
  have ht : x⁻¹ * b ∈ torGroup L := by
    apply match_tor_of_support hl hg' τ.symm σ.symm _ hy _ hx hb
    · intro j i d c hj hi
      rw [pair_flip (u d),pair_flip (u j)]
      exact hm i j _ _ hi hj
    · intro i j h
      rw [he,rot,Matrix.of_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
      exact h
    · intro i j
      rw [pair_flip (u (τ.symm i)),pair_flip (u i)]
      simpa only [Equiv.apply_symm_apply] using (hp (σ.symm j) (τ.symm i)).symm
    intro i j h
    conv_lhs => rw [←hf,twist_entry]
    exact (map_ne_zero _).mpr h
  have ht' : x*b⁻¹ ∈ torGroup L := by
    have h := (Subgroup.mem_normalizer_iff.mp hn _).mp ((torGroup L).inv_mem ht)
    rwa [show x*(x⁻¹*b)⁻¹*x⁻¹=x*b⁻¹ by group] at h
  have hdiag : T (mats L) (x*b⁻¹).val := ht'
  obtain ⟨a,ha⟩ := hl.diag_of_comm hdiag.1 (fun t => comm_diag hdiag.2 (tor_diag u t))
  have hb' : rot τ x.inv = b.inv := by
    have h : rot τ x.inv * b.val = 1 := by rw [he,←rot_mul,x.inv_val,rot_one]
    calc
      _ = rot τ x.inv * (b.val*b.inv) := by rw [b.val_inv,mul_one]
      _ = b.inv := by rw [←Matrix.mul_assoc,h,one_mul]
  have h1 : tor u (1 : Fin r → lˣ) = 1 := by
    ext i j
    simp [tor,chi,Matrix.diagonal_apply,Matrix.one_apply]
  exact ⟨a, by rw [h1,mul_one,hb',←ha];rfl⟩

variable [CharZero l] {Γ : Type} [Group Γ]

theorem pinned_action (hg : model G w D) (hl : model L u (D.image Prod.swap))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (hp : ∀ γ i j, pairing (w (σ γ i)) (u (τ γ j)) = pairing (w i) (u j))
    (hh : StableDegree w (σ g) h)
    (hs : ∀ γ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ γ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    {y : (M k n)ˣ} (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G))
    {f : k →+* k} (hf : twistMap (σ g) f y = y)
    {A : Lattice r ≃ₗ[ℤ] Lattice r} (ha : Action w y A) :
    ∃ x ∈ L, rot (τ g) x.val = x.val ∧ ∀ i j, x.val i j ≠ 0 → A (u j) = u i := by
  obtain ⟨x,hx,hxn,hm⟩ := dual_match hg hl hy hn
  obtain ⟨b,hb,he⟩ := hs g⁻¹ x hx
  rw [inv_inv] at he
  obtain ⟨s,hs'⟩ := fixed_coset hg hl (hp g) hy hx hxn hf hm hb he
  obtain ⟨c,hc,hrot,ht⟩ := pinned_representative hg hl h hr σ τ g hp hh hs hpin hx hxn hs'
  refine ⟨c,hc,hrot,?_⟩
  intro i j hij
  apply same_action hg hy hm ha i j
  have e : c = (x*c⁻¹)⁻¹*x := by group
  apply Classical.byContradiction
  intro h0
  apply hij
  have hdiag : T (mats L) ((x*c⁻¹)⁻¹).val := (torGroup L).inv_mem ht
  conv_lhs => rw [e,Units.val_mul,diag_eq hdiag.2,Matrix.diagonal_mul,not_ne_iff.mp h0,mul_zero]

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

lemma chi_add (z : Fin r → lˣ) (e a : Lattice r) :
    chi z (e + a) = chi z e * chi z a := by
  simp only [chi,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

lemma chi_sub (z : Fin r → lˣ) (e a : Lattice r) :
    chi z (e - a) = chi z e / chi z a := by
  simp only [chi,Pi.sub_apply,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]

lemma automorphism (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j)) :
    ∃ R : Lattice r ≃ₗ[ℤ] Lattice r,
      (∀ i, R (u i) = u (τ i)) ∧ ∀ e, R e = e ↔ StableDegree w σ e := by
  have hl (i j) : pairing (w (σ.symm i)) (u (τ.symm j)) = pairing (w i) (u j) := by
    simpa only [Equiv.apply_symm_apply] using (hp (σ.symm i) (τ.symm j)).symm
  obtain ⟨R,hR⟩ := lattice_equiv hG hL σ.symm τ.symm hl
  refine ⟨R,?_,?_⟩
  · intro i
    apply hG.pair_ext
    intro j
    rw [hR,←hp (σ.symm j) i,Equiv.apply_symm_apply]
  intro e
  constructor
  · intro h i
    have ha := hR e (σ i)
    rw [h,Equiv.symm_apply_apply] at ha
    exact ha
  intro he
  apply hG.pair_ext
  intro i
  rw [hR]
  simpa only [grade,Equiv.apply_symm_apply] using (he (σ.symm i)).symm

lemma all_characters (f : Lattice r →ₗ[ℤ] Additive lˣ) :
    ∃ s : Fin r → lˣ, ∀ e, Additive.toMul (f e) = chi s e := by
  let b := Pi.basisFun ℤ (Fin r)
  refine ⟨fun i => Additive.toMul (f (b i)),?_⟩
  intro e
  have he : (∑ i, e i • b i) = e := by
    simpa only [b,Pi.basisFun_repr] using b.sum_repr e
  conv_lhs => rw [←he]
  simp only [map_sum,map_smul,toMul_sum,toMul_zsmul,chi]

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

lemma product_conjugate (hl : model L u (D.image Prod.swap))
    {x : (M l n)ˣ} (hx : x ∈ L) (hr : rot τ x.val = x.val)
    {A R : Lattice r ≃ₗ[ℤ] Lattice r} (hu : ∀ i, R (u i) = u (τ i))
    (ha : ∀ i j, x.val i j ≠ 0 → A (u j) = u i)
    {z z' s : Fin r → lˣ}
    (hs : ∀ e, chi z' e * chi s (R e) = chi s e * chi z (A.symm e)) :
    ∃ b : L, tor u z' = b.val.val * tor u z * rot τ b.val.inv := by
  obtain ⟨d,hd,ed⟩ := hl.2.2.2.2.1 s
  let b := d*x
  have hrot : rot τ (tor u s) = Matrix.diagonal (fun i => (chi s (u (τ i))).val) := by
    ext i j
    simp [rot,tor,Matrix.diagonal_apply]
  have he : tor u z' * rot τ b.val = b.val * tor u z := by
    change tor u z' * rot τ (d.val*x.val) = d.val*x.val * tor u z
    rw [ed,rot_mul,hr,hrot]
    ext i j
    rw [tor,tor,tor,Matrix.diagonal_mul,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    by_cases hn : x.val i j = 0
    · simp only [hn,mul_zero,zero_mul]
    have hu' := hs (u i)
    have e : A.symm (u i) = u j := by rw [←ha i j hn,A.symm_apply_apply]
    rw [hu,e] at hu'
    rw [←mul_assoc,←Units.val_mul,hu',Units.val_mul]
    ring
  refine ⟨⟨b,L.mul_mem hd hx⟩,?_⟩
  change tor u z' = b.val * tor u z * rot τ b.inv
  rw [←he,Matrix.mul_assoc,←rot_mul,b.val_inv,rot_one,mul_one]

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

/-- A character trivial on the fixed lattice is a coboundary. We extend
along the difference morphism using divisibility of the dual torus. -/
lemma coboundary [IsAlgClosed l] (R A : Lattice r ≃ₗ[ℤ] Lattice r)
    {z z' : Fin r → lˣ}
    (he : ∀ e, R e = e → chi z' e = chi z (A.symm e)) :
    ∃ s : Fin r → lˣ, ∀ e,
      chi z' e * chi s (R e) = chi s e * chi z (A.symm e) := by
  let d : Lattice r →ₗ[ℤ] Lattice r := LinearMap.id - R.toLinearMap
  let δ : Lattice r →ₗ[ℤ] Additive lˣ := AddMonoidHom.toIntLinearMap
    ⟨⟨fun e => Additive.ofMul (chi z' e / chi z (A.symm e)),by simp [chi]⟩,by
      intro a b
      apply Additive.toMul.injective
      change chi z' (a+b) / chi z (A.symm (a+b)) =
        (chi z' a / chi z (A.symm a)) * (chi z' b / chi z (A.symm b))
      rw [map_add,chi_add,chi_add,div_mul_div_comm]⟩
  have hk : LinearMap.ker d ≤ LinearMap.ker δ := by
    intro x hx
    have hfix := (sub_eq_zero.mp (show x - R x = 0 from hx)).symm
    change Additive.ofMul (chi z' x / chi z (A.symm x)) = 0
    rw [he x hfix,div_self']
    rfl
  letI := TcV.divNat l
  letI : DivisibleBy (Additive lˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  haveI : Module.Injective ℤ (Additive lˣ) := (Module.Baer.of_divisible _).injective
  let ψ := (LinearMap.ker d).liftQ δ hk
  let i := d.range.subtype.comp d.quotKerEquivRange.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp d.quotKerEquivRange.injective
  obtain ⟨φ,hφ⟩ := Module.Injective.out i hi ψ
  obtain ⟨s,hs⟩ := all_characters φ
  refine ⟨s,fun e => ?_⟩
  have hh : φ (d e) = δ e := hφ (Submodule.Quotient.mk e)
  have eq : chi s (e - R e) = chi z' e / chi z (A.symm e) :=
    (hs (d e)).symm.trans (congrArg Additive.toMul hh)
  rw [chi_sub,div_eq_div_iff_mul_eq_mul] at eq
  exact eq.symm

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeLeading
variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a : Lattice r}

variable [IsAlgClosed k] [IsAlgClosed l] [CharZero l] {Γ : Type} [Group Γ]

theorem from_character (hg : model G w D) (hl : model L u (D.image Prod.swap))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (γ : Γ)
    (hp : ∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j))
    (hh : StableDegree w (σ γ) h)
    (hs : ∀ g : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ g⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    {f : k →+* k} {z z' : Fin r → lˣ}
    (he : ∃ g : weyl hg (σ γ) f, ∀ i : Index w (σ γ), chi z' (g.val i).val = chi z i.val) :
    ∃ b : L, tor u z' = b.val.val * tor u z * rot (τ γ) b.val.inv := by
  obtain ⟨g,hg'⟩ := he
  obtain ⟨y,hy,hyn,hfy,A,ha,he⟩ := (show Represents _ _ _ _ g.val from g.property)
  obtain ⟨x,hx,hfix,hxA⟩ := pinned_action hg hl hr σ τ γ hp hh hs hpin hy hyn hfy ha
  obtain ⟨R,hu,hR⟩ := automorphism hg hl (hp γ)
  have hz (e : Lattice r) (hRe : R e = e) : chi z' e = chi z (A.symm e) := by
    have hst := (hR e).mp hRe
    have hst' : StableDegree w (σ γ) (A.symm e) :=
      (degree_iff (σ γ) f hfy ha _).mp (by rw [A.apply_symm_apply];exact hst)
    have hχ := hg' ⟨A.symm e,hst'⟩
    rw [he] at hχ
    change chi z' (A (A.symm e)) = chi z (A.symm e) at hχ
    rwa [A.apply_symm_apply] at hχ
  obtain ⟨s,hc⟩ := coboundary R A hz
  exact product_conjugate hl hx hfix hu hxA hc

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E]

lemma Major.power_nonneg (O : Subring E) (t : E) (ht : t ≠ 0)
    (ht' : t⁻¹ ∉ O) (hto : t ∈ O) {z : ℤ} (hz : t^z ∈ O) : 0 ≤ z := by
  by_contra! h
  have hh := O.mul_mem hz (Major.power_mem O t hto (show 0 ≤ -1 - z by omega))
  rw [←zpow_add₀ ht,show z + (-1-z) = -1 by omega,zpow_neg,zpow_one] at hh
  exact ht' hh

lemma Major.total (O : Subring E) (t : E) (ht : t ≠ 0) (ht' : t⁻¹ ∉ O) (hto : t ∈ O)
    (a b v : I → ℤ) (X : Matrix I I E) (A B : (Matrix I I E)ˣ)
    (hA : ∀ i j, A.val i j ∈ O) (hAi : ∀ i j, A.inv i j ∈ O)
    (hB : ∀ i j, B.val i j ∈ O) (hBi : ∀ i j, B.inv i j ∈ O)
    (hX : X = A.val * Matrix.diagonal (fun i => t ^ a i) * B.val)
    (htri : ∀ i j, v i ≤ v j → X i j = if i = j then t ^ b i else 0) :
    (∑ i, a i) = ∑ i, b i := by
  let sa := ∑ i, a i
  let sb := ∑ i, b i
  have hx : t ^ sb = A.val.det * t ^ sa * B.val.det := by
    unfold sa sb
    rw [←det_triangular t ht b v X htri,hX,Matrix.det_mul,Matrix.det_mul,
      Matrix.det_diagonal,prod_power t ht]
  have he : t ^ (sb-sa) = A.val.det * B.val.det := by
    rw [zpow_sub₀ ht,div_eq_iff (zpow_ne_zero _ ht),hx,mul_right_comm]
  have hi : t ^ (sa-sb) = A.inv.det * B.inv.det := by
    apply mul_left_cancel₀ (zpow_ne_zero (sb-sa) ht)
    rw [←zpow_add₀ ht,show sb-sa+(sa-sb) = 0 by omega,zpow_zero,he,
      mul_mul_mul_comm,←Matrix.det_mul,←Matrix.det_mul,A.val_inv,B.val_inv,
      Matrix.det_one,one_mul]
  have h1 := power_nonneg O t ht ht' hto
    (show t ^ (sb-sa) ∈ O by rw [he]; exact O.mul_mem (det_mem O _ hA) (det_mem O _ hB))
  have h2 := power_nonneg O t ht ht' hto
    (show t ^ (sa-sb) ∈ O by rw [hi]; exact O.mul_mem (det_mem O _ hAi) (det_mem O _ hBi))
  change sa = sb
  omega

theorem dominance (O : Subring E) (t : E) (ht : t ≠ 0) (ht' : t⁻¹ ∉ O) (hto : t ∈ O)
    (a b v : I → ℤ) (X : Matrix I I E) (A B : (Matrix I I E)ˣ)
    (hA : ∀ i j, A.val i j ∈ O) (hAi : ∀ i j, A.inv i j ∈ O)
    (hB : ∀ i j, B.val i j ∈ O) (hBi : ∀ i j, B.inv i j ∈ O)
    (hX : X = A.val * Matrix.diagonal (fun i => t ^ a i) * B.val)
    (htri : ∀ i j, v i ≤ v j → X i j = if i = j then t ^ b i else 0) :
    (∑ i, b i ^ 2) ≤ (∑ i, a i ^ 2) ∧
    ((∑ i, b i ^ 2) = (∑ i, a i ^ 2) → ∃ π : Equiv.Perm I, ∀ i, b i = a (π i)) :=
  majorization a b (majorization_input O t ht ht' hto a b v X A.val B.val hA hB hX htri)
    (Major.total O t ht ht' hto a b v X A B hA hAi hB hBi hX htri)

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E]

theorem cut_minor (O : ValuationSubring E) (t : E)
    (ht : t ≠ 0) (ht' : t⁻¹ ∉ O) (hto : t ∈ O)
    (a b v : I → ℤ) (X : Matrix I I E) (A B : (Matrix I I E)ˣ)
    (hA : ∀ i j, A.val i j ∈ O) (hB : ∀ i j, B.val i j ∈ O)
    (hX : X = A.val * Matrix.diagonal (fun i => t ^ a i) * B.val)
    (htri : ∀ i j, v i ≤ v j → X i j = if i = j then t ^ b i else 0)
    (hperm : ∃ π : Equiv.Perm I, ∀ i, b i = a (π i)) (c : ℤ) :
    ∃ f : ↥(lowSet b c) → I, Function.Injective f ∧ (∀ i, a (f i) ≤ c) ∧
      (A.val.submatrix Subtype.val f).det⁻¹ ∈ O ∧ (A.val.submatrix Subtype.val f).det ≠ 0 := by
  obtain ⟨π,hπ⟩ := hperm
  let r : ↥(lowSet b c) → I := Subtype.val
  let N := ∑ i ∈ lowSet b c, b i
  have hx : t ^ (-N) * (X.transpose.submatrix r r).det = 1 := by
    rw [←Matrix.transpose_submatrix,Matrix.det_transpose]
    have he : (X.submatrix r r).det = t ^ N :=
      Major.principal_det t ht b v X htri (lowSet b c)
    rw [he,←zpow_add₀ ht,neg_add_cancel,zpow_zero]
  rw [hX,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,
    ←Matrix.mul_assoc,Major.minor_expand,Finset.mul_sum] at hx
  by_contra hex
  have hno : (1 : E) ∉ O.nonunits := by rw [O.mem_nonunits_iff,map_one]; exact lt_irrefl _
  apply hno
  rw [←hx]
  refine sum_mem fun f _ => ?_
  rw [←Matrix.transpose_submatrix,Matrix.det_transpose]
  by_cases hf : Function.Injective f
  · obtain ⟨hle,hcut⟩ := Major.cut_weight a b π hπ c f hf
    change N ≤ ∑ i, a (f i) at hle
    rw [Finset.prod_mul_distrib,Major.prod_power t ht,←mul_assoc,
      mul_left_comm (t ^ (-N)),←zpow_add₀ ht]
    have hp : (∏ i, B.val.transpose (r i) (f i)) ∈ O.toSubring :=
      prod_mem fun i _ => hB (f i) (r i)
    by_cases hs : (∑ i, a (f i)) ≤ N
    · have hz : (A.val.submatrix r f).det ∈ O.nonunits := by
        rw [O.mem_nonunits_iff_or]
        by_cases h : (A.val.submatrix r f).det = 0
        · exact Or.inl h
        exact Or.inr fun hi => hex ⟨f,hf,hcut hs,hi,h⟩
      have he : 0 ≤ -N + ∑ i, a (f i) := by omega
      exact Major.small_mul O (O.toSubring.mul_mem hp (Major.power_mem O.toSubring t hto he)) hz
    · have he : 0 < -N + ∑ i, a (f i) := by omega
      have hm := Major.small_mul O hp (Major.power_small O t ht ht' hto he)
      have hd : (A.val.submatrix r f).det ∈ O.toSubring :=
        Major.det_mem O.toSubring _ (fun i j => hA (r i) (f j))
      rw [mul_comm]
      exact Major.small_mul O hd hm
  · have hz : (A.val.submatrix r f).det = 0 := by
      by_contra hn
      apply hf
      intro i j he
      by_contra hij
      apply hn
      apply Matrix.det_zero_of_column_eq hij
      exact fun k => congrArg (fun x => A.val (r k) x) he
    rw [hz,mul_zero,mul_zero]
    exact O.nonunits.zero_mem

end SatakeData
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WY

variable {K B E : Type} [Field K] [Field B] [Field E] {n : ℕ}

/-- Both a compact matrix and its inverse have entries in the image of the
power series ring. Lift them together so that inversion is respected. -/
lemma lift_compact (P : PlaceData K E n) (W : PowerSeries K →+* E)
    (hi : Function.Injective W) (hO : P.A ⊓ P.O = W.range)
    {x : P.H} (hx : x ∈ P.C) :
    ∃ Y : (M (PowerSeries K) n)ˣ, ICv.mp W Y = x.val ∧ ICv.good P.S Y := by
  have hz := (P.compact_mem x).mp hx
  obtain ⟨hg,ha,_⟩ := (P.local_mem _).mp x.property
  have hb := ((P.local_mem _).mp (P.H.inv_mem x.property)).2.1
  have hv (i j) : ∃ z : PowerSeries K, W z = x.val.val i j := by
    change x.val.val i j ∈ W.range
    rw [←hO]
    exact ⟨ha i j,(hz i j).1⟩
  have hinv (i j) : ∃ z : PowerSeries K, W z = x.val.inv i j := by
    change x.val.inv i j ∈ W.range
    rw [←hO]
    exact ⟨hb i j,(hz i j).2⟩
  choose a ea using hv
  choose b eb using hinv
  let A : M (PowerSeries K) n := Matrix.of a
  let B' : M (PowerSeries K) n := Matrix.of b
  let r : M (PowerSeries K) n →+* M E n := W.mapMatrix
  have er : Function.Injective r := fun _ _ h =>
    Matrix.ext fun i j => hi (congrArg (fun m : M E n => m i j) h)
  have hA : r A = x.val.val := Matrix.ext ea
  have hB : r B' = x.val.inv := Matrix.ext eb
  have ab : A * B' = 1 := er (by rw [map_mul,hA,hB,x.val.val_inv,map_one])
  have ba : B' * A = 1 := er (by rw [map_mul,hB,hA,x.val.inv_val,map_one])
  let Y : (M (PowerSeries K) n)ˣ := ⟨A,B',ab,ba⟩
  have hy : ICv.mp W Y = x.val := Units.ext hA
  refine ⟨Y,hy,(reflect_good W hi Y).mp ?_⟩
  rwa [hy]

lemma reduce_nonzero (P : PlaceData K E n) (W : PowerSeries K →+* E)
    (hi : Function.Injective W) (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range) (φ : PowerSeries K →+* B) (d : PowerSeries K)
    (hu : (W d)⁻¹ ∈ P.O) (hne : W d ≠ 0) : φ d ≠ 0 := by
  have ha : (W d)⁻¹ ∈ P.A := by
    rw [hA]
    exact (Subfield.closure (Set.range W)).inv_mem (Subfield.subset_closure ⟨d,rfl⟩)
  have hm : (W d)⁻¹ ∈ W.range := by rw [←hO]; exact ⟨ha,hu⟩
  obtain ⟨c,hc⟩ := hm
  have he : d * c = 1 := hi (by rw [map_mul,hc,mul_inv_cancel₀ hne,map_one])
  intro hz
  have h := congrArg φ he
  rw [map_mul,hz,zero_mul,map_one] at h
  exact zero_ne_one h

theorem reduce_compact (P : PlaceData K E n) (α : K →+* B) (f : B →+* B)
    (hc : ∀ z, f (α z) = α (P.f z)) (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range) {x : P.H} (hx : x ∈ P.C) :
    ∃ X : (M B n)ˣ, ICv.good P.S X ∧ twistMap P.σ f X = X ∧
      ∀ (s : Finset (Fin n)) (j : ↥s → Fin n),
        (x.val.val.submatrix Subtype.val j).det⁻¹ ∈ P.O →
        (x.val.val.submatrix Subtype.val j).det ≠ 0 →
        (X.val.submatrix Subtype.val j).det ≠ 0 := by
  obtain ⟨Y,hy,hg⟩ := lift_compact P W hi hO hx
  let φ := α.comp PowerSeries.constantCoeff
  have hfix := ((P.local_mem _).mp x.property).2.2
  refine ⟨ICv.mp φ Y,ICv.go φ hg,?_,?_⟩
  · apply Units.ext
    ext i j
    have hs : PowerSeries.map P.f (Y.val (P.σ.symm i) (P.σ.symm j)) = Y.val i j := by
      apply hi
      rw [←hwg]
      change (twistMap P.σ P.g (ICv.mp W Y)).val i j = (ICv.mp W Y).val i j
      rw [hy,hfix]
    have hz := congrArg (PowerSeries.coeff 0) hs
    rw [PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz
    change f (α (PowerSeries.constantCoeff (Y.val (P.σ.symm i) (P.σ.symm j)))) =
      α (PowerSeries.constantCoeff (Y.val i j))
    rw [hc,hz]
  · intro s j hu hn
    have hv : Y.val.map W = x.val.val := congrArg Units.val hy
    let d := (Y.val.submatrix Subtype.val j).det
    have he : W d = (x.val.val.submatrix Subtype.val j).det := by
      unfold d
      rw [RingHom.map_det_submatrix,hv]
    have hne := reduce_nonzero P W hi hA hO φ d (by rwa [he]) (by rwa [he])
    unfold d at hne
    rw [RingHom.map_det_submatrix] at hne
    exact hne

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WY

variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}

def energy (w : Fin n → Lattice r) (e : Lattice r) : ℕ :=
  (∑ i, grade w e i ^ 2).toNat

theorem compact_bound (P : PlaceData K E n) (α : K →+* B) (f : B →+* B)
    (hc : ∀ z, f (α z) = α (P.f z)) (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    {r : ℕ} {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} [IsAlgClosed B] (hG : model G w D)
    (hS : ∀ x, x ∈ G ↔ ICv.good P.S x) {h e a : Lattice r}
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (he : StableDegree w P.σ e) (ha : StableDegree w P.σ a)
    (t : E) (ht : t ≠ 0) (ht' : t⁻¹ ∉ P.O) (hto : t ∈ P.O)
    (x : P.H) {y z : P.H} (hy : y ∈ P.C) (hz : z ∈ P.C)
    (hx : x.val.val = y.val.val * Matrix.diagonal (fun i => t ^ grade w e i) * z.val.val)
    (htri : ∀ i j, grade w h i ≤ grade w h j →
      x.val.val i j = if i = j then t ^ grade w a i else 0) :
    energy w a < energy w e ∨
      ∃ z ∈ G, z ∈ Subgroup.normalizer (torGroup G) ∧
        (∀ i j, z.val (P.σ i) (P.σ j) ≠ 0 → z.val i j ≠ 0) ∧
        ∀ i j, z.val i j ≠ 0 → grade w a i = grade w e j := by
  have hy' := (P.compact_mem y).mp hy
  have hz' := (P.compact_mem z).mp hz
  obtain ⟨hle,hperm⟩ := dominance P.O t ht ht' hto (grade w e) (grade w a) (grade w h)
    x.val.val y.val z.val (fun i j => (hy' i j).1) (fun i j => (hy' i j).2)
    (fun i j => (hz' i j).1) (fun i j => (hz' i j).2) hx htri
  rcases lt_or_eq_of_le hle with hlt | heq
  · left
    have hn : 0 ≤ ∑ i, grade w a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold energy
    omega
  right
  have hp := hperm heq
  obtain ⟨Y,hY,hfY,hmY⟩ := reduce_compact P α f hc W hwg hi hA hO hy
  refine witness hG hr hf he ha ((hS Y).mpr hY) f hfY hp ?_
  have mem (u : E) : u ∈ P.O ↔ u ∈ O := by
    change u ∈ P.O ↔ u ∈ O.toSubring
    rw [ho]
  intro c
  obtain ⟨j,_,hj,hu,hn⟩ := cut_minor O t ht (fun h => ht' ((mem _).mpr h))
    ((mem _).mp hto) (grade w e) (grade w a) (grade w h) x.val.val y.val z.val
    (fun i j => (mem _).mp (hy' i j).1) (fun i j => (mem _).mp (hz' i j).1)
    hx htri hp c
  exact ⟨j,hj,hmY _ j ((mem _).mpr hu) hn⟩

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WY SatakeCount DoubleCoset

variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}

theorem triangle (P : PlaceData K E n) (α : K →+* B) (f : B →+* B)
    (hc : ∀ z, f (α z) = α (P.f z)) (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} [IsAlgClosed B] (hG : model G w D)
    (hS : ∀ x, x ∈ G ↔ ICv.good P.S x) {h : Lattice r}
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    {l : Type} [Field l] [IsAlgClosed l] {L : Subgroup (M l n)ˣ} {u : Fin n → Lattice r}
    (hL : model L u (D.image Prod.swap)) {q : ℕ} (hq : 1 < q) (hpw : ∀ z, f z = z ^ q)
    (hd : P.Diagonals w) (t : P.Fˣ) (ht : Digits P.F P.O t q)
    (ht' : t.inv.val ∉ P.O) (hcvr : P.Cover w h t)
    (C : Chart.Coordinates P.C (stages P.H (grade w h) 1) (P.torEl hd t))
    (i : Index w P.σ) (R : Finset P.H) (hR : RepData P.C (P.torEl hd t i) R) :
    let idx := fun x : P.H => C.idx (cls P.C x)
    (∀ x ∈ R, energy w (idx x).val < energy w i.val ∨
      ∃ g : weyl hG P.σ f, idx x = g.val i) ∧ ∃ x ∈ R, idx x = i := by
  dsimp only
  constructor
  · intro x hx
    let j := C.idx (cls P.C x)
    obtain ⟨a,ha,he,_⟩ := C.repr (cls P.C x)
    have hdc : P.torEl hd t j * a ∈ doubleCoset (P.torEl hd t i) P.C P.C := by
      have hb : trial P.C (P.torEl hd t i) 1 x := by
        rw [trial,one_mul]
        exact hR.1 x hx
      have he' := trial_invar P.C (P.torEl hd t i) 1 x (P.torEl hd t j * a)
        (QuotientGroup.eq.mp he.symm) hb
      rwa [trial,one_mul] at he'
    obtain ⟨y,hy,z,hz,hyz⟩ := mem_doubleCoset.mp hdc
    let b := P.torEl hd t j * a
    have hshape : TopShape w h t.val.val b j.val := by
      apply (shape_iff (P.torEl_val hd t j)).mpr
      unfold b
      rw [inv_mul_cancel_left]
      exact ha
    have hdiag : (P.torEl hd t i).val.val =
        Matrix.diagonal (fun m => t.val.val ^ grade w i.val m) := by
      change Matrix.diagonal (fun m => (upUnit P.F t ^ grade w i.val m).val) = _
      apply congrArg Matrix.diagonal
      funext m
      rw [element_exp,element_pow]
    have hmat : b.val.val =
        y.val.val * Matrix.diagonal (fun m => t.val.val ^ grade w i.val m) * z.val.val := by
      unfold b
      rw [hyz]
      change y.val.val * (P.torEl hd t i).val.val * z.val.val = _
      rw [hdiag]
    have ht0 : t.val.val ≠ 0 := (map_ne_zero P.F.subtype).mpr t.ne_zero
    have ht1 : t.val.val⁻¹ ∉ P.O := by
      have hi' : (t⁻¹).val.val = t.val.val⁻¹ := by rw [Units.val_inv_eq_inv_val] <;> rfl
      rw [←hi']
      exact ht'
    rcases compact_bound P α f hc W hwg hi hA hO O ho hG hS hr hf i.property j.property
        t.val.val ht0 ht1 ht.ht b hy hz hmat hshape with hlt | ⟨g,hg,hn,hg',heq⟩
    · exact Or.inl hlt
    · exact Or.inr (can_move hG hL hS hs f hq hpw (i := i) (j := j) hg hn hg' heq)
  · obtain ⟨x,hx,_⟩ := hR.2 _ (mem_doubleCoset_self P.C P.C (P.torEl hd t i))
    have he : cls P.C x.val = cls P.C (P.torEl hd t i) := QuotientGroup.eq.mpr hx
    refine ⟨x.val,x.property,?_⟩
    have h1 : (1 : P.H) ∈ stages P.H (grade w h) 1 :=
      (level_one (E := E) (grade w h) (by decide : (0:ℤ)<1)).1
    have hidx := ((P.chart hd hG ht ht' hcvr).read C (i := i) h1).1
    rw [mul_one] at hidx
    rw [he]
    exact hidx

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData
variable {I : Type}

/-- Average the triangular relations over the finite group. The terms of
maximal energy then have a single common orbit sum and a positive total weight. -/
theorem orbit_sums (X : Type) (W : Subgroup (Equiv.Perm I)) [Fintype W]
    (u v : I → ℂ) (E : I → ℕ)
    (h : ∀ i, ∃ (R : Finset X) (idx : X → I) (p : I → ℝ),
      (∀ j, 0 < p j) ∧
      (∀ g : W, (∑ x ∈ R, (p (idx x) : ℂ) * u (g.val (idx x))) =
        ∑ x ∈ R, (p (idx x) : ℂ) * v (g.val (idx x))) ∧
      (∀ x ∈ R, E (idx x) < E i ∨ ∃ g : W, idx x = g.val i) ∧
      ∃ x ∈ R, idx x = i) :
    ∀ i, (∑ g : W, u (g.val i)) = ∑ g : W, v (g.val i) := by
  let d (i : I) := ∑ g : W, (u (g.val i) - v (g.val i))
  have shift (i : I) (σ : W) : d (σ.val i) = d i :=
    Equiv.sum_comp (Equiv.mulRight σ) (fun g : W => u (g.val i) - v (g.val i))
  have aux (m : ℕ) : ∀ i : I, E i = m → d i = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      obtain ⟨R,idx,p,hp,he,hidx,x₀,hx₀,he₀⟩ := h i
      have hv : (∑ x ∈ R, (p (idx x) : ℂ) * d (idx x)) = 0 := by
        unfold d
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun g _ => ?_
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib,he g,sub_self]
      let T := R.filter (fun x => m ≤ E (idx x))
      have hp' : 0 < ∑ x ∈ T, p (idx x) := by
        refine Finset.sum_pos (fun x _ => hp (idx x)) ⟨x₀,Finset.mem_filter.mpr ⟨hx₀,?_⟩⟩
        exact ((congrArg E he₀).trans hi).ge
      have hm : ((∑ x ∈ T, p (idx x) : ℝ) : ℂ) * d i = 0 := by
        rw [Complex.ofReal_sum,Finset.sum_mul]
        unfold T
        rw [Finset.sum_filter]
        refine Eq.trans (Finset.sum_congr rfl ?_) hv
        intro x hx
        by_cases hx' : m ≤ E (idx x)
        · rw [ite_eq_left hx']
          obtain ⟨σ,hσ⟩ := (hidx x hx).resolve_left (fun hl => hx'.not_gt (hl.trans_eq hi))
          rw [hσ,shift]
        · rw [ite_eq_right hx',ih (E (idx x)) (lt_of_not_ge hx') (idx x) rfl,mul_zero]
      exact (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr hp'.ne')
  intro i
  have hz := aux (E i) i rfl
  unfold d at hz
  rwa [Finset.sum_sub_distrib,sub_eq_zero] at hz

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {W I : Type} [Fintype W]

/-- Translating an identity at a test point and subtracting a scalar
multiple of the original identity eliminates one unwanted character. -/
lemma char_selector (op : I → I → I) (u v : W → I → ℂ)
    (hu : ∀ g i j, u g (op i j) = u g i * u g j)
    (hv : ∀ g i j, v g (op i j) = v g i * v g j)
    (hs : ∀ i, (∑ g, u g i) = ∑ g, v g i) (t : I → ℂ)
    (S : Finset (I → ℂ)) (ht : t ∉ S) :
    ∃ A : (I → ℂ) → ℂ, A t ≠ 0 ∧ (∀ χ ∈ S, A χ = 0) ∧
      ∀ i, (∑ g, A (u g) * u g i) = ∑ g, A (v g) * v g i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,one_ne_zero,fun _ h => False.elim (Finset.notMem_empty _ h),
      fun i => by simp only [one_mul]; exact hs i⟩
  | @insert χ S _ ih =>
    have hne : t ≠ χ := fun e => ht (Finset.mem_insert.mpr (Or.inl e))
    obtain ⟨i,hi⟩ : ∃ i, t i ≠ χ i := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨A,ha,hz,he⟩ := ih (fun h => ht (Finset.mem_insert_of_mem h))
    let B := fun ψ : I → ℂ => (ψ i - χ i) * A ψ
    refine ⟨B,mul_ne_zero (sub_ne_zero.mpr hi) ha,?_,?_⟩
    · intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl | hψ
      · unfold B
        rw [sub_self,zero_mul]
      · unfold B
        rw [hz ψ hψ,mul_zero]
    intro j
    have aux (r : W → I → ℂ) (hr : ∀ g i j, r g (op i j) = r g i * r g j) :
        (∑ g, B (r g) * r g j) =
        (∑ g, A (r g) * r g (op i j)) - χ i * (∑ g, A (r g) * r g j) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      unfold B
      rw [hr]
      ring
    rw [aux u hu,aux v hv,he,he]

theorem separate_chars (op : I → I → I) (u v : W → I → ℂ)
    (hu : ∀ g i j, u g (op i j) = u g i * u g j)
    (hv : ∀ g i j, v g (op i j) = v g i * v g j)
    (hs : ∀ i, (∑ g, u g i) = ∑ g, v g i) (hne : ∀ g i, u g i ≠ 0)
    (g : W) : ∃ g' : W, u g = v g' := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i, u g i ≠ v g i := by
    by_contra! he
    exact h g (funext he)
  let S := (Finset.univ.image u ∪ Finset.univ.image v).erase (u g)
  obtain ⟨A,ha,hz,he⟩ := char_selector op u v hu hv hs (u g) S (Finset.notMem_erase _ _)
  have hzero : (∑ j, A (v j) * v j i) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : v j ∈ S := Finset.mem_erase.mpr ⟨(h j).symm,
      Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem v (Finset.mem_univ j)))⟩
    rw [hz _ hj,zero_mul]
  let T := Finset.univ.filter (fun j => u j = u g)
  have hT : 0 < T.card := Finset.card_pos.mpr
    ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hsum : (∑ j, A (u j) * u j i) = (T.card : ℂ) * (A (u g) * u g i) := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : u j = u g
    · rw [ite_eq_left hj,hj]
    have hj' : u j ∈ S := Finset.mem_erase.mpr ⟨hj,
      Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem u (Finset.mem_univ j)))⟩
    rw [ite_eq_right hj,hz _ hj',zero_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hT.ne') (mul_ne_zero ha (hne g i))
    (hsum.symm.trans ((he i).trans hzero))

end SatakeData
end
end

section
noncomputable section
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WY
variable {k l : Type} [Field k] [Infinite k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma select_character (hG : model G w D) (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    [Fintype (weyl hG σ f)] (ι : l ≃+* ℂ) (z z' : Fin r → lˣ)
    (he : ∀ i : Index w σ, (∑ g : weyl hG σ f, ι (chi z (g.val i).val).val) =
      ∑ g : weyl hG σ f, ι (chi z' (g.val i).val).val) :
    ∃ g : weyl hG σ f, ∀ i : Index w σ, chi z' (g.val i).val = chi z i.val := by
  let op (i j : Index w σ) : Index w σ :=
    ⟨i.val + j.val,fun x => by
      unfold grade
      rw [pair_right_add,pair_right_add]
      exact congrArg₂ (· + ·) (i.property x) (j.property x)⟩
  let U (y : Fin r → lˣ) (g : weyl hG σ f) (i : Index w σ) :=
    ι (chi y (g.val i).val).val
  have hm (y : Fin r → lˣ) (g : weyl hG σ f) (i j : Index w σ) :
      U y g (op i j) = U y g i * U y g j := by
    obtain ⟨_,_,_,_,A,_,ha⟩ := (show Represents G w σ f g.val from g.property)
    unfold U
    rw [ha,ha,ha,show (op i j).val = i.val + j.val from rfl,
      map_add,chi_add,Units.val_mul,map_mul]
  have hn (g : weyl hG σ f) (i : Index w σ) : U z g i ≠ 0 := by
    intro hh
    exact (chi z (g.val i).val).ne_zero (ι.injective (hh.trans (map_zero ι).symm))
  obtain ⟨g,hg⟩ := separate_chars op (U z) (U z') (hm z) (hm z') he hn 1
  refine ⟨g,fun i => Units.ext (ι.injective ?_)⟩
  exact (congrFun hg i).symm

end SatakeData.Reverse
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount Reverse
variable {K B E k : Type} [Field K] [Field B] [Field E] [Field k] [IsAlgClosed B]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ}

def scale (q : ℕ) (D : Finset (Lattice r × Lattice r)) (h : Lattice r)
    {σ : Equiv.Perm (Fin n)} (i : Index w σ) : ℝ :=
  (Real.sqrt (q : ℝ)) ^ (-rootSum D h i.val)

lemma scale_pos (hq : 0 < q) {σ : Equiv.Perm (Fin n)} (i : Index w σ) :
    0 < scale q D h i := zpow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)) _

namespace PlaceData
variable (L : PlaceData K E n) {t l : L.Fˣ} {y : L.H} {A : Lattice r ≃ₗ[ℤ] Lattice r}
    {s : ℤ → ℤ → ℤ}

theorem moved_aux (hG : model G w D) (hS : ∀ g, g ∈ G ↔ ICv.good L.S g) (j : B →+* E)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w L.σ h)
    (hF : L.AllFrames w D)
    (ht : Digits L.F L.O t q) (ht' : t.inv.val ∉ L.O) (hc : L.Cover w h t)
    (hl : IntUnit L.O l) (hq : 0 < q) (hs : WeightScale L.F L.O t l q s)
    (hs' : ∀ c b, b ≠ 0 → s (-c) (-b) = s c b + c)
    (ha : ∀ e, StableDegree w L.σ (A e) ↔ StableDegree w L.σ e)
    (hy : ∀ e i j, y.val.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e)
    (perm : ↥D ≃ ↥D) (hp : ∀ d e, pairing (perm d).val.1 (A e) = pairing d.val.1 e)
    (hd : L.Diagonals w)
    (C : Chart.Coordinates L.C (stages L.H (grade w h) 1) (L.torEl hd t))
    (ι : k ≃+* ℂ) {z : Fin r → kˣ} {φ : L.H → ℂ}
    (hφ : L.normSection w h t φ (weight ι q D h z))
    {b : L.H} {R : Finset L.H} (hR : RepData L.C b R) :
    ∑ x ∈ R, (scale q D h (C.idx (cls L.C x)) : ℂ) *
       ι (chi z (A (C.idx (cls L.C x)).val)).val = ∑ x ∈ R, φ x := by
  classical
  have chart := L.chart hd hG ht ht' hc
  let B' := indexMap A ha
  let v := fun i : Index w L.σ => (scale q D h i : ℂ) * ι (chi z (A i.val)).val
  have hv : Chart.Evaluates L.C (stages L.H (grade w h) 1) (L.torEl hd t)
      (fun x => v (C.idx (cls L.C x))) v := by
    intro i u hu a ha
    have e : cls L.C (L.torEl hd t i * u) = cls L.C (L.torEl hd t i * u * a) :=
      QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left])
    change v (C.idx (cls L.C (L.torEl hd t i * u * a))) = v i
    rw [←e,(chart.read C hu).1]
  apply Chart.sum_eq C hv (L.normalize hd hφ) B' R
  intro i
  let a : Index w L.σ := ⟨h,hf⟩
  have hj := L.jac hG hS j hr hf hF hd hq hs i a hr
  have hj' := L.jac hG hS j hr hf hF hd hq hs (B' i) (B' a) (regular_image h hr A perm hp)
  have h1 : (1 : L.H) ∈ stages L.H (grade w h) 1 := (level_one _ (by decide : (0:ℤ)<1)).1
  have h0 := chart.orbital_count C hR i (L.shifted_mem hd hl i a) h1 hj
  have h0' := chart.orbital_count C hR (B' i) (L.shifted_mem hd hl (B' i) (B' a)) h1 hj'
  obtain ⟨hn,hn'⟩ := L.torEl_reflect hd ha hy t
  have he := chart.orbit_card hn hn' (L.shifted_action hd ha hy t l i a)
    (L.shifted_comm hd t l i a) (L.shifted_comm hd t l (B' i) (B' a)) b
  have hm := h0.card.symm.trans ((congrArg Nat.cast he).trans h0'.card)
  change _ * ((scale q D h i : ℂ) * ι (chi z (A i.val)).val) =
    _ * weight ι q D h z (A i.val)
  rw [scale,Complex.ofReal_zpow,mul_comm _ (ι (chi z (A i.val)).val),weight_chi]
  exact normalized_mass hq (hG.double_discSum h i.val hr A perm hp s hs') hm _

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    [IsAlgClosed B] [IsAlgClosed K] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}

open Reverse
namespace PlaceData
variable (P : PlaceData K E n) {t : P.Fˣ}

theorem moved (p : ℕ) [Fact p.Prime] [CharP B p] [CharP P.F p]
    (hG : model G w D) (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (ht : Digits P.F P.O t q) (ht' : t.inv.val ∉ P.O)
    (hu : ∀ x : P.F, x.val ∈ P.O → x.val = 0 ∨ x.val⁻¹ ∉ P.O →
      ∃ y : P.F, y.val ∈ P.O ∧ x = t.val*y)
    (dec : ∀ x : P.F, x ≠ 0 → ∃ i : ℤ, ∃ v : P.Fˣ, IntUnit P.O v ∧ x = t.val^i * v.val)
    (hc : P.Cover w h t) 
    (hd : P.Diagonals w)
    (C : Chart.Coordinates P.C (stages P.H (grade w h) 1) (P.torEl hd t))
    (ι : k ≃+* ℂ) {z : Fin r → kˣ} {φ : P.H → ℂ}
    (hφ : P.normSection w h t φ (weight ι q D h z))
    {b : P.H} {R : Finset P.H} (hR : RepData P.C b R)
    (g : weyl hG P.σ f) :
    ∑ x ∈ R, (scale q D h (C.idx (cls P.C x)) : ℂ) *
       ι (chi z (g.val (C.idx (cls P.C x))).val).val = ∑ x ∈ R, φ x := by
  obtain ⟨y,hy,hyn,hyt,A,hA,he⟩ := (show Represents _ _ _ _ g.val from g.property)
  have hfA := degree_iff P.σ f hyt hA
  obtain ⟨perm,hp'⟩ := hG.root_permutation hy hyn hA
  let Y : P.H := ⟨ICv.mp j y,P.lift_y hS α j hj f hq hpw hf' hy hyt⟩
  have hY (e i k) (hn : Y.val.val i k ≠ 0) : pairing (w i) (A e) = pairing (w k) e :=
    hA e i k (fun hz => hn (by change j (y.val i k) = 0;rw [hz,map_zero]))
  obtain ⟨l,hl,hi⟩ := ht.perturb ht' p hu
  have hpos : 0 < q := by omega
  obtain ⟨s,hs,hs'⟩ := ht.factor hpos ht' dec l hl hi
  have hF : P.AllFrames w D := by
    intro b hb
    rw [hj]
    exact hG.fixed_frames p hS α j b P.σ hb hsG P.f f hq hf' hpw
  simp_rw [he]
  exact P.moved_aux hG hS j hr hf hF ht ht' hc hl hpos hs hs' hfA
    (y:=Y) hY perm hp' hd C ι hφ hR

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    [IsAlgClosed B] [IsAlgClosed K] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}

open Reverse
namespace PlaceData
variable (P : PlaceData K E n) {t : P.Fˣ}

theorem match_orbit (p : ℕ) [Fact p.Prime] [CharP B p] [CharP P.F p]
    (hG : model G w D) (hL : model L u (D.image Prod.swap)) (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w P.σ h)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (P.σ i) (P.σ j) = x.val i j)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (ht : Digits P.F P.O t q) (ht' : t.inv.val ∉ P.O)
    (hu : ∀ x : P.F, x.val ∈ P.O → x.val = 0 ∨ x.val⁻¹ ∉ P.O →
      ∃ y : P.F, y.val ∈ P.O ∧ x = t.val*y)
    (dec : ∀ x : P.F, x ≠ 0 → ∃ i : ℤ, ∃ v : P.Fˣ, IntUnit P.O v ∧ x = t.val^i * v.val)
    (hc : P.Cover w h t) 
    (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z)) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (hO : P.A ⊓ P.O = W.range)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (ι : k ≃+* ℂ) {z z' : Fin r → kˣ} {φ ψ : P.H → ℂ}
    (hφ : P.normSection w h t φ (weight ι q D h z))
    (hψ : P.normSection w h t ψ (weight ι q D h z'))
    (he : ∀ b : P.H, (∃ R, RepData P.C b R) ∧ ∀ R, RepData P.C b R →
      (∑ x ∈ R, φ x) = ∑ x ∈ R, ψ x) :
    ∃ g : weyl hG P.σ f, ∀ i : Index w P.σ, chi z' (g.val i).val = chi z i.val := by
  classical
  letI := weyl_finite hG P.σ f
  letI := Fintype.ofFinite (weyl hG P.σ f)
  apply select_character hG P.σ f ι z z'
  let hd := P.diagonals hG hS j
  obtain ⟨C⟩ := (P.chart hd hG ht ht' hc).coordinates
  refine orbit_sums P.H (weyl hG P.σ f)
    (fun i => ι (chi z i.val).val) (fun i => ι (chi z' i.val).val)
    (fun i => energy w i.val) ?_
  intro i
  obtain ⟨R,hR⟩ := (he (P.torEl hd t i)).1
  have hα (x) : f (α x) = α (P.f x) := by rw [hpw,hf',map_pow]
  refine ⟨R,fun x => C.idx (cls P.C x),scale q D h,
    fun i => scale_pos (show 0 < q by omega) i,?_,
    triangle P α f hα W hwg hi hA hO O ho hG hS hr hf hsG hL hq hpw hd t ht ht' hc C i R hR⟩
  intro g
  have h1 := P.moved p hG hS hr hf hsG α j hj f hq hpw hf' ht ht' hu dec hc hd C ι hφ hR g
  have h2 := P.moved p hG hS hr hf hsG α j hj f hq hpw hf' ht ht' hu dec hc hd C ι hψ hR g
  exact h1.trans (((he _).2 R hR).trans h2.symm)

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    [IsAlgClosed B] [IsAlgClosed K] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}
    {S : Set (MvPolynomial (Bi n) ℤ)}

theorem supplied_injective (p : ℕ) [Fact p.Prime] [CharP B p] [CharP E p]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (γ : Γ)
    (hp : ∀ δ i j, pairing (w (σ δ i)) (u (τ δ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ γ i) = grade w h i)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ γ i) (σ γ j) = x.val i j)
    (hsL : ∀ δ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ δ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    (α : K →+* B) (j : B →+* E)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q)
    (f' : K →+* K) (hf' : ∀ z, f' z = z^q)
    (W : PowerSeries K →+* E) (g : E →+* E)
    (hW : ∀ a, W (PowerSeries.C a) = j (α a))
    (hwg : ∀ z, g (W z) = W (PowerSeries.map f' z)) (hi : Function.Injective W)
    (F : Subfield E) (O : Subring E) (O' : ValuationSubring E) (hOO : O = O'.toSubring)
    (hF : ∀ x : E, x ∈ F ↔ x ∈ Subfield.closure (Set.range W) ∧ g x = x)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O = W.range)
    (H : Subgroup (M E n)ˣ) (C : Subgroup H)
    (hx : LocalCriterion S H (σ γ) g W) (hC : IsCompactGroup C O)
    (t : Fˣ) (ht : Digits F O t q) (hu : HasParameter F O t)
    (dec : ∀ x : F, x ≠ 0 → ∃ i : ℤ, ∃ v : Fˣ, IntUnit O v ∧ x = t.val^i * v.val)
    (hc : ∀ x : H, ∃ (b : H) (e : Lattice r), TopShape w h t.val.val b e ∧ ∃ k ∈ C, x = b*k)
    (ι : k ≃+* ℂ) {z z' : Fin r → kˣ} {φ ψ : H → ℂ}
    (hφ : ∀ x e, TopShape w h t.val.val x e → ∀ a ∈ C, φ (x*a) = weight ι q D h z e)
    (hψ : ∀ x e, TopShape w h t.val.val x e → ∀ a ∈ C, ψ (x*a) = weight ι q D h z' e)
    (he : ∀ b : H, (∃ R, RepData C b R) ∧ ∀ R, RepData C b R →
      (∑ x ∈ R, φ x) = ∑ x ∈ R, ψ x) :
    ∃ b : L, tor u z' = b.val.val * tor u z * rot (τ γ) b.val.inv := by
  letI := j.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE j S G hS
  obtain ⟨hmin,hmax⟩ := lang_ring W (j.comp α) g f' q hq hf' hW hwg hi
  have cst : ∀ c, g (j.comp α c) = (j.comp α) (f' c) := by
    intro c
    rw [RingHom.comp_apply,←hW,hwg,PowerSeries.map_C,hW];rfl
  let P : PlaceData K E n :=
    { ρ := j.comp α, f := f', g := g, σ := σ γ, const := cst
      A := (Subfield.closure (Set.range W)).toSubring, O := O, F := F
      fixed := hF, fieldLang := hmax, ringLang := hO.symm ▸ hmin
      S := S, Q := Q, good := hQ
      stable := fun x he => (hQ _).mpr (twist_good S hS j (σ γ) hsG g x ((hQ _).mp he))
      H := H, C := C, local_mem := hx, compact_mem := hC }
  letI : CharP P.F p := ⟨fun a => by
    rw [←CharP.cast_eq_zero_iff E p a,←map_natCast P.F.subtype a,
      map_eq_zero_iff P.F.subtype P.F.subtype.injective]⟩
  apply Reverse.from_character hG hL hr σ τ γ hp hf hsL hpin (f:=f)
  exact P.match_orbit p hG hL hS hr hf hsG α j rfl f hq hpw hf' (t:=t)
    ht (parameter_inv hu) (fun x ho he => (hu x).mp ⟨ho,he⟩) dec hc W hwg hi rfl hO O' hOO ι
    (z:=z) (z':=z') (φ:=φ) (ψ:=ψ) hφ hψ he

end SatakeData
end
end


open SatakeData SatakeData.Frozen
set_option maxHeartbeats 3600000 in
theorem Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (g: V.decompositionSubgroup F) (H: Subgroup (M E)ˣ) (K: Subgroup H) (t: E)
      (z z': J → kˣ) (φ ψ: H → ℂ),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let upper := fun (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x: V, V.valuation ((g⁻¹).val x.val - x.val ^ q) < 1) →
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    t∈base → t ≠ 0 → (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) →
    (∀ x: H, ∃ b e, upper b e ∧ ∃ a∈K, x=b*a) →
    norm z φ → norm z' ψ →
    (∀ b: H, (∃ R, reps b R) ∧ ∀ R, reps b R → (∑ y∈R, φ y)=(∑ y∈R, ψ y)) →
    ∃ a: L, T u z' = a.val.val * T u z * act g.val a.val.inv) := by
  classical
  intro p n r hp F k iF hc ik hak ι v hv hvf
    I J X M pair ev T Z coord pin model B Γ q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hG hMG hML hreg hopen hfix hdual hpL hpG hvv hi
    g H K t z z' φ ψ base upper norm reps
    hFrob hH hK hbase ht hpi iw hφ hψ htwist
  have hs (γ : Γ) := (hdual γ).2.1
  obtain ⟨m,α,W,θ,card,hcard,hcst,hact,hinj,hfld,hint,hlocal⟩ :=
    descentProof p F v V n S G σ g⁻¹ H hvv hopen hG hs hi hFrob hH
  have hcbase : (fieldBase V : Set E) = closure (Set.range (embed V)) := rfl
  have hm : t ∈ fieldBase V := hbase
  obtain ⟨htd,hpu,hdec⟩ := ground_facts v (embed V) (embed_mem v V hvv)
    (fieldBase V) hcbase t hm ht hpi
  let : CharZero k := ι.toRingHom.charZero
  let : CharP (Space V) p := CharP.of_ringHom_of_ne_zero (embed V) p (Fact.out : p.Prime).ne_zero
  have hfrob (z : B) : iterateFrobenius B p m z = z ^ q := by
    rw [iterateFrobenius_def,←card]
  have kfrob (z : AC (ZMod p)) : iterateFrobenius (AC (ZMod p)) p m z = z ^ q := by
    rw [iterateFrobenius_def,←card]
  exact supplied_injective (G:=G) (L:=L) (D:=D) (w:=w) (u:=u) (h:=h) (S:=S) (q:=q)
    p hMG hML hG hreg σ τ (g⁻¹).val (fun γ => (hdual γ).2.2.2.1)
    (hfix _) (hs _) (fun γ => (hdual γ).2.2.1) hpL α (incl V)
    (iterateFrobenius B p m) (lt_of_lt_of_eq hcard card.symm) hfrob
    (iterateFrobenius (AC (ZMod p)) p m) kfrob W θ hcst hact hinj
    (fieldBase V) (integers V).toSubring (integers V) rfl hfld hint H K hlocal hK (asUnit _ hm ht)
    htd hpu hdec iw ι (z:=z) (z':=z') (φ:=φ) (ψ:=ψ) hφ hψ htwist
