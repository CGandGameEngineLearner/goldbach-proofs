import Mathlib
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.Representations

/-! Conjugacy into a maximal torus via the density of conjugates of semisimple
centralizers. Formal smoothness lifts the corrections obtained by interpolation
on the eigenspaces of the adjoint action. -/

namespace TorusMove
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- A vector whose orbit is a sum of geometric progressions lies in
the span of eigenspaces. Distinctness of the bases is unnecessary. -/
theorem waves {I : Type} (A : Module.End K V) (s : Finset I) (a : I → K)
    (w : I → V) (v : ℕ → V) (step : ∀ k, A (v k) = v (k+1))
    (eq : ∀ k, v k = ∑ i ∈ s, a i ^ k • w i) :
    v 0 ∈ ⨆ z : K, Module.End.eigenspace A z := by
  classical
  induction s using Finset.strongInductionOn generalizing w v with
  | _ s ih =>
    let E := ⨆ z : K, Module.End.eigenspace A z
    by_cases h : ∃ i ∈ s, ∃ j ∈ s, a i ≠ a j
    · obtain ⟨i,hi,j,hj,hij⟩ := h
      have drop (b : I) (hb : b ∈ s) : v 1 - a b • v 0 ∈ E := by
        let u := fun k => v (k+1) - a b • v k
        change u 0 ∈ E
        apply ih (s.erase b) (Finset.erase_ssubset hb) (fun i => (a i - a b) • w i) u
        · intro k
          simp only [u, map_sub, map_smul, step]
        · intro k
          dsimp only [u]
          rw [eq,eq,Finset.smul_sum,← Finset.sum_sub_distrib]
          rw [← Finset.sum_erase_add _ _ hb, pow_succ' (a b), mul_smul, sub_self, add_zero]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ,smul_smul (a b),smul_smul,mul_sub,sub_smul,mul_comm (a b)]
      have diff := E.sub_mem (drop j hj) (drop i hi)
      rw [sub_sub_sub_cancel_left, ← sub_smul] at diff
      have hh := E.smul_mem (a i - a j)⁻¹ diff
      rw [inv_smul_smul₀ (sub_ne_zero.mpr hij)] at hh
      exact hh
    · push Not at h
      rcases s.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
      · rw [eq,h0,Finset.sum_empty]
        exact Submodule.zero_mem _
      apply (le_iSup (Module.End.eigenspace A) (a i) : _ ≤ E)
      rw [Module.End.mem_eigenspace_iff,step,eq,eq,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp [h i hi j hj]

variable {n r : ℕ} {H : Subgroup (MatGroup n K)}

theorem torus_orbit (T : TorusChart r H) (t : SplitPoints r K) (v : Fin n → K) :
    ∃ (I : Type) (s : Finset I) (a : I → K) (w : I → Fin n → K),
      ∀ k : ℕ, Matrix.toLin' (T.t (t^k)).val v = ∑ i ∈ s, a i ^ k • w i := by
  classical
  choose S c hc using T.regular
  dsimp only at hc
  let D := Finset.univ (α := Fin n × Fin n)
  let I := (Fin n × Fin n) × Weight r
  let s : Finset I := D.biUnion fun ij => (S ij.1 ij.2).image fun a => (ij,a)
  let a := fun u : I => (wtEval u.2 t : K)
  let w : I → Fin n → K := fun u => Pi.single u.1.1 (c u.1.1 u.1.2 u.2 * v u.1.2)
  refine ⟨I,s,a,w,fun k => ?_⟩
  have wt (b : Weight r) : wtEval b (t^k) = (wtEval b t)^k := by
    simp only [wtEval,Pi.pow_apply,← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,mul_comm]
  have hd : (↑D : Set (Fin n × Fin n)).PairwiseDisjoint
      (fun ij => (S ij.1 ij.2).image fun b => (ij,b)) := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro u h1 h2
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp h2
    exact hxy (congrArg Prod.fst he.symm)
  unfold s
  rw [Finset.sum_biUnion hd]
  have inj (ij : Fin n × Fin n) : Function.Injective (fun b : Weight r => (ij,b)) :=
    fun _ _ he => congrArg Prod.snd he
  simp only [Finset.sum_image (inj _).injOn, D, Fintype.sum_prod_type]
  ext i
  rw [Matrix.toLin'_apply,Matrix.mulVec_apply_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a, w, Pi.single_apply]
  symm
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hc i j (t^k), Finset.sum_mul]
    simp only [wt, Units.val_pow_eq_pow_val,ite_true]
    apply Finset.sum_congr rfl
    intros
    ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem torus_ss (T : TorusChart r H) (t : SplitPoints r K) :
    (⨆ z : K, Module.End.eigenspace (Matrix.toLin' (T.t t).val) z) = ⊤ := by
  refine top_unique fun v _ => ?_
  obtain ⟨I,s,a,w,h⟩ := torus_orbit T t v
  have hs (k : ℕ) : Matrix.toLin' (T.t t).val (Matrix.toLin' (T.t (t^k)).val v) =
      Matrix.toLin' (T.t (t^(k+1))).val v := by
    simp only [pow_succ' t k, map_mul, Units.val_mul, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  simpa only [pow_zero,map_one,Units.val_one,Matrix.toLin'_apply,Matrix.one_mulVec]
    using waves _ s a w (fun k => Matrix.toLin' (T.t (t^k)).val v) hs h

theorem from_torus (T : TorusChart r H) (x : H)
    (hx : ∃ (g : H) (t : SplitPoints r K), g * x * g⁻¹ = ⟨T.t t, T.inside ⟨t,rfl⟩⟩) :
    (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ := by
  obtain ⟨g,t,hg⟩ := hx
  let E := ⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z
  let B := Matrix.toLin' (g.val⁻¹).val
  have he : x.val * g.val⁻¹ = g.val⁻¹ * T.t t := by
    have eq : g.val * x.val * g.val⁻¹ = T.t t := congrArg Subtype.val hg
    rw [← eq, ← mul_assoc, inv_mul_cancel_left]
  have sub : (⊤ : Submodule K (Fin n → K)) ≤ E.comap B := by
    rw [← torus_ss T t]
    refine iSup_le fun z v hv => ?_
    change B v ∈ E
    apply (le_iSup (Module.End.eigenspace (Matrix.toLin' x.val.val)) z : _ ≤ E)
    rw [Module.End.mem_eigenspace_iff, ← map_smul B, ← Module.End.mem_eigenspace_iff.mp hv]
    simp only [B,Matrix.toLin'_apply,Matrix.mulVec_mulVec,← Units.val_mul,he]
  refine top_unique fun v _ => ?_
  have hh : B (Matrix.toLin' g.val.val v) ∈ E := sub (Submodule.mem_top)
  simpa only [B,Matrix.toLin'_apply,Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,
    Units.val_one,Matrix.one_mulVec] using hh

end TorusMove

namespace TorusMove

open ResearchSupport.Defs.Ramanujan.C3
open Filter
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {H : Subgroup (MatGroup n K)}

-- A polynomial after clearing the negative powers on a one-dimensional torus.
private def OneVar (f : Kˣ → K) : Prop :=
  ∃ (d : ℕ) (p : Polynomial K), ∀ z : Kˣ, p.eval (z : K) = f z * (z : K)^d

private theorem OneVar.const (a : K) : OneVar (fun _ : Kˣ => a) :=
  ⟨0, Polynomial.C a, by simp⟩

private theorem OneVar.add {f g : Kˣ → K} (hf : OneVar f) (hg : OneVar g) :
    OneVar (fun z => f z + g z) := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨e,q,hq⟩ := hg
  refine ⟨d+e,p * Polynomial.X^e + q * Polynomial.X^d, fun z => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, hp, hq, pow_add]
  ring

private theorem OneVar.mul {f g : Kˣ → K} (hf : OneVar f) (hg : OneVar g) :
    OneVar (fun z => f z * g z) := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨e,q,hq⟩ := hg
  refine ⟨d+e,p*q, fun z => ?_⟩
  rw [Polynomial.eval_mul, hp, hq, pow_add]
  ring

private theorem OneVar.zpow (k : ℤ) : OneVar (fun z : Kˣ => ((z^k : Kˣ) : K)) := by
  cases k with
  | ofNat d =>
    refine ⟨0, Polynomial.X^d, fun z => ?_⟩
    simp
  | negSucc d =>
    refine ⟨d+1,1, fun z => ?_⟩
    dsimp only
    rw [zpow_negSucc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel]
    simp

private theorem OneVar.sum {ι : Type} (s : Finset ι) (f : ι → Kˣ → K)
    (h : ∀ i, OneVar (f i)) : OneVar (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using OneVar.const (0 : K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem OneVar.eventually {f : Kˣ → K} (hf : OneVar f) (hne : f 1 ≠ 0) :
    ∀ᶠ z in cofinite, f z ≠ 0 := by
  obtain ⟨d,p,hp⟩ := hf
  have h : p ≠ 0 := by
    intro h
    specialize hp 1
    simp [h] at hp
    exact hne hp.symm
  rw [eventually_cofinite]
  refine ((Polynomial.finite_setOfPred_isRoot h).preimage
    (@Units.val_injective K _).injOn).subset ?_
  intro z hz
  change ¬ f z ≠ 0 at hz
  change p.IsRoot (z : K)
  rw [Polynomial.IsRoot.def,hp,not_not.mp hz,zero_mul]

private theorem weight_mul (a : Weight r) (x y : SplitPoints r K) :
    wtEval a (x*y) = wtEval a x * wtEval a y := by
  simp only [wtEval, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private theorem weight_inv (a : Weight r) (x : SplitPoints r K) :
    wtEval a x⁻¹ = (wtEval a x)⁻¹ := by
  simp only [wtEval, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]

private theorem weight_sub (a b : Weight r) (x : SplitPoints r K) :
    wtEval (a-b) x = wtEval a x * (wtEval b x)⁻¹ := by
  simp only [wtEval, Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

private theorem weight_pow (a : Weight r) (x : SplitPoints r K) (k : ℕ) :
    wtEval a (x^k) = (wtEval a x)^k := by
  induction k with
  | zero => simp [wtEval]
  | succ k ih => rw [pow_succ,weight_mul,ih,pow_succ]

private theorem OneVar.weight (a b : Weight r) (t : SplitPoints r K) :
    OneVar (fun z : Kˣ => (wtEval a (t * coEval b z) : K)) := by
  simp only [weight_mul,eval_pair,Units.val_mul]
  exact (OneVar.const _).mul (OneVar.zpow _)

private theorem OneVar.laurent (t : SplitPoints r K) (b : Weight r)
    {f : SplitPoints r K → K} (hf : LaurentCoord f) :
    OneVar (fun z : Kˣ => f (t * coEval b z)) := by
  obtain ⟨s,c,h⟩ := hf
  simp only [h]
  exact OneVar.sum s (fun a z => c a * (wtEval a (t * coEval b z) : K))
    (fun a => (OneVar.const (c a)).mul (g := fun z : Kˣ => (wtEval a (t * coEval b z) : K)) (OneVar.weight a b t))

private theorem OneVar.reg (T : TorusChart r H) (t : SplitPoints r K) (b : Weight r)
    (f : Reg n K) :
    OneVar (fun z : Kˣ => MvPolynomial.eval (entriesInv (T.t (t * coEval b z))) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using OneVar.const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p u hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    apply hp.mul
    rcases u with ⟨(_|_),i,j⟩
    · have he (z : Kˣ) : (T.t (t * coEval b z))⁻¹ = T.t (t⁻¹ * coEval (-b) z) := by
        rw [← map_inv]
        congr 1
        ext k
        simp [coEval, mul_comm]
      simp only [entriesInv, Bool.false_eq_true, ite_false, he]
      exact OneVar.laurent _ _ (T.regular i j)
    · simp only [entriesInv, ite_true]
      exact OneVar.laurent _ _ (T.regular i j)

private theorem eventually_not_root (k : ℤ) (hk : k ≠ 0) :
    ∀ᶠ z : Kˣ in cofinite, z^k ≠ 1 := by
  rw [eventually_cofinite]
  have h := Polynomial.X_pow_sub_C_ne_zero (Int.natAbs_pos.mpr hk) (1 : K)
  refine ((Polynomial.finite_setOfPred_isRoot h).preimage
    (@Units.val_injective K _).injOn).subset ?_
  intro z hz
  change ¬ z ^ k ≠ 1 at hz
  have hz' : z ^ k.natAbs = 1 := by
    cases k with
    | ofNat d =>
      change z ^ d = 1
      simpa only [Int.ofNat_eq_natCast,zpow_natCast] using (not_not.mp hz)
    | negSucc d => simpa only [Int.natAbs_negSucc, zpow_negSucc, inv_eq_one]
                    using (not_not.mp hz)
  change (Polynomial.X ^ k.natAbs - Polynomial.C (1 : K)).IsRoot (z : K)
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C,
    ← Units.val_pow_eq_pow_val,hz',Units.val_one,sub_self]

private theorem units_infinite [Infinite K] : Infinite Kˣ := by
  constructor
  intro hf
  have h := (Set.finite_range (fun z : Kˣ => (z : K))).insert (0 : K)
  apply Set.infinite_univ (h.subset ?_)
  intro a _
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr ⟨Units.mk0 a ha, rfl⟩

private theorem avoid [Infinite K] (T : TorusChart r H) (f : Reg n K)
    (hf : ∃ t, MvPolynomial.eval (entriesInv (T.t t)) f ≠ 0)
    (s : Finset (Weight r)) :
    ∃ t, MvPolynomial.eval (entriesInv (T.t t)) f ≠ 0 ∧
      ∀ a ∈ s, a ≠ 0 → wtEval a t ≠ 1 := by
  classical
  let : Infinite Kˣ := units_infinite
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t,ht⟩ := hf
    exact ⟨t,ht,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t,ht,hs⟩ := ih
    by_cases hnew : a ≠ 0 ∧ wtEval a t = 1
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hnew.1
      change a i ≠ 0 at hi
      let b : Weight r := fun j => if j = i then 1 else 0
      have hb : pairing a b = a i := by simp [pairing,b]
      have t1 : t * coEval b (1 : Kˣ) = t := by
        funext j
        simp [coEval]
      have hgood := (OneVar.reg T t b f).eventually (by simpa only [t1] using ht)
      have hkeep : ∀ᶠ z : Kˣ in cofinite, ∀ c ∈ s, c ≠ 0 →
          wtEval c (t * coEval b z) ≠ 1 := by
        rw [eventually_all_finset]
        intro c hc
        by_cases hc' : c = 0
        · exact Eventually.of_forall (fun _ h => (h hc').elim)
        have huv : (wtEval c t : K) ≠ 1 := by
          intro h
          exact hs c hc hc' (Units.ext h)
        have Hc := ((OneVar.weight c b t).add (OneVar.const (-1 : K))).eventually
          (by simpa only [t1,← sub_eq_add_neg] using sub_ne_zero.mpr huv)
        filter_upwards [Hc] with z hz _
        intro h
        exact hz (by simp [h])
      obtain ⟨z,⟨hfz,hz⟩,hne⟩ :=
        ((hgood.and hkeep).and (eventually_not_root (a i) hi)).exists
      refine ⟨t * coEval b z,hfz,?_⟩
      intro c hc hc'
      rcases Finset.mem_insert.mp hc with rfl|hc
      · simpa only [weight_mul, hnew.2, one_mul, eval_pair, hb] using hne
      · exact hz c hc hc'
    · refine ⟨t,ht,?_⟩
      intro c hc hc'
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact fun h => hnew ⟨hc',h⟩
      · exact hs c hc hc'

-- Subtract the k-th row multiplied by x a from the (k+1)-st to remove a.
private theorem powers_independent {ι : Type} (s : Finset ι) (x c : ι → K)
    (hx : Set.InjOn x (s : Set ι))
    (hc : ∀ k : ℕ, ∑ a ∈ s, (x a)^k * c a = 0) :
    ∀ a ∈ s, c a = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    have hxs : Set.InjOn x (s : Set ι) := hx.mono (by
      intro i hi
      exact Finset.mem_insert_of_mem hi)
    have hrec (k : ℕ) : ∑ i ∈ s, x i ^ k * ((x i - x a) * c i) = 0 := by
      have h := hc (k+1)
      have h' := hc k
      rw [Finset.sum_insert ha] at h h'
      calc
        _ = (∑ i ∈ s, x i ^ (k+1) * c i) - x a * (∑ i ∈ s, x i^k * c i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [pow_succ] at h
          linear_combination h - x a * h'
    have hz (i : ι) (hi : i ∈ s) : c i = 0 := by
      have hne : x i ≠ x a := by
        intro h
        exact ha ((hx (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) h) ▸ hi)
      exact (mul_eq_zero.mp (ih (fun i => (x i - x a)*c i) hxs hrec i hi)).resolve_left
        (sub_ne_zero.mpr hne)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · have he := hc 0
      simp only [Finset.sum_insert ha,pow_zero,one_mul,Finset.sum_eq_zero hz,add_zero] at he
      exact he
    · exact hz i h

private theorem expansion (T : TorusChart r H) :
    ∃ (s : Finset (Weight r)) (C : Weight r → Matrix (Fin n) (Fin n) K),
       ∀ t, (T.t t).val = ∑ a ∈ s, (wtEval a t : K) • C a := by
  classical
  have hr (i j : Fin n) := T.regular i j
  unfold LaurentCoord at hr
  choose S c h using hr
  dsimp only at h
  let s := Finset.univ.biUnion fun i => Finset.univ.biUnion (S i)
  let C := fun (a : Weight r) => Matrix.of fun (i j : Fin n) =>
    if a ∈ S i j then c i j a else 0
  refine ⟨s,C,?_⟩
  intro t
  apply Matrix.ext
  intro i j
  rw [h i j t, Matrix.sum_apply]
  have hsub : S i j ⊆ s := (Finset.subset_biUnion_of_mem (S i)
    (Finset.mem_univ j)).trans (Finset.subset_biUnion_of_mem
      (fun i => Finset.univ.biUnion (S i)) (Finset.mem_univ i))
  calc
    _ = ∑ a ∈ S i j, ((wtEval a t : K) • C a) i j := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [C,ha,mul_comm]
    _ = _ := Finset.sum_subset hsub (by intro a _ ha; simp [C,ha])

/-- Every nonempty principal open of the chart contains a point with centralizer T. -/
theorem general_point_open [IsAlgClosed K] (T : TorusChart r H) (f : Reg n K)
    (hf : ∃ t, MvPolynomial.eval (entriesInv (T.t t)) f ≠ 0) :
    ∃ t, MvPolynomial.eval (entriesInv (T.t t)) f ≠ 0 ∧
      ∀ h ∈ H, h * T.t t = T.t t * h → h ∈ T.t.range := by
  classical
  obtain ⟨s,C,hC⟩ := expansion T
  let u := (s ×ˢ s).image fun p => p.1 - p.2
  obtain ⟨t,ht,hsep⟩ := avoid T f hf u
  have hinj : Set.InjOn (fun a => (wtEval a t : K)) (s : Set (Weight r)) := by
    intro a ha b hb hab
    by_contra hn
    have hm : a-b ∈ u := Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
    have hw : wtEval a t = wtEval b t := Units.ext hab
    exact hsep (a-b) hm (sub_ne_zero.mpr hn)
      (by rw [weight_sub,hw,mul_inv_cancel])
  refine ⟨t,ht,?_⟩
  intro g hg hgt
  apply T.maximal g hg
  have hcomm (k : ℕ) : g * T.t (t^k) = T.t (t^k) * g := by
    rw [map_pow]
    exact (Commute.pow_right (show Commute g (T.t t) from hgt) k).eq
  have coeff (a : Weight r) (ha : a ∈ s) : g.val * C a = C a * g.val := by
    apply Matrix.ext
    intro i j
    let c : Weight r → K := fun b => (g.val * C b) i j - (C b * g.val) i j
    have hmoment (k : ℕ) : ∑ b ∈ s, (wtEval b t : K)^k * c b = 0 := by
      have h := congrArg (fun u : MatGroup n K => u.val) (hcomm k)
      change g.val * (T.t (t^k)).val = (T.t (t^k)).val * g.val at h
      rw [hC,Matrix.mul_sum,Matrix.sum_mul] at h
      have e := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) h
      simp only [Matrix.sum_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
        smul_eq_mul,weight_pow,Units.val_pow_eq_pow_val] at e
      simp only [c,mul_sub,Finset.sum_sub_distrib,e,sub_self]
    exact sub_eq_zero.mp (powers_independent s _ c hinj hmoment a ha)
  intro x
  apply Units.ext
  change g.val * (T.t x).val = (T.t x).val * g.val
  rw [hC,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Matrix.mul_smul, Matrix.smul_mul, coeff a ha]

theorem general_point [IsAlgClosed K] (T : TorusChart r H) :
    ∃ t : SplitPoints r K, ∀ g ∈ H, g * T.t t = T.t t * g → g ∈ T.t.range := by
  obtain ⟨t,_,ht⟩ := general_point_open T 1 ⟨1, by simp⟩
  exact ⟨t,ht⟩

end
end TorusMove

namespace TorusDensity
open ResearchSupport.Defs.Ramanujan.C3 MvPolynomial

/-- The conjugates of the centralizer of x meet every nonempty principal open in H. -/
def DenseAt {n : ℕ} {K : Type} [Field K] (H : Subgroup (MatGroup n K))
    (x : MatGroup n K) : Prop :=
  ∀ p : Reg n K, (∃ h ∈ H, eval (entriesInv h) p ≠ 0) →
    ∃ g ∈ H, ∃ y ∈ H, y * x = x * y ∧ eval (entriesInv (g * y * g⁻¹)) p ≠ 0

end TorusDensity

/-!
Conjugacy from two density statements.  We use the prime-spectrum argument of
PureInnerClassFiniteness.ReductiveGroups, adapted to a possibly reducible
parameter space.  Only the target needs to be irreducible.
-/
noncomputable section
namespace TorusDensity
open ResearchSupport.Defs.Ramanujan.C3

section
open PrimeSpectrum Topology

/-- A morphism with dense image in V(P) hits a relatively open part of V(P). -/
private theorem openLift {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing S]
    (f : R →+* S) (hf : f.FinitePresentation) (J : Ideal S) (P : Ideal R)
    [P.IsPrime] (he : J.comap f = P) :
    ∃ r : R, r ∉ P ∧ ∀ m : Ideal R, m.IsPrime → P ≤ m → r ∉ m →
      ∃ M : Ideal S, M.IsMaximal ∧ J ≤ M ∧ m ≤ M.comap f := by
  obtain ⟨Q,hJQ,hQ,hQP⟩ := P.exists_ideal_comap_le_prime J he.le
  have hEq : Q.comap f = P := le_antisymm hQP (he.ge.trans (Ideal.comap_mono hJQ))
  have hc : IsConstructible (zeroLocus (J : Set S)) := by
    apply IsConstructible.of_compl
    exact (isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian J)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  obtain ⟨T,hT⟩ := exists_constructibleSetData_iff.mpr (isConstructible_comap_image hf hc)
  let η : PrimeSpectrum R := ⟨P,inferInstance⟩
  have hη : η ∈ T.toSet := by
    rw [hT]
    exact ⟨⟨Q,hQ⟩, (mem_zeroLocus _ _).mpr hJQ, PrimeSpectrum.ext hEq⟩
  obtain ⟨D,hD,hd⟩ := Set.mem_iUnion₂.mp hη
  rw [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
    mem_zeroLocus, Set.singleton_subset_iff] at hd
  refine ⟨D.f,hd.2,?_⟩
  intro m hm hle hr
  let z : PrimeSpectrum R := ⟨m,hm⟩
  have hz : z ∈ T.toSet := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨D,hD,?_⟩
    rw [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
      mem_zeroLocus, Set.singleton_subset_iff]
    exact ⟨fun _ hx => hle (hd.1 hx),hr⟩
  rw [hT] at hz
  obtain ⟨q,hq,eq⟩ := hz
  obtain ⟨M,hM,hqM⟩ := q.asIdeal.exists_le_maximal q.isPrime.ne_top
  have e : q.asIdeal.comap f = m := congrArg PrimeSpectrum.asIdeal eq
  exact ⟨M,hM,fun _ hx => hqM ((mem_zeroLocus _ _).mp hq hx),
    e.symm.le.trans (Ideal.comap_mono hqM)⟩

end

open MvPolynomial
variable {K : Type} [Field K] {n r : ℕ} {I J : Type}

theorem evalSub (z : J → K) (p : I → MvPolynomial J K) (f : MvPolynomial I K) :
    eval z (eval₂Hom C p f) = eval (fun i => eval z (p i)) f := by
  rw [map_eval₂Hom, show (eval z).comp C = RingHom.id K from RingHom.ext fun k => eval_C k]
  rfl

private theorem finiteSub [Finite I] [Finite J] (p : I → MvPolynomial J K) :
    (eval₂Hom C p).FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := (C : K →+* MvPolynomial I K))
  rw [show (eval₂Hom C p).comp C = (C : K →+* MvPolynomial J K) from
    RingHom.ext fun k => eval₂Hom_C _ _ k]
  exact RingHom.finiteType_algebraMap.mpr
    (inferInstance : Algebra.FiniteType K (MvPolynomial J K))

theorem vaneval {S : Set (I → K)} {p : MvPolynomial I K} :
    p ∈ vanishingIdeal K S ↔ ∀ z ∈ S, eval z p = 0 := by
  simp only [mem_vanishingIdeal_iff, aeval_eq_eval]

private theorem openImage [IsAlgClosed K] [Finite I] (H : Subgroup (MatGroup n K))
    (hir : ZIrreducible H) (S : Set (I → K))
    (hc : ∀ z : I → K, (∀ f : MvPolynomial I K, (∀ t ∈ S, eval t f = 0) →
      eval z f = 0) → z ∈ S)
    (p : MatrixSlot n → MvPolynomial I K)
    (he : ∀ f : Reg n K, (∀ t ∈ S, eval (fun i => eval t (p i)) f = 0) ↔
      ∀ h ∈ H, eval (entriesInv h) f = 0) :
    ∃ f : Reg n K, (∃ h ∈ H, eval (entriesInv h) f ≠ 0) ∧
      ∀ h ∈ H, eval (entriesInv h) f ≠ 0 → ∃ z ∈ S, (fun i => eval z (p i)) = entriesInv h := by
  let P := vanishingIdeal K (entriesInv '' (H : Set (MatGroup n K)))
  let D := vanishingIdeal K S
  have hp (f : Reg n K) : f ∈ P ↔ ∀ h ∈ H, eval (entriesInv h) f = 0 := by
    simp only [P, vaneval, Set.forall_mem_image, SetLike.mem_coe]
  have hn (f : Reg n K) : f ∉ P ↔ ∃ h ∈ H, eval (entriesInv h) f ≠ 0 := by
    rw [hp]
    simp only [not_forall, exists_prop]
  have hpr : P.IsPrime := by
    constructor
    · intro e
      have h : (1 : Reg n K) ∈ P := e.symm ▸ (Submodule.mem_top : (1 : Reg n K) ∈ (⊤ : Ideal (Reg n K)))
      simpa using (hp _).mp h 1 H.one_mem
    intro f q h
    by_contra! h'
    obtain ⟨g,hg,hf,hq⟩ := hir f q ((hn _).mp h'.1) ((hn _).mp h'.2)
    exact mul_ne_zero hf hq (by rw [←map_mul]; exact (hp _).mp h g hg)
  have hE : D.comap (eval₂Hom C p) = P := by
    ext f
    simp only [Ideal.mem_comap, D, vaneval, evalSub, hp, he]
  obtain ⟨f,hf,hl⟩ := openLift _ (finiteSub p) D P hE
  refine ⟨f,(hn _).mp hf,?_⟩
  intro h hh hne
  let m := RingHom.ker (eval (entriesInv h))
  have hle : P ≤ m := fun f hf => (hp _).mp hf h hh
  obtain ⟨M,hM,hDM,hmM⟩ := hl m (RingHom.ker_isPrime _) hle hne
  obtain ⟨t,ht⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  have ht' (f : MvPolynomial I K) : f ∈ M ↔ eval t f = 0 := by
    rw [ht, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  refine ⟨t,hc t (fun f hf => (ht' _).mp (hDM (vaneval.mpr hf))),?_⟩
  funext i
  have hi : X i - C (entriesInv h i) ∈ m := by
    change eval (entriesInv h) _ = 0
    simp
  have hi' := (ht' _).mp (show (eval₂Hom C p) (X i - C (entriesInv h i)) ∈ M from hmM hi)
  rw [evalSub,map_sub,eval_X,eval_C,sub_eq_zero] at hi'
  exact hi'

/-- Multiplication and inverse on paired coordinates, over any coefficient ring. -/
def mulCoord {R : Type} [CommRing R] (u v : MatrixSlot n → R) (a : MatrixSlot n) : R :=
  if a.1 then ∑ k, u (true,a.2.1,k) * v (true,k,a.2.2)
  else ∑ k, v (false,a.2.1,k) * u (false,k,a.2.2)

def flipCoord {R : Type} (u : MatrixSlot n → R) (a : MatrixSlot n) : R :=
  u (!a.1,a.2)

theorem entriesMul (g y : MatGroup n K) :
    mulCoord (entriesInv g) (entriesInv y) = entriesInv (g*y) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [mulCoord,entriesInv,Matrix.mul_apply]

theorem entriesFlip (g : MatGroup n K) :
    flipCoord (entriesInv g) = entriesInv (g⁻¹) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [flipCoord,entriesInv]

theorem entriesInj : Function.Injective (entriesInv (K := K) (n := n)) := by
  intro x y e
  apply Units.ext
  ext i j
  exact congrFun e (true,i,j)

theorem evalMul (t : I → K) (u v : MatrixSlot n → MvPolynomial I K) :
    (fun i => eval t (mulCoord u v i)) =
      mulCoord (fun i => eval t (u i)) (fun i => eval t (v i)) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [mulCoord]

theorem evalFlip (t : I → K) (u : MatrixSlot n → MvPolynomial I K) :
    (fun i => eval t (flipCoord u i)) = flipCoord (fun i => eval t (u i)) := rfl

theorem evalConst (t : I → K) (u : MatrixSlot n → K) :
    (fun i => eval t (C (u i))) = u := funext fun _ => eval_C _

/-- Recover the two matrices from the inverse relations.
This is the coordinate argument of InnerAdelicPresentation.recover_entries. -/
theorem recover (H : Subgroup (MatGroup n K)) (hc : ZClosed H) (t : MatrixSlot n → K)
    (h : ∀ p : Reg n K, (∀ x ∈ H, eval (entriesInv x) p = 0) → eval t p = 0) :
    ∃ x ∈ H, entriesInv x = t := by
  let mat (v : MatrixSlot n → K) (b : Bool) : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => v (b,i,j)
  have hi (b : Bool) : mat t b * mat t (!b) = 1 := by
    ext i j
    let P : Reg n K := (∑ k, X (b,i,k) * X (!b,k,j)) - C ((1 : Matrix (Fin n) (Fin n) K) i j)
    have eq (u : MatrixSlot n → K) : eval u P = 0 ↔
        (mat u b * mat u (!b)) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
      simp [P,sub_eq_zero,mat,Matrix.mul_apply]
    apply (eq t).mp
    apply h
    intro x _
    apply (eq _).mpr
    cases b
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) (Units.inv_mul x)
    · exact congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) (Units.mul_inv x)
  let x : MatGroup n K := ⟨mat t true,mat t false,hi true,hi false⟩
  have hx : entriesInv x = t := by
    funext a
    rcases a with ⟨b,i,j⟩
    cases b <;> rfl
  exact ⟨x,hc x (by rw [hx]; exact h),hx⟩

abbrev PairSlot (n : ℕ) := Bool × MatrixSlot n

def pair (g y : MatGroup n K) (i : PairSlot n) : K :=
  if i.1 then entriesInv g i.2 else entriesInv y i.2

def domain (H : Subgroup (MatGroup n K)) (x : MatGroup n K) : Set (PairSlot n → K) :=
  {z | ∃ g ∈ H, ∃ y ∈ H, y*x = x*y ∧ pair g y = z}

private theorem closedDomain (H : Subgroup (MatGroup n K)) (hc : ZClosed H)
    (x : MatGroup n K) (z : PairSlot n → K)
    (hz : ∀ p : MvPolynomial (PairSlot n) K, (∀ t ∈ domain H x, eval t p = 0) → eval z p = 0) :
    z ∈ domain H x := by
  have takePart (b : Bool) : ∃ g ∈ H, entriesInv g = (fun i => z (b,i)) := by
    apply recover H hc
    intro f hf
    have e := hz (eval₂Hom C (fun i => X (b,i)) f)
    simp only [evalSub,eval_X] at e
    apply e
    rintro _ ⟨g,hg,y,hy,_,rfl⟩
    cases b
    · exact hf y hy
    · exact hf g hg
  obtain ⟨g,hg,eg⟩ := takePart true
  obtain ⟨y,hy,ey⟩ := takePart false
  have he : pair g y = z := by
    funext i
    rcases i with ⟨b,i⟩
    cases b
    · exact congrFun ey i
    · exact congrFun eg i
  refine ⟨g,hg,y,hy,?_,he⟩
  rw [←he] at hz
  let v : MatrixSlot n → MvPolynomial (PairSlot n) K := fun i => X (false,i)
  let w : MatrixSlot n → MvPolynomial (PairSlot n) K := fun i => C (entriesInv x i)
  have ev (a b : MatGroup n K) :
      (fun i => eval (pair a b) (mulCoord v w i - mulCoord w v i)) =
        entriesInv (b*x) - entriesInv (x*b) := by
    have e : (fun i => eval (pair a b) (v i)) = entriesInv b := funext fun i => eval_X _
    have d : (fun i => eval (pair a b) (w i)) = entriesInv x := evalConst _ _
    simp only [map_sub]
    change (fun i => eval (pair a b) (mulCoord v w i)) -
      (fun i => eval (pair a b) (mulCoord w v i)) = _
    rw [evalMul,evalMul,e,d,entriesMul,entriesMul]
  apply entriesInj
  apply sub_eq_zero.mp
  rw [←ev g y]
  funext i
  apply hz
  rintro _ ⟨a,_,b,_,h,rfl⟩
  exact congrFun ((ev a b).trans (sub_eq_zero.mpr (congrArg entriesInv h))) i

def conjPoly (u v : MatrixSlot n → MvPolynomial I K) : MatrixSlot n → MvPolynomial I K :=
  mulCoord (mulCoord u v) (flipCoord u)

theorem evalConj (t : I → K) (u v : MatrixSlot n → MvPolynomial I K) (g y : MatGroup n K)
    (hu : (fun i => eval t (u i)) = entriesInv g)
    (hv : (fun i => eval t (v i)) = entriesInv y) :
    (fun i => eval t (conjPoly u v i)) = entriesInv (g * y * g⁻¹) := by
  unfold conjPoly
  rw [evalMul,evalMul,evalFlip,hu,hv,entriesFlip,entriesMul,entriesMul]

theorem openConjugates [IsAlgClosed K] (H : Subgroup (MatGroup n K))
    (hcl : ZClosed H) (hir : ZIrreducible H) (x : MatGroup n K) (dx : DenseAt H x) :
    ∃ p : Reg n K, (∃ h ∈ H, eval (entriesInv h) p ≠ 0) ∧
      ∀ h ∈ H, eval (entriesInv h) p ≠ 0 →
        ∃ g ∈ H, ∃ y ∈ H, y*x = x*y ∧ g*y*g⁻¹ = h := by
  let p : MatrixSlot n → MvPolynomial (PairSlot n) K :=
    conjPoly (fun i => X (true,i)) (fun i => X (false,i))
  have ev (g y : MatGroup n K) :
      (fun i => eval (pair g y) (p i)) = entriesInv (g*y*g⁻¹) :=
    evalConj _ _ _ _ _ (funext fun i => eval_X _) (funext fun i => eval_X _)
  have he (f : Reg n K) :
      (∀ t ∈ domain H x, eval (fun i => eval t (p i)) f = 0) ↔
        ∀ h ∈ H, eval (entriesInv h) f = 0 := by
    constructor
    · intro hz h hh
      by_contra hne
      obtain ⟨g,hg,y,hy,hyx,hf⟩ := dx f ⟨h,hh,hne⟩
      apply hf
      rw [← ev g y]
      exact hz _ ⟨g,hg,y,hy,hyx,rfl⟩
    · rintro h _ ⟨g,hg,y,hy,_,rfl⟩
      rw [ev]
      exact h _ (H.mul_mem (H.mul_mem hg hy) (H.inv_mem hg))
  obtain ⟨f,hf,hu⟩ := openImage H hir _ (closedDomain H hcl x) p he
  refine ⟨f,hf,?_⟩
  intro h hh hne
  obtain ⟨_,⟨g,hg,y,hy,hyx,rfl⟩,e⟩ := hu h hh hne
  exact ⟨g,hg,y,hy,hyx,entriesInj ((ev g y).symm.trans e)⟩

theorem assemble [IsAlgClosed K] (H : Subgroup (MatGroup n K))
    (hcl : ZClosed H) (hir : ZIrreducible H) (T : TorusChart r H) (x : H)
    (dx : DenseAt H x.val) (dt : ∀ t, DenseAt H (T.t t))
    (gp : ∀ f : Reg n K, (∃ t, eval (entriesInv (T.t t)) f ≠ 0) →
      ∃ t, eval (entriesInv (T.t t)) f ≠ 0 ∧
        ∀ h ∈ H, h * T.t t = T.t t * h → h ∈ T.t.range) :
    ∃ (g : H) (t : SplitPoints r K), g * x * g⁻¹ = ⟨T.t t, T.inside ⟨t,rfl⟩⟩ := by
  obtain ⟨p,hp,hu⟩ := openConjugates H hcl hir x.val dx
  obtain ⟨s,_,hs⟩ := gp 1 ⟨1,by simp⟩
  obtain ⟨g,hg,y,hy,hyc,hpy⟩ := dt s p hp
  obtain ⟨a,rfl⟩ := hs _ hy hyc
  let q : Reg n K := eval₂Hom C (conjPoly (fun i => C (entriesInv g i)) X) p
  have eq (v : MatGroup n K) : eval (entriesInv v) q = eval (entriesInv (g*v*g⁻¹)) p := by
    unfold q
    rw [evalSub, evalConj _ _ _ g v (evalConst _ _) (funext fun i => eval_X _)]
  obtain ⟨t,ht,hreg⟩ := gp q ⟨a,by rw [eq]; exact hpy⟩
  rw [eq] at ht
  have hm := H.mul_mem (H.mul_mem hg (T.inside ⟨t,rfl⟩)) (H.inv_mem hg)
  obtain ⟨k,hk,w,_,hw,e⟩ := hu _ hm ht
  let l := g⁻¹ * k
  have hl : l ∈ H := H.mul_mem (H.inv_mem hg) hk
  have em : l * w * l⁻¹ = T.t t := by
    calc
      _ = g⁻¹ * (k * w * k⁻¹) * g := by unfold l; group
      _ = T.t t := by rw [e]; group
  have comm : (l * x.val * l⁻¹) * T.t t = T.t t * (l * x.val * l⁻¹) := by
    rw [← em]
    calc
      _ = l * (x.val * w) * l⁻¹ := by group
      _ = _ := by rw [← hw]; group
  obtain ⟨u,he⟩ := hreg _ (H.mul_mem (H.mul_mem hl x.property) (H.inv_mem hl)) comm
  exact ⟨⟨l,hl⟩,u,Subtype.ext he.symm⟩

end TorusDensity
end

noncomputable section
namespace TorusDensity
open MvPolynomial ResearchSupport.Defs.Ramanujan.C3

variable {K A : Type} [Field K] [CommRing A] {n : ℕ}

def slots (v : Matrix.GeneralLinearGroup (Fin n) A) (i : MatrixSlot n) : A :=
  if i.1 then v.val i.2.1 i.2.2 else (v⁻¹).val i.2.1 i.2.2

variable [Algebra K A]

def Point (H : Subgroup (MatGroup n K)) (v : Matrix.GeneralLinearGroup (Fin n) A) : Prop :=
  ∀ p : Reg n K, (∀ h ∈ H, eval (entriesInv h) p = 0) → aeval (slots v) p = 0

def adj (x : MatGroup n K) : Module.End K (Matrix (Fin n) (Fin n) A) where
  toFun v := x.val.map (algebraMap K A) * v * (x⁻¹).val.map (algebraMap K A)
  map_add' v w := by simp only [mul_add, add_mul]
  map_smul' k v := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

end TorusDensity
end

noncomputable section
namespace TorusDensity
open MvPolynomial ResearchSupport.Defs.Ramanujan.C3
variable {K A : Type} [Field K] [CommRing A] {n : ℕ}

def Deep (I : Ideal A) (u : Matrix (Fin n) (Fin n) A) : Prop := ∀ i j, u i j ∈ I

namespace Deep
variable {I J : Ideal A} {u v : Matrix (Fin n) (Fin n) A}

theorem zero (I : Ideal A) : Deep I (0 : Matrix (Fin n) (Fin n) A) :=
  fun _ _ => I.zero_mem

theorem mono (hu : Deep I u) (e : I ≤ J) : Deep J u := fun i j => e (hu i j)

theorem add (hu : Deep I u) (hv : Deep I v) : Deep I (u+v) :=
  fun i j => I.add_mem (hu i j) (hv i j)

theorem sub (hu : Deep I u) (hv : Deep I v) : Deep I (u-v) :=
  fun i j => I.sub_mem (hu i j) (hv i j)

theorem mul (hu : Deep I u) (hv : Deep J v) : Deep (I * J) (u*v) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hu i k) (hv k j)

theorem left (hu : Deep I u) (v : Matrix (Fin n) (Fin n) A) : Deep I (v*u) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => I.mul_mem_left _ (hu k j)

theorem right (hu : Deep I u) (v : Matrix (Fin n) (Fin n) A) : Deep I (u*v) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => I.mul_mem_right _ (hu i k)

theorem sum (s : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) A)
    (h : ∀ i, Deep I (f i)) : Deep I (∑ i ∈ s, f i) := by
  intro j k
  rw [Matrix.sum_apply]
  exact Ideal.sum_mem _ fun i _ => h i j k

variable [Algebra K A]

theorem scale (hu : Deep I u) (c : K) : Deep I (c • u) := by
  intro i j
  rw [Matrix.smul_apply,Algebra.smul_def]
  exact I.mul_mem_left _ (hu i j)

theorem act (hu : Deep I u) (x : MatGroup n K) : Deep I (adj x u) :=
  (hu.left _).right _

theorem diff (hu : Deep I u) (x : MatGroup n K) : Deep I ((adj (A := A) x - 1) u) :=
  (hu.act x).sub hu

end Deep

variable [Algebra K A]
def baseGL (A : Type) [CommRing A] [Algebra K A] (x : MatGroup n K) :
    Matrix.GeneralLinearGroup (Fin n) A :=
  Units.map ((algebraMap K A).mapMatrix : Matrix (Fin n) (Fin n) K →+*
    Matrix (Fin n) (Fin n) A).toMonoidHom x

theorem base_point {H : Subgroup (MatGroup n K)} (x : H) : Point H (baseGL A x.val) := by
  intro p hp
  have e : slots (baseGL A x.val) = algebraMap K A ∘ entriesInv x.val := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b <;> rfl
  rw [e, aeval_algebraMap_apply, aeval_eq_eval, hp _ x.property, map_zero]

theorem act_base (x : MatGroup n K) : adj x (baseGL A x).val = (baseGL A x).val := by
  change (baseGL A x).val * (baseGL A x).val * ((baseGL A x)⁻¹).val = _
  rw [mul_assoc,Units.mul_inv,mul_one]

variable {I J : Ideal A} {x : MatGroup n K}
  {v w : Matrix.GeneralLinearGroup (Fin n) A}

/-- The linear part of conjugation by w near v, to one further order. -/
theorem conjugate_error (hv : Deep I (v.val - (baseGL A x).val))
    (hw : Deep J (w.val - v.val)) (hj : J ≤ I) :
    Deep (J * I) ((w * v * w⁻¹).val - v.val + (adj (A := A) x - 1) (w.val - v.val)) := by
  let b := baseGL A x
  let d := w.val - v.val
  let t := (adj (A := A) x - 1) d
  have h1 : Deep I (w.val - b.val) := by
    simpa only [sub_add_sub_cancel] using (hw.mono hj).add hv
  have h2 : Deep (J * I) ((v.val - b.val) * d) := by
    rw [mul_comm J I]
    exact hv.mul hw
  have ht : t * b.val = b.val * d - d * b.val := by
    change (b.val * d * (b⁻¹).val - d) * b.val = _
    rw [sub_mul, mul_assoc, Units.inv_mul, mul_one]
  have h3 : Deep (J * I) ((d * (v.val - b.val) - (v.val - b.val) * d) + t * (w.val - b.val)) :=
    ((hw.mul hv).sub h2).add ((hw.diff x).mul h1)
  have he : d * (v.val - b.val) - (v.val - b.val) * d + t * (w.val - b.val) =
      ((w * v * w⁻¹).val - v.val + t) * w.val := by
    rw [mul_sub t, ht, Units.val_mul, Units.val_mul, add_mul, sub_mul _ v.val w.val,
      mul_assoc (w.val * v.val), Units.inv_mul, mul_one]
    unfold d
    noncomm_ring
  rw [he] at h3
  simpa only [mul_assoc,Units.mul_inv,mul_one] using h3.right (w⁻¹).val


theorem improve (hv : Deep I (v.val - (baseGL A x).val)) (hj : J ≤ I)
    (q : Matrix (Fin n) (Fin n) A) (hq : Deep J q)
    (he : let D := adj (A := A) x - 1; D (D q) = D v.val)
    (hw : Deep (J * I) (w.val - (v.val + q))) :
    Deep I ((w * v * w⁻¹).val - (baseGL A x).val) ∧
      Deep (J * I) ((adj (A := A) x - 1) (w * v * w⁻¹).val) := by
  let D := adj (A := A) x - 1
  let z := (w * v * w⁻¹).val
  have hjj : J * I ≤ J := Ideal.mul_le_left
  rw [← sub_sub] at hw
  have hd : Deep J (w.val - v.val) := by
    simpa only [sub_add_cancel] using (hw.mono hjj).add hq
  have hc := conjugate_error hv hd hj
  have h : Deep (J * I) (z - v.val + D q) := by
    have hh := hc.sub (hw.diff x)
    change Deep _ (z - v.val + D (w.val - v.val) - D (w.val - v.val - q)) at hh
    rwa [map_sub D (w.val - v.val) q, add_sub_assoc, sub_sub_cancel] at hh
  constructor
  · have hz := ((h.mono hjj).sub (hq.diff x)).mono hj
    change Deep I (z - v.val + D q - D q) at hz
    rw [add_sub_cancel_right] at hz
    simpa only [sub_add_sub_cancel] using hz.add hv
  · have hz := h.diff x
    change Deep _ (D (z - v.val + D q)) at hz
    change D (D q) = D v.val at he
    rwa [map_add D, map_sub D, he, sub_add_cancel] at hz

def orbitGL (x : MatGroup n K) (v : Matrix.GeneralLinearGroup (Fin n) A) :
    ℕ → Matrix.GeneralLinearGroup (Fin n) A
  | 0 => v
  | i+1 => baseGL A x * orbitGL x v i * (baseGL A x)⁻¹

theorem orbit_val (x : MatGroup n K) (v : Matrix.GeneralLinearGroup (Fin n) A) (i : ℕ) :
    (orbitGL x v i).val = (adj (A := A) x ^ i) v.val := by
  induction i with
  | zero => rw [orbitGL,pow_zero]; rfl
  | succ i ih =>
    rw [orbitGL, pow_succ',mul_apply_eq_comp,← ih]
    rfl

theorem orbit_diff (x : MatGroup n K) (v : Matrix.GeneralLinearGroup (Fin n) A) (i : ℕ) :
    (orbitGL x v (i+1)).val - (orbitGL x v i).val =
      (adj (A := A) x ^ i) ((adj (A := A) x - 1) v.val) := by
  rw [orbit_val, orbit_val, pow_succ, mul_apply_eq_comp,LinearMap.sub_apply,
    one_apply_eq_self, map_sub]

theorem orbit_close (h : Deep J ((adj (A := A) x - 1) v.val)) (i : ℕ) :
    Deep J ((orbitGL x v i).val - v.val) := by
  induction i with
  | zero => rw [orbitGL, sub_self]; exact Deep.zero _
  | succ i ih =>
    have hp := (ih.act x).add h
    rw [map_sub,LinearMap.sub_apply,one_apply_eq_self,sub_add_sub_cancel] at hp
    exact hp

theorem correction_sum (h : Deep J ((adj (A := A) x - 1) v.val))
    (s : Finset ℕ) (c : ℕ → K) :
    Deep J (∑ i ∈ s, c i • ((adj (A := A) x)^i) ((adj (A := A) x - 1) v.val)) := by
  apply Deep.sum
  intro i
  rw [← orbit_diff]
  apply Deep.scale
  simpa only [sub_sub_sub_cancel_right] using (orbit_close h (i+1)).sub (orbit_close h i)

theorem commute_exact (h : Deep (⊥ : Ideal A) ((adj (A := A) x - 1) v.val)) :
    v.val * x.val.map (algebraMap K A) = x.val.map (algebraMap K A) * v.val := by
  have e : (adj (A := A) x - 1) v.val = 0 := by
    ext i j
    exact h i j
  rw [LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero] at e
  change (baseGL A x).val * v.val * ((baseGL A x)⁻¹).val = v.val at e
  have eq := congrArg (fun M => M * (baseGL A x).val) e
  rw [mul_assoc _ ((baseGL A x)⁻¹).val,Units.inv_mul,mul_one] at eq
  exact eq.symm

theorem iter_solve (H : Subgroup (MatGroup n K)) (x : H) (I : Ideal A) (hn : IsNilpotent I)
    (hp : Point H (1 : Matrix.GeneralLinearGroup (Fin n) A))
    (hm : ∀ a b : Matrix.GeneralLinearGroup (Fin n) A, Point H a → Point H b → Point H (a * b⁻¹))
    (step : ∀ J : Ideal A, J ≤ I → ∀ v : Matrix.GeneralLinearGroup (Fin n) A,
      Point H v → Deep I (v.val - (baseGL A x.val).val) →
      Deep J ((adj (A := A) x.val - 1) v.val) →
      ∃ w : Matrix.GeneralLinearGroup (Fin n) A, Point H w ∧ Point H (w * v * w⁻¹) ∧
        Deep I ((w * v * w⁻¹).val - (baseGL A x.val).val) ∧
        Deep (J * I) ((adj (A := A) x.val - 1) (w * v * w⁻¹).val))
    (v : Matrix.GeneralLinearGroup (Fin n) A) (hv : Point H v)
    (hx : ∀ i j, v.val i j - algebraMap K A (x.val.val i j) ∈ I) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) A, Point H g ∧ Point H (g⁻¹ * v * g) ∧
      (g⁻¹ * v * g).val * x.val.val.map (algebraMap K A) =
        x.val.val.map (algebraMap K A) * (g⁻¹ * v * g).val := by
  have work (k : ℕ) : ∃ g : Matrix.GeneralLinearGroup (Fin n) A,
      Point H g ∧ Point H (g⁻¹ * v * g) ∧
      Deep I ((g⁻¹ * v * g).val - (baseGL A x.val).val) ∧
      Deep (I^(k+1)) ((adj (A := A) x.val - 1) (g⁻¹ * v * g).val) := by
    induction k with
    | zero =>
      refine ⟨1,hp,?_⟩
      rw [inv_one,one_mul,mul_one,pow_one]
      have h : Deep I (v.val - (baseGL A x.val).val) := hx
      refine ⟨hv,h,?_⟩
      have hd := h.diff x.val
      rw [map_sub, LinearMap.sub_apply _ _ (baseGL A x.val).val, act_base,
        one_apply_eq_self, sub_self,sub_zero] at hd
      exact hd
    | succ k ih =>
      obtain ⟨g,hg,hp',h,d⟩ := ih
      obtain ⟨w,hw,hw',h',d'⟩ := step _ (Ideal.pow_le_self (Nat.succ_ne_zero k)) _ hp' h d
      refine ⟨g*w⁻¹,hm g w hg hw,?_⟩
      rw [show (g*w⁻¹)⁻¹ * v * (g*w⁻¹) = w * (g⁻¹ * v * g) * w⁻¹ by group,
        pow_succ I (k+1)]
      exact ⟨hw',h',d'⟩
  obtain ⟨k,hk⟩ := hn
  obtain ⟨g,hg,hp',_,d⟩ := work k
  rw [pow_succ,hk,zero_mul] at d
  exact ⟨g,hg,hp',commute_exact d⟩

end TorusDensity
end

noncomputable section
namespace TorusDensity
open ResearchSupport.Defs.Ramanujan.C3
variable {K : Type} [Field K] {n : ℕ}

/-- A scalar interpolation identity tested by a left eigenfunctional. -/
private theorem spectral_scalar {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : Module.End K M) (l : M →ₗ[K] N) (z : K)
    (hl : ∀ v, l (f v) = z • l v) (p : Polynomial K)
    (hp : p.eval z = ((z-1)^2)⁻¹) (v : M) :
    let D := f - 1
    l (D (D (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • (f^i) (D v)))) = l (D v) := by
  let D := f - 1
  have hD (w : M) : l (D w) = (z-1) • l w := by
    simp only [D, LinearMap.sub_apply, one_apply_eq_self, map_sub, hl, sub_smul, one_smul]
  have hpw (w : M) (m : ℕ) : l ((f^m) w) = z^m • l w := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, hl, ih, smul_smul, pow_succ']
  have hsum (w : M) :
      l (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • (f^i) w) = p.eval z • l w := by
    rw [map_sum, Polynomial.eval_eq_sum_range, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, hpw, smul_smul])
  change l (D (D _)) = l (D v)
  rw [hD, hD, hsum, hD, hp]
  by_cases hz : z = 1
  · simp [hz]
  rw [smul_smul, smul_smul, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hz)), one_smul]

private theorem spectral_basis (x : MatGroup n K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤) :
    ∃ (I : Type) (b : Module.Basis I K (Fin n → K)) (d : I → K),
      ∀ i, x.val.mulVec (b i) = d i • b i := by
  classical
  let U : Set (Fin n → K) := {v | ∃ z : K, x.val.mulVec v = z • v}
  have hU : Submodule.span K U = ⊤ := by
    apply top_unique
    rw [← hx]
    apply iSup_le
    intro z v hv
    exact Submodule.subset_span (show v ∈ U from
      ⟨z,by simpa only [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hv⟩)
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent K U
  have hsp : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → Fin n → K)) := by
    rw [Subtype.range_coe, he, hU]
  choose d hd using (show ∀ i : s, ∃ z : K, x.val.mulVec i.val = z • i.val from
    fun i => hs i.property)
  exact ⟨s,Module.Basis.mk hi hsp,d,fun i => by rw [Module.Basis.mk_apply]; exact hd i⟩

private theorem spectral_diagonal {I : Type} [Fintype I] [DecidableEq I] (x : MatGroup n K)
    (b : Module.Basis I K (Fin n → K)) (d : I → K)
    (hd : ∀ i, x.val.mulVec (b i) = d i • b i) :
    ∃ (P : Matrix (Fin n) I K) (Q : Matrix I (Fin n) K),
      P * Q = 1 ∧ Q * x.val = Matrix.diagonal d * Q ∧
      (x⁻¹).val * P = P * Matrix.diagonal (fun i => (d i)⁻¹) := by
  let e := Pi.basisFun K (Fin n)
  let P := e.toMatrix b
  let Q := b.toMatrix e
  have hPQ : P * Q = 1 := e.toMatrix_mul_toMatrix_flip b
  have hQP : Q * P = 1 := b.toMatrix_mul_toMatrix_flip e
  have hP : x.val * P = P * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (hd j) i
  have hQ : Q * x.val = Matrix.diagonal d * Q := by
    calc
      _ = Q * x.val * (P * Q) := by rw [hPQ,Matrix.mul_one]
      _ = (Q * (x.val * P)) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hn (i : I) : d i ≠ 0 := by
    intro hz
    have hi := hd i
    rw [hz,zero_smul] at hi
    apply b.ne_zero i
    have h := congrArg (x⁻¹).val.mulVec hi
    rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] at h
    exact h
  let R := Matrix.diagonal (fun i => (d i)⁻¹)
  have hR : Matrix.diagonal d * R = 1 := by
    unfold R
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hn _), Matrix.diagonal_one]
  refine ⟨P,Q,hPQ,hQ,?_⟩
  change (x⁻¹).val * P = P * R
  calc
    _ = (x⁻¹).val * (P * (Matrix.diagonal d * R)) := by rw [hR, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc P, ← hP, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The diagonal coordinates of the change of basis act on coefficients
over an arbitrary commutative algebra, including non-reduced algebras. -/
private def spectral_coord {I A : Type} [CommRing A] [Algebra K A]
    (P : Matrix (Fin n) I A) (Q : Matrix I (Fin n) A) (i j : I) :
    Matrix (Fin n) (Fin n) A →ₗ[K] A where
  toFun v := (Q * v * P) i j
  map_add' v w := by simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
  map_smul' a v := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,RingHom.id_apply]

set_option maxHeartbeats 1100000 in
theorem spectral (x : MatGroup n K)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤) :
    ∃ (s : Finset ℕ) (c : ℕ → K),
      ∀ (A : Type) [CommRing A] [Algebra K A] (v : Matrix (Fin n) (Fin n) A),
        let D := (adj x : Module.End K (Matrix (Fin n) (Fin n) A)) - 1
        D (D (∑ i ∈ s, c i • ((adj x)^i) (D v))) = D v := by
  classical
  obtain ⟨I,b,d,hd⟩ := spectral_basis x hx
  let _ : Finite I := Module.Finite.finite_basis b
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨P,Q,hPQ,hQ,hP⟩ := spectral_diagonal x b d hd
  let nodes : Finset K :=
    Finset.univ.image (fun ij : I × I => d ij.1 * (d ij.2)⁻¹)
  let p : Polynomial K := Lagrange.interpolate nodes id (fun z : K => ((z-1)^2)⁻¹)
  have hp (i j : I) : p.eval (d i * (d j)⁻¹) = ((d i * (d j)⁻¹ - 1)^2)⁻¹ := by
    have h : d i * (d j)⁻¹ ∈ nodes := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    exact Lagrange.eval_interpolate_at_node (s := nodes) (v := id) (i := d i * (d j)⁻¹)
      (fun z : K => ((z - 1)^2)⁻¹) (fun _ _ _ _ e => e) h
  refine ⟨Finset.range (p.natDegree+1),p.coeff,?_⟩
  intro A _ _ v
  let ι := algebraMap K A
  let P' := P.map ι
  let Q' := Q.map ι
  have hPQ' : P' * Q' = 1 := by
    unfold P' Q'
    rw [← Matrix.map_mul,hPQ,Matrix.map_one ι (map_zero _) (map_one _)]
  have hQ' : Q' * x.val.map ι = Matrix.diagonal (fun i => ι (d i)) * Q' := by
    unfold Q'
    rw [← Matrix.map_mul,hQ,Matrix.map_mul,Matrix.diagonal_map (map_zero ι)]
  have hP' : (x⁻¹).val.map ι * P' = P' * Matrix.diagonal (fun i => ι ((d i)⁻¹)) := by
    unfold P'
    rw [← Matrix.map_mul,hP,Matrix.map_mul,Matrix.diagonal_map (map_zero ι)]
  have hcoord (i j : I) (w : Matrix (Fin n) (Fin n) A) :
      spectral_coord (K := K) P' Q' i j (adj x w) =
        (d i * (d j)⁻¹) • spectral_coord (K := K) P' Q' i j w := by
    change (Q' * (x.val.map ι * w * (x⁻¹).val.map ι) * P') i j =
      (d i * (d j)⁻¹) • (Q' * w * P') i j
    rw [← Matrix.mul_assoc Q', ← Matrix.mul_assoc Q', hQ',
      Matrix.mul_assoc _ ((x⁻¹).val.map ι), hP', ← Matrix.mul_assoc _ P',
      Matrix.mul_diagonal, Matrix.mul_assoc (Matrix.diagonal _) Q',
      Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul, Algebra.smul_def, map_mul]
    exact mul_right_comm _ _ _
  have hinj : Function.Injective (fun w : Matrix (Fin n) (Fin n) A => Q' * w * P') := by
    intro u w he
    have h := congrArg (fun M => P' * M * Q') he
    simp only [← Matrix.mul_assoc, hPQ', Matrix.one_mul] at h
    simpa only [Matrix.mul_assoc, hPQ', Matrix.mul_one] using h
  apply hinj
  ext i j
  exact spectral_scalar (adj x) (spectral_coord (K := K) P' Q' i j) (d i * (d j)⁻¹) (hcoord i j) p (hp i j) v
end TorusDensity
end

noncomputable section
namespace TorusDensity
open PI.CQ.Tangent ResearchSupport.Defs.Ramanujan.C3 MvPolynomial

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
  {H : Subgroup (MatGroup n K)} {v w : Matrix.GeneralLinearGroup (Fin n) A}

private abbrev res (H : Subgroup (MatGroup n K)) : Reg n K →ₐ[K] OH H :=
  fn (fun h : H => PI.coord h.val)
private def variableH (H : Subgroup (MatGroup n K)) (u : MatrixSlot n) : OH H :=
  res H (X u)

private theorem valueH (h : H) (u : MatrixSlot n) :
    PI.coord h.val u = (variableH H u).val h := by
  rw [variableH,res,at_fn,eval_X]

private theorem res_zero {p : Reg n K} :
    res H p = 0 ↔ ∀ h ∈ H, eval (entriesInv h) p = 0 := by
  constructor
  · intro h x hx
    have he := congrArg (fun u : OH H => u.val ⟨x,hx⟩) h
    dsimp only [res] at he
    rw [at_fn] at he
    exact he
  · intro h
    apply Subtype.ext
    funext x
    rw [res,at_fn]
    exact h x.val x.property

private theorem point_hom (h : Point H v) :
    ∃ α : OH H →ₐ[K] A, ∀ i, α (variableH H i) = slots v i := by
  have hk : RingHom.ker (res H).toRingHom ≤ RingHom.ker (aeval (R := K) (slots v)).toRingHom := by
    intro p hp
    change res H p = 0 at hp
    exact h p (res_zero.mp hp)
  have hs : Function.Surjective (res H) := onto_fn _
  refine ⟨AlgHom.liftOfSurjective (res H) hs (aeval (slots v)) hk,fun i => ?_⟩
  rw [variableH,AlgHom.liftOfSurjective_apply,aeval_X]

theorem Point.mul (hv : Point H v) (hw : Point H w) : Point H (v*w) := by
  obtain ⟨α,hα⟩ := point_hom hv
  obtain ⟨β,hβ⟩ := point_hom hw
  intro p hp
  have h := (pair_product α β (fun x : H => x.val) (fun y : H => y.val)
    (variableH H) (variableH H) valueH valueH p).transfer 0
      (fun x y => hp _ (H.mul_mem x.property y.property))
  have he : slots (v*w) = mulPoint (α ∘ variableH H) (β ∘ variableH H) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b <;> simp only [slots,mulPoint,Function.comp_apply,hα,hβ,Bool.false_eq_true,
      ↓reduceIte,mul_inv_rev,Units.val_mul,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,h,map_zero]

theorem Point.inv (hv : Point H v) : Point H v⁻¹ := by
  intro p hp
  let flip (i : MatrixSlot n) : MatrixSlot n := (!i.1,i.2)
  have he : slots v⁻¹ = slots v ∘ flip := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b <;> simp [slots,flip]
  rw [he,← aeval_rename]
  apply hv
  intro x hx
  have he' : entriesInv x ∘ flip = entriesInv x⁻¹ := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b <;> simp [entriesInv,flip]
  rw [eval_rename,he']
  exact hp _ (H.inv_mem hx)

private theorem hom_point (α : OH H →ₐ[K] A) :
    ∃ v : Matrix.GeneralLinearGroup (Fin n) A, Point H v ∧
      ∀ i, α (variableH H i) = slots v i := by
  let M := fun b => Matrix.of fun i j : Fin n => α (variableH H (b,i,j))
  have prod (b : Bool) : M b * M (!b) = 1 := by
    apply Matrix.ext
    intro i j
    let c := (1 : Matrix (Fin n) (Fin n) K) i j
    have hh : (∑ k : Fin n, variableH H (b,i,k) * variableH H (!b,k,j)) =
        algebraMap K (OH H) c := by
      apply Subtype.ext
      funext x
      let e := atPoint (OH H) x
      change e (∑ k : Fin n, variableH H (b,i,k) * variableH H (!b,k,j)) =
        e (algebraMap K (OH H) c)
      rw [map_sum,e.commutes]
      simp only [map_mul]
      have ev (u : MatrixSlot n) : e (variableH H u) = PI.coord x.val u :=
        (valueH x u).symm
      simp only [ev]
      cases b
      · exact congrArg (fun N : Matrix (Fin n) (Fin n) K => N i j) x.val.inv_val
      · exact congrArg (fun N : Matrix (Fin n) (Fin n) K => N i j) x.val.val_inv
    have hh' := congrArg α hh
    rw [map_sum,α.commutes] at hh'
    simp only [map_mul,c,Matrix.one_apply,apply_ite (algebraMap K A),map_zero,map_one] at hh'
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact hh'
  let v : Matrix.GeneralLinearGroup (Fin n) A := ⟨M true,M false,prod true,prod false⟩
  have hv (i : MatrixSlot n) : α (variableH H i) = slots v i := by
    rcases i with ⟨b,i,j⟩
    cases b <;> rfl
  refine ⟨v,?_,hv⟩
  have he : aeval (R := K) (slots v) = α.comp (res H) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,AlgHom.comp_apply]
    exact (hv i).symm
  intro p hp
  rw [he,AlgHom.comp_apply,res_zero.mpr hp,map_zero]

private theorem slots_mod (I : Ideal A) (h : ∀ i j, v.val i j - w.val i j ∈ I)
    (u : MatrixSlot n) : Ideal.Quotient.mk I (slots v u) = Ideal.Quotient.mk I (slots w u) := by
  let U := Units.map ((Ideal.Quotient.mk I).mapMatrix (m := Fin n)).toMonoidHom
  have he : U v = U w := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact Ideal.Quotient.eq.mpr (h i j)
  rcases u with ⟨b,i,j⟩
  cases b
  · have hi : U v⁻¹ = U w⁻¹ := by rw [map_inv,map_inv,he]
    exact congrArg (fun z : Matrix.GeneralLinearGroup (Fin n) (A ⧸ I) => z.val i j) hi
  · exact Ideal.Quotient.eq.mpr (h i j)

private theorem hom_mod (I : Ideal A) (α β : OH H →ₐ[K] A)
    (ha : ∀ i, α (variableH H i) = slots v i) (hb : ∀ i, β (variableH H i) = slots w i)
    (h : ∀ i j, v.val i j - w.val i j ∈ I) (x : OH H) : α x - β x ∈ I := by
  let q := Ideal.Quotient.mkₐ K I
  have he : (q.comp α).comp (res H) = (q.comp β).comp (res H) := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (α (variableH H i)) = q (β (variableH H i))
    rw [ha,hb]
    exact slots_mod I h i
  obtain ⟨p,hp⟩ := (show Function.Surjective (res H) from onto_fn _) x
  rw [← hp]
  exact Ideal.Quotient.eq.mp (AlgHom.congr_fun he p)

private theorem affine_hom {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FormallySmooth K B] (I J : Ideal A)
    (hn : IsNilpotent J) (hs : I * I ≤ J)
    (v : B →ₐ[K] A) (s : Finset ℕ) (c : ℕ → K)
    (a b : ℕ → (B →ₐ[K] A)) (ha : ∀ i x, a i x - v x ∈ I) (hb : ∀ i x, b i x - v x ∈ I) :
    ∃ w : B →ₐ[K] A, ∀ x, w x - (v x + ∑ i ∈ s, c i • (a i x - b i x)) ∈ J := by
  let D (x : B) := ∑ i ∈ s, c i • (a i x - b i x)
  have hD (x : B) : D x ∈ I := by
    apply I.sum_mem
    intro i _
    rw [Algebra.smul_def]
    apply I.mul_mem_left
    simpa only [sub_sub_sub_cancel_right] using I.sub_mem (ha i x) (hb i x)
  have hmul (x y : B) :
      v (x*y) + D (x*y) - (v x + D x)*(v y + D y) ∈ J := by
    let F (f : B →ₐ[K] A) := (f x - v x) * (f y - v y)
    have hsec : (∑ i ∈ s, c i • (F (a i) - F (b i))) ∈ J := by
      apply J.sum_mem
      intro i _
      rw [Algebra.smul_def]
      exact J.mul_mem_left _ (J.sub_mem (hs (Ideal.mul_mem_mul (ha i x) (ha i y)))
        (hs (Ideal.mul_mem_mul (hb i x) (hb i y))))
    have he : (∑ i ∈ s, c i • (F (a i) - F (b i))) = D (x*y) - D x * v y - v x * D y := by
      simp only [D,map_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Algebra.smul_def,F]
      ring
    rw [he] at hsec
    have hfin := J.sub_mem hsec (hs (Ideal.mul_mem_mul (hD x) (hD y)))
    rw [map_mul,show v x * v y + D (x*y) - (v x + D x)*(v y + D y) =
        D (x*y) - D x * v y - v x * D y - D x * D y by ring]
    exact hfin
  let q := Ideal.Quotient.mkₐ K J
  let φ : B →ₐ[K] (A ⧸ J) := {
    toFun := fun x => q (v x + D x)
    map_zero' := by simp [D]
    map_one' := by simp [D]
    map_add' := by
      intro x y
      have h : D (x+y) = D x + D y := by
        unfold D
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_add,map_add,← smul_add]
        congr 1
        abel
      rw [map_add v, h, add_add_add_comm, map_add]
    map_mul' := by
      intro x y
      rw [← map_mul]
      exact Ideal.Quotient.eq.mpr (hmul x y)
    commutes' := by
      intro r
      have hd : D (algebraMap K B r) = 0 := by simp [D,AlgHom.commutes]
      rw [hd,add_zero,v.commutes,q.commutes] }
  have hs' : Function.Surjective q := Ideal.Quotient.mkₐ_surjective K J
  have hn' : IsNilpotent (RingHom.ker q.toRingHom) := by
    have hk : RingHom.ker q.toRingHom = J := by
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [hk]
    exact hn
  exact ⟨Algebra.FormallySmooth.liftOfSurjective φ q hs' hn', fun x =>
    Ideal.Quotient.eq.mp (Algebra.FormallySmooth.liftOfSurjective_apply φ q hs' hn' x)⟩

theorem lift_affine [IsAlgClosed K] (H : Subgroup (MatGroup n K))
    (hc : ZClosed H) (hi : ZIrreducible H) {A : Type} [CommRing A] [Algebra K A]
    (I J : Ideal A) (hn : IsNilpotent J) (hs : I * I ≤ J)
    (v : Matrix.GeneralLinearGroup (Fin n) A) (hv : Point H v)
    (s : Finset ℕ) (c : ℕ → K) (a b : ℕ → Matrix.GeneralLinearGroup (Fin n) A)
    (ha : ∀ i, Point H (a i)) (hb : ∀ i, Point H (b i))
    (hva : ∀ i j k, (a i).val j k - v.val j k ∈ I)
    (hvb : ∀ i j k, (b i).val j k - v.val j k ∈ I) :
    ∃ w : Matrix.GeneralLinearGroup (Fin n) A, Point H w ∧
      ∀ j k, w.val j k - (v.val j k + ∑ i ∈ s, c i • ((a i).val j k - (b i).val j k)) ∈ J := by
  have : Algebra.FormallySmooth K (OH H) := smooth_H H hi hc
  obtain ⟨e,he⟩ := point_hom hv
  choose α hα using fun i => point_hom (ha i)
  choose β hβ using fun i => point_hom (hb i)
  obtain ⟨f,hf⟩ := affine_hom I J hn hs e s c α β
    (fun i => hom_mod I (α i) e (hα i) he (hva i))
    (fun i => hom_mod I (β i) e (hβ i) he (hvb i))
  obtain ⟨w,hw,hfw⟩ := hom_point f
  refine ⟨w,hw,fun j k => ?_⟩
  have h := hf (variableH H (true,j,k))
  simp only [hfw,he,hα,hβ] at h
  exact h

end TorusDensity
end

/-!
Pass from conjugation on infinitesimal thickenings to a dense family of
conjugates of a centralizer. The common kernel of all evaluations on the
thickenings lets us apply the Nullstellensatz with one uniform exponent.
-/
noncomputable section
namespace TorusDensity
open MvPolynomial ResearchSupport.Defs.Ramanujan.C3 PI.CQ.Tangent
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {n : ℕ}

section
variable {I J : Type}

theorem aevalSub (z : I → A) (p : J → MvPolynomial I K) (f : MvPolynomial J K) :
    aeval z (eval₂Hom C p f) = aeval (fun i => aeval z (p i)) f := by
  rw [eval₂Hom_C_eq_bind₁, ← aeval_eq_bind₁]
  exact comp_aeval_apply _ _ _

private theorem slotsMul (g y : Matrix.GeneralLinearGroup (Fin n) A) :
    mulCoord (slots g) (slots y) = slots (g*y) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [mulCoord,slots,Matrix.mul_apply]

private theorem slotsFlip (g : Matrix.GeneralLinearGroup (Fin n) A) :
    flipCoord (slots g) = slots (g⁻¹) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [flipCoord,slots]

private theorem aevalMul (t : I → A) (u v : MatrixSlot n → MvPolynomial I K) :
    (fun i => aeval t (mulCoord u v i)) =
      mulCoord (fun i => aeval t (u i)) (fun i => aeval t (v i)) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [mulCoord]

private def pairA (g y : Matrix.GeneralLinearGroup (Fin n) A) (i : PairSlot n) : A :=
  if i.1 then slots g i.2 else slots y i.2

private def sourceConj : MatrixSlot n → MvPolynomial (PairSlot n) K :=
  conjPoly (fun i => X (true,i)) (fun i => X (false,i))

private theorem aevalConj (g y : Matrix.GeneralLinearGroup (Fin n) A) (p : Reg n K) :
    aeval (pairA g y) (eval₂Hom C sourceConj p) = aeval (slots (g*y*g⁻¹)) p := by
  rw [aevalSub]
  have a : (fun i : MatrixSlot n => aeval (R := K) (pairA g y) (X (true,i))) = slots g :=
    funext fun i => aeval_X (R := K) (pairA g y) (true,i)
  have b : (fun i : MatrixSlot n => aeval (R := K) (pairA g y) (X (false,i))) = slots y :=
    funext fun i => aeval_X (R := K) (pairA g y) (false,i)
  have c : (fun i => aeval (R := K) (pairA g y) (flipCoord (fun j => X (true,j)) i)) =
      slots g⁻¹ := (congrArg flipCoord a).trans (slotsFlip g)
  unfold sourceConj conjPoly
  rw [aevalMul,aevalMul,a,b,c,slotsMul,slotsMul]

end

private def commPoly (x : MatGroup n K) (i j : Fin n) : MvPolynomial (PairSlot n) K :=
  (∑ k, X (false,true,i,k) * C (x.val k j)) - ∑ k, C (x.val i k) * X (false,true,k,j)

private theorem aevalComm (x : MatGroup n K) (g y : Matrix.GeneralLinearGroup (Fin n) A)
    (i j : Fin n) :
    aeval (pairA g y) (commPoly x i j) =
      (y.val * x.val.map (algebraMap K A)) i j - (x.val.map (algebraMap K A) * y.val) i j := by
  simp [commPoly,pairA,slots,Matrix.mul_apply]

private theorem evalComm (x g y : MatGroup n K) (i j : Fin n) :
    eval (pair g y) (commPoly x i j) =
      (y.val * x.val) i j - (x.val * y.val) i j := by
  simp [commPoly,pair,entriesInv,Matrix.mul_apply]

section Thickenings
variable {B : ℕ → Type} [∀ k, CommRing (B k)] [∀ k, Algebra K (B k)]
  (H : Subgroup (MatGroup n K)) (x : MatGroup n K)
  (g y : ∀ k, Matrix.GeneralLinearGroup (Fin n) (B k))

private theorem uniform_exponent [IsAlgClosed K] (hc : ZClosed H)
    (hg : ∀ k, Point H (g k)) (hy : ∀ k, Point H (y k))
    (hcomm : ∀ k, (y k).val * x.val.map (algebraMap K (B k)) =
      x.val.map (algebraMap K (B k)) * (y k).val)
    (p : Reg n K) (hz : ∀ a ∈ H, ∀ b ∈ H, b*x = x*b → eval (entriesInv (a*b*a⁻¹)) p = 0) :
    ∃ N : ℕ, ∀ k, aeval (slots (g k * y k * (g k)⁻¹)) p ^ N = 0 := by
  let L : Ideal (MvPolynomial (PairSlot n) K) :=
    ⨅ k, RingHom.ker (aeval (R := K) (pairA (g k) (y k)))
  have hL (f : MvPolynomial (PairSlot n) K) :
      f ∈ L ↔ ∀ k, aeval (pairA (g k) (y k)) f = 0 := by
    simp only [L,Ideal.mem_iInf,RingHom.mem_ker]
  have zv (z : PairSlot n → K) (h : z ∈ zeroLocus K L) :
      eval z (eval₂Hom C sourceConj p) = 0 := by
    have vanish (f : MvPolynomial (PairSlot n) K) (hf : ∀ k, aeval (pairA (g k) (y k)) f = 0) :
        eval z f = 0 := by simpa only [aeval_eq_eval] using h f ((hL _).mpr hf)
    have coord (s : Bool) : ∃ a ∈ H, entriesInv a = (fun i => z (s,i)) := by
      apply recover H hc
      intro f hf
      have e := vanish (eval₂Hom C (fun i => X (s,i)) f)
      simp only [evalSub,eval_X,aevalSub,aeval_X] at e
      apply e
      intro k
      cases s
      · exact hy k f hf
      · exact hg k f hf
    obtain ⟨a,ha,ea⟩ := coord true
    obtain ⟨b,hb,eb⟩ := coord false
    have ez : pair a b = z := by
      funext i
      rcases i with ⟨s,i⟩
      cases s
      · exact congrFun eb i
      · exact congrFun ea i
    subst z
    have e : b*x = x*b := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      apply sub_eq_zero.mp
      rw [Units.val_mul,Units.val_mul,←evalComm x a b i j]
      apply vanish
      intro k
      rw [aevalComm,hcomm k,sub_self]
    rw [evalSub,show (fun i => eval (pair a b) (sourceConj (K := K) i)) = entriesInv (a*b*a⁻¹) from
      evalConj _ _ _ _ _ (funext fun i => eval_X _) (funext fun i => eval_X _)]
    exact hz _ ha _ hb e
  have hr : eval₂Hom C sourceConj p ∈ L.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) L]
    exact vaneval.mpr zv
  obtain ⟨N,hN⟩ := hr
  refine ⟨N,fun k => ?_⟩
  have he := (hL _).mp hN k
  rw [map_pow,aevalConj] at he
  exact he

end Thickenings

private abbrev hcpts (H : Subgroup (MatGroup n K)) (h : H) := entriesInv h.val

private theorem ringDomain (H : Subgroup (MatGroup n K)) (hi : ZIrreducible H) :
    IsDomain (funcs (hcpts H)) := by
  have nonz (p : Reg n K) (hp : fn (hcpts H) p ≠ 0) :
      ∃ h ∈ H, eval (entriesInv h) p ≠ 0 := by
    by_contra! h
    apply hp
    apply Subtype.ext
    funext u
    rw [at_fn]
    exact h u.val u.property
  have nozero : NoZeroDivisors (funcs (hcpts H)) := by
    constructor
    intro u v huv
    obtain ⟨p,rfl⟩ := onto_fn _ u
    obtain ⟨q,rfl⟩ := onto_fn _ v
    by_contra! he
    obtain ⟨a,ha,hp,hq⟩ := hi p q (nonz p he.1) (nonz q he.2)
    have e : (fn (hcpts H) p).val ⟨a,ha⟩ * (fn (hcpts H) q).val ⟨a,ha⟩ = 0 :=
      congrArg (fun f : funcs (hcpts H) => f.val ⟨a,ha⟩) huv
    rw [at_fn,at_fn] at e
    exact mul_ne_zero hp hq e
  exact NoZeroDivisors.to_isDomain _

/-- A point with prescribed algebra homomorphism on the coordinate ring. -/
private theorem fromCoordinates (H : Subgroup (MatGroup n K))
    (φ : Reg n K →ₐ[K] A)
    (hv : ∀ p : Reg n K, (∀ h ∈ H, eval (entriesInv h) p = 0) → φ p = 0) :
    ∃ v : Matrix.GeneralLinearGroup (Fin n) A,
      (∀ i j, v.val i j = φ (X (true,i,j))) ∧ aeval (R := K) (slots v) = φ ∧ Point H v := by
  let mat (b : Bool) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => φ (X (b,i,j))
  have hi (b : Bool) : mat b * mat (!b) = 1 := by
    ext i j
    let P : Reg n K := (∑ k, X (b,i,k) * X (!b,k,j)) - C ((1 : Matrix (Fin n) (Fin n) K) i j)
    have h0 : φ P = 0 := by
      apply hv
      intro g _
      cases b
      · have e := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (Units.inv_mul g)
        simpa [P,entriesInv,sub_eq_zero,Matrix.mul_apply] using e
      · have e := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (Units.mul_inv g)
        simpa [P,entriesInv,sub_eq_zero,Matrix.mul_apply] using e
    by_cases h : i = j <;>
      simpa [P,sub_eq_zero,mat,Matrix.mul_apply,Matrix.one_apply,h] using h0
  let v : Matrix.GeneralLinearGroup (Fin n) A := ⟨mat true,mat false,hi true,hi false⟩
  have E : aeval (R := K) (slots v) = φ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨b,i,j⟩
    rw [aeval_X]
    cases b <;> rfl
  exact ⟨v,fun _ _ => rfl,E,fun p h => by rw [E]; exact hv p h⟩

set_option maxHeartbeats 900000 in
private theorem adic_dense [IsAlgClosed K] (H : Subgroup (MatGroup n K)) (hc : ZClosed H)
    (x : H) {R : Type} [CommRing R] [Algebra K R] [IsNoetherianRing R] [IsDomain R]
    (F : Reg n K →ₐ[K] R) (M : Ideal R) (hm : M ≠ ⊤)
    (hF : ∀ p, F p = 0 ↔ ∀ h ∈ H, eval (entriesInv h) p = 0)
    (hM : ∀ i j, F (X (true,i,j) - C (x.val.val i j)) ∈ M)
    (solve : ∀ (A : Type) [CommRing A] [Algebra K A] (I : Ideal A), IsNilpotent I →
      ∀ (v : Matrix.GeneralLinearGroup (Fin n) A), Point H v →
        (∀ i j, v.val i j - algebraMap K A (x.val.val i j) ∈ I) →
        ∃ g : Matrix.GeneralLinearGroup (Fin n) A, Point H g ∧ Point H (g⁻¹ * v * g) ∧
          (g⁻¹ * v * g).val * x.val.val.map (algebraMap K A) =
            x.val.val.map (algebraMap K A) * (g⁻¹ * v * g).val) :
    DenseAt H x.val := by
  classical
  let π (k : ℕ) := Ideal.Quotient.mkₐ K (M ^ k)
  let φ (k : ℕ) := (π k).comp F
  have lift (k : ℕ) : ∃ g y : Matrix.GeneralLinearGroup (Fin n) (R ⧸ M ^ k),
      Point H g ∧ Point H y ∧ y.val * x.val.val.map (algebraMap K (R ⧸ M ^ k)) =
      x.val.val.map (algebraMap K (R ⧸ M ^ k)) * y.val ∧
      aeval (R := K) (S₁ := R ⧸ M ^ k) (σ := MatrixSlot n)
        (slots (n := n) (A := R ⧸ M ^ k) (g*y*g⁻¹)) = φ k := by
    obtain ⟨v,ev,eφ,hv⟩ := fromCoordinates H (φ k) (by
      intro p hp
      change π k (F p) = 0
      rw [(hF p).mpr hp,map_zero])
    let I := Ideal.map (Ideal.Quotient.mk (M ^ k)) M
    have nil : IsNilpotent I := by
      refine ⟨k,?_⟩
      unfold I
      rw [←Ideal.map_pow,Ideal.map_quotient_self]
      rfl
    have near (i j : Fin n) : v.val i j - algebraMap K (R ⧸ M ^ k) (x.val.val i j) ∈ I := by
      let p : Reg n K := X (true,i,j) - C (x.val.val i j)
      have e : φ k p ∈ I := Ideal.mem_map_of_mem (Ideal.Quotient.mk (M ^ k)) (hM i j)
      rw [ev]
      simpa only [p,map_sub,algHom_C] using e
    obtain ⟨g,hg,hy,e⟩ := solve _ I nil v hv near
    exact ⟨g,g⁻¹*v*g,hg,hy,e,by rw [show g*(g⁻¹*v*g)*g⁻¹ = v by group]; exact eφ⟩
  choose g y hg hy hc' eφ using lift
  intro p hp
  by_contra! hbad
  obtain ⟨N,hN⟩ := uniform_exponent (B := fun k => R ⧸ M ^ k) H x.val g y hc hg hy hc' p hbad
  have e : (F p) ^ N ∈ ⨅ k : ℕ, M ^ k := by
    refine Ideal.mem_iInf.mpr fun k => Ideal.Quotient.eq_zero_iff_mem.mp ?_
    rw [map_pow]
    have h := hN k
    rw [eφ k] at h
    exact h
  rw [Ideal.iInf_pow_eq_bot_of_isDomain M hm,Ideal.mem_bot] at e
  have h0 : F p = 0 := eq_zero_of_pow_eq_zero e
  obtain ⟨a,ha,hp'⟩ := hp
  exact hp' ((hF p).mp h0 a ha)

theorem dense_of_artin [IsAlgClosed K] (H : Subgroup (MatGroup n K)) (hc : ZClosed H)
    (hi : ZIrreducible H) (x : H)
    (solve : ∀ (A : Type) [CommRing A] [Algebra K A] (I : Ideal A), IsNilpotent I →
      ∀ (v : Matrix.GeneralLinearGroup (Fin n) A), Point H v →
        (∀ i j, v.val i j - algebraMap K A (x.val.val i j) ∈ I) →
        ∃ g : Matrix.GeneralLinearGroup (Fin n) A, Point H g ∧ Point H (g⁻¹ * v * g) ∧
          (g⁻¹ * v * g).val * x.val.val.map (algebraMap K A) =
            x.val.val.map (algebraMap K A) * (g⁻¹ * v * g).val) :
    DenseAt H x.val := by
  let R := funcs (hcpts H)
  let : Algebra.FiniteType K R := funcs_finite _
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let : IsDomain R := ringDomain H hi
  let M : Ideal R := RingHom.ker (atPoint (funcs (hcpts H)) x)
  have hm : M ≠ ⊤ := (RingHom.ker_isPrime (atPoint (funcs (hcpts H)) x)).ne_top
  refine adic_dense H hc x (fn (hcpts H)) M hm ?_ ?_ solve
  · intro p
    constructor
    · intro h a ha
      have e : (fn (hcpts H) p).val ⟨a,ha⟩ = 0 := by rw [h]; rfl
      rw [at_fn] at e
      exact e
    · intro hp
      apply Subtype.ext
      funext u
      rw [at_fn]
      exact hp u.val u.property
  · intro i j
    change (fn (hcpts H) (X (true,i,j) - C (x.val.val i j))).val x = 0
    rw [at_fn]
    simp [hcpts,entriesInv]

end TorusDensity
end

noncomputable section
namespace TorusDensity
open ResearchSupport.Defs.Ramanujan.C3

/-- Over any algebra, conjugation removes the non-fixed part of a
nilpotent perturbation of a semisimple point, one ideal power at a time.
Interpolation and smooth lifting work also in positive characteristic. -/
theorem dense_semisimple {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (H : Subgroup (MatGroup n K)) (hc : ZClosed H) (hi : ZIrreducible H) (x : H)
    (hx : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤) :
    DenseAt H x.val := by
  obtain ⟨s,c,hs⟩ := spectral x.val hx
  apply dense_of_artin H hc hi x
  intro A _ _ I hn
  have hX : Point H (baseGL A x.val) := base_point x
  have h1 : Point H (1 : Matrix.GeneralLinearGroup (Fin n) A) := by
    simpa only [mul_inv_cancel] using hX.mul hX.inv
  apply iter_solve H x I hn h1 (fun _ _ a b => a.mul b.inv)
  intro J hj v hv hvx hd
  have hn' : IsNilpotent (J*I) := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨k,le_bot_iff.mp ((Ideal.pow_right_mono (show J * I ≤ I from Ideal.mul_le_right) k).trans
      (le_of_eq hk))⟩
  have hp (i : ℕ) : Point H (orbitGL x.val v i) := by
    induction i with
    | zero => exact hv
    | succ i ih => exact (hX.mul ih).mul hX.inv
  obtain ⟨w,hw,e⟩ := lift_affine H hc hi J (J*I) hn' (Ideal.mul_mono_right hj)
    v hv s c (fun i => orbitGL x.val v (i+1)) (orbitGL x.val v)
    (fun i => hp (i+1)) hp (fun i => orbit_close hd (i+1)) (orbit_close hd)
  refine ⟨w,hw,(hw.mul hv).mul hw.inv, improve hvx hj _
    (correction_sum hd s c) (hs A v.val) ?_⟩
  intro j k
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    ← orbit_diff]
  exact e j k

end TorusDensity
end

theorem Conjectures.GeneralizedRamanujan.SemisimpleTorusConjugacy : (by
  classical
  exact ∀ (K : Type) [Field K] [IsAlgClosed K] (n r : ℕ)
    (H : Subgroup (ResearchSupport.Defs.Ramanujan.C3.MatGroup n K)), ResearchSupport.Defs.Ramanujan.C3.GeomReductive H →
    ∀ (T : ResearchSupport.Defs.Ramanujan.C3.TorusChart r H) (x : H),
      ((⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ ↔
        ∃ (g : H) (t : ResearchSupport.Defs.Ramanujan.C3.SplitPoints r K), g * x * g⁻¹ = ⟨T.t t, T.inside ⟨t,rfl⟩⟩)) := by
  intro K _ _ n r H h T x
  constructor
  · intro hx
    apply TorusDensity.assemble H h.1 h.2.1 T x
    · exact TorusDensity.dense_semisimple H h.1 h.2.1 x hx
    · intro t
      exact TorusDensity.dense_semisimple H h.1 h.2.1
        ⟨T.t t,T.inside ⟨t,rfl⟩⟩ (TorusMove.torus_ss T t)
    · exact TorusMove.general_point_open T
  · exact TorusMove.from_torus T x
